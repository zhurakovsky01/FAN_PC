#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""case-fan: пульт корпусных вентиляторов для HiveOS (веб-панель и Telegram-бот).
alex_kodiaq edition. Плата ASUS ROG Strix B650E-E, чип nct6799.
Водянка (канал 2, CPU_FAN) подключена одним кабелем: помпа и её вентиляторы крутятся вместе, не ниже 30%."""
import base64, copy, getpass, glob, hashlib, hmac, http.server, io, ipaddress, json, math, os, re
import secrets, shutil, signal, socket, socketserver, struct, subprocess, sys, threading, time
import urllib.error, urllib.request

VERSION = '2.1'
DIR = os.environ.get('CASE_FAN_DIR', '/etc/case-fan')
HWROOT = os.environ.get('CASE_FAN_HW', '/sys/class/hwmon')
TGAPI = os.environ.get('CASE_FAN_TG', 'https://api.telegram.org')
CONF, STATE = DIR + '/config.json', DIR + '/state.json'
BIN, UNIT = '/usr/local/bin/case-fan', '/etc/systemd/system/case-fan.service'
CHIP, SAFE_CH = 'nct6799', (2, 4, 5, 6, 7)
IDS = ('top', 'mid', 'low', 'rear')          # корпусные
ALL = IDS + ('aio',)
FANS = {'top': dict(name='Верхний', ch=5, hdr='CHA_FAN4'), 'mid': dict(name='Средний', ch=7, hdr='AIO_PUMP'),
        'low': dict(name='Нижний', ch=6, hdr='CHA_FAN5'), 'rear': dict(name='Задний', ch=4, hdr='CHA_FAN3'),
        'aio': dict(name='Водянка', ch=2, hdr='CPU_FAN')}
LOW, LOW_AIO, LOW_REAR = 20, 30, 76      # ниже не опускаем никогда: передние, водянка, задний (как было в BIOS)
TICK, STEP = 2, 3             # период, с; скорость снижения, % за период


def say(*a):
    print(*a, flush=True)


def every(v):
    return {i: v for i in IDS}


def floor(i):
    return {'aio': LOW_AIO, 'rear': LOW_REAR}.get(i, LOW)


def prof(pid, name, note, mode, gpu, cpu, wat, mn, man, aio):
    return dict(id=pid, name=name, note=note, mode=mode, gpu=gpu, cpu=cpu, wat=wat, min=dict(mn, aio=LOW_AIO), man=dict(man, aio=aio))


def defaults():
    r = lambda front, rear: dict(top=front, mid=front, low=front, rear=rear)
    ps = [prof('quiet', 'Тихий', 'На ночь', 'auto', [[60, 30], [82, 100]], [[78, 30], [94, 100]], [[65, 30], [88, 100]], r(30, 76), r(30, 76), 40),
          prof('bal', 'Баланс', 'Обычный майнинг', 'auto', [[55, 30], [65, 50], [78, 100]], [[75, 30], [92, 100]], [[60, 30], [85, 100]],
               dict(top=33, mid=33, low=50, rear=76), dict(top=33, mid=33, low=50, rear=76), 40),
          prof('rent', 'Аренда', 'Клиент грузит карту', 'auto', [[40, 45], [63, 100]], [[65, 45], [85, 100]], [[45, 40], [75, 100]], r(45, 76), r(80, 85), 85),
          prof('max', 'Максимум', 'Все на 100%', 'manual', [[45, 30], [70, 100]], [[70, 30], [90, 100]], [[50, 30], [80, 100]], r(30, 76), every(100), 100)]
    live = {k: copy.deepcopy(ps[1][k]) for k in KEYS}
    live['mode'] = 'bios'     # после установки ничего не меняем, пока хозяин не выберет режим
    return dict(profiles=ps, active='bal', live=live, guard=dict(gpu=83, cpu=95), channels={i: FANS[i]['ch'] for i in ALL})


# тихие обороты без нагрузки и температуры, между которыми к ним переходим
REST = dict(top=20, mid=20, low=20, rear=40, aio=30)
GPU_REST, CPU_REST = (40, 52), (48, 60)

BIOS_PCT = dict(top=33, mid=30, low=50, rear=76, aio=30)      # пока не измерили сами

OLD = {'quiet': dict(mode='auto', gpu=[[50, 30], [78, 100]], cpu=[[75, 30], [92, 100]], wat=[[55, 30], [85, 100]],
                     min=dict(top=30, mid=30, low=30, rear=60), man=dict(top=40, mid=40, low=40, rear=60, aio=50)),
       'bal': dict(mode='auto', gpu=[[45, 30], [70, 100]], cpu=[[70, 30], [90, 100]], wat=[[50, 30], [80, 100]],
                   min=dict(top=30, mid=30, low=30, rear=75), man=dict(top=60, mid=60, low=60, rear=75, aio=70))}


def upgrade(s):
    """Заводские профили 1.1 заменяем тихими, изменённые хозяином не трогаем. Задний везде не ниже минимума."""
    new = {p['id']: p for p in defaults()['profiles']}
    for x in s['profiles'] + [s['live']]:
        pid = x.get('id', s['active'])
        o = OLD.get(pid)
        if o and all(x[k] == o[k] for k in KEYS if k != 'mode'):
            for k in KEYS[1:]:
                x[k] = copy.deepcopy(new[pid][k])
        for k in ('min', 'man'):
            x[k]['rear'] = max(x[k]['rear'], LOW_REAR)
        x['min'].setdefault('aio', LOW_AIO)
        if (x['min']['top'], x['min']['mid']) == (33, 30):          # наследие BIOS, смысла в разнице не было
            x['min']['mid'] = 33
    s.setdefault('bios', dict(BIOS_PCT))
    s.setdefault('idle', True)
    return s


KEYS = ('mode', 'gpu', 'cpu', 'wat', 'min', 'man')


def load(path, dflt):
    try:
        with open(path, encoding='utf-8') as f:
            return json.load(f)
    except FileNotFoundError:
        return dflt
    except ValueError:
        os.replace(path, path + '.bad')
        say('файл повреждён, отложен как', path + '.bad')
        return dflt


def store(path, data):
    os.makedirs(DIR, mode=0o700, exist_ok=True)
    tmp = path + '.tmp'
    fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, 'w', encoding='utf-8') as f:
        json.dump(data, f, ensure_ascii=False, indent=1)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)


class Bad(Exception):
    """Понятная человеку ошибка ввода."""


def num(v, lo, hi, what):
    if isinstance(v, bool) or not isinstance(v, (int, float)) or not lo <= v <= hi:
        raise Bad('%s: нужно число от %d до %d' % (what, lo, hi))
    return int(round(v))


def check_curve(c, lo=LOW):
    if not isinstance(c, list) or not 2 <= len(c) <= 6:
        raise Bad('В кривой должно быть от 2 до 6 точек')
    out = []
    for p in c:
        if not isinstance(p, list) or len(p) != 2:
            raise Bad('Неверная точка кривой')
        out.append([num(p[0], 30, 95, 'Температура'), num(p[1], lo, 100, 'Обороты')])
    for a, b in zip(out, out[1:]):
        if b[0] <= a[0] or b[1] < a[1]:
            raise Bad('Чем выше температура, тем выше должны быть обороты')
    return out


def text(v, n, what, need=False):
    v = re.sub(r'\s+', ' ', v).strip() if isinstance(v, str) else ''
    if need and not v:
        raise Bad(what + ': пусто')
    if len(v) > n:
        raise Bad('%s: не длиннее %d символов' % (what, n))
    return v


def interp(c, t):
    if t <= c[0][0]:
        return c[0][1]
    for (t0, p0), (t1, p1) in zip(c, c[1:]):
        if t <= t1:
            return p0 + (p1 - p0) * (t - t0) / (t1 - t0)
    return c[-1][1]


# ---------------------------------------------------------------- железо
class Board:
    def __init__(self):
        self.n, self.k = self.find(CHIP), self.find('k10temp')

    @staticmethod
    def find(name):
        for f in sorted(glob.glob(HWROOT + '/hwmon*/name')):
            with open(f) as h:
                if h.read().strip().startswith(name):
                    return os.path.dirname(f)
        return None

    def rd(self, f):
        try:
            with open(self.n + '/' + f) as h:
                return int(h.read())
        except (OSError, ValueError):
            return None

    def wr(self, f, v):
        with open(self.n + '/' + f, 'w') as h:
            h.write(str(v))

    def rpm(self, ch):
        return self.rd('fan%d_input' % ch)

    def pct(self, ch):
        v = self.rd('pwm%d' % ch)
        return None if v is None else int(round(v * 100 / 255.0))

    def put(self, ch, pct):
        if ch not in SAFE_CH:
            raise RuntimeError('канал %s трогать нельзя' % ch)
        self.wr('pwm%d_enable' % ch, 1)
        self.wr('pwm%d' % ch, int(round(pct * 255 / 100.0)))

    def bios(self):
        for ch in SAFE_CH:
            for _ in range(3):
                try:
                    self.wr('pwm%d_enable' % ch, 5)
                    break
                except OSError:
                    time.sleep(.1)

    def cpu(self):
        try:
            with open(self.k + '/temp1_input') as h:
                return int(round(int(h.read()) / 1000.0))
        except (OSError, ValueError, TypeError):
            return None


class Gpu(threading.Thread):
    """Отдельный поток: если драйвер завис, управление вентиляторами не встанет."""
    def __init__(self):
        super().__init__(daemon=True)
        self.t, self.at, self.name = None, 0, 'Видеокарта'

    def run(self):
        while True:
            try:
                o = subprocess.run(['nvidia-smi', '--query-gpu=temperature.gpu,name', '--format=csv,noheader,nounits'],
                                   stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=10).stdout.decode('utf-8', 'replace')
                rows = [l.split(',', 1) for l in o.splitlines() if re.match(r'\s*\d+\s*,', l)]
                if rows:
                    self.t, self.at = max(int(r[0]) for r in rows), time.monotonic()
                    self.name = rows[0][1].strip().replace('NVIDIA ', '').replace('GeForce ', '') or self.name
            except (OSError, ValueError, subprocess.SubprocessError):
                pass
            time.sleep(3)

    def get(self):
        return self.t if self.t is not None and time.monotonic() - self.at < 20 else None


# ---------------------------------------------------------------- управление
class Engine:
    def __init__(self, board, gpu):
        self.b, self.g, self.lock = board, gpu, threading.RLock()
        self.s = upgrade(load(STATE, None) or defaults())
        self.stop, self.wake = threading.Event(), threading.Event()
        self.curw, self.cur, self.want, self.hot, self.lost, self.miss = 0, 0, 0, False, False, 0
        self.last, self.zero, self.test, self.sent = {}, {}, {}, {}
        self.load = None
        self.over, self.notify, self.calm = 0, lambda t: None, 0

    def ch(self, i):
        return self.s['channels'][i]

    def save(self):
        store(STATE, self.s)

    def alert(self, kind, msg):
        say(msg)
        if time.monotonic() - self.sent.get(kind, -1e9) > 600:
            self.sent[kind] = time.monotonic()
            self.notify(msg)

    def rest(self, g, c):
        """load: 0 = всё холодное, 1 = полная нагрузка. Меняется плавно, чтобы обороты не дёргались."""
        w = max((g - GPU_REST[0]) / float(GPU_REST[1] - GPU_REST[0]), (c - CPU_REST[0]) / float(CPU_REST[1] - CPU_REST[0]))
        w = min(1.0, max(0.0, w)) if self.s['idle'] else 1.0
        if self.load is None or g >= 60 or c >= 72:
            self.load = w
        else:
            self.load = min(w, self.load + .1) if w > self.load else max(w, self.load - .05)

    def full(self, i):
        return max(self.curw if i == 'aio' else self.cur, self.s['live']['min'][i])

    def auto(self, i):
        """Без нагрузки каждый вентилятор плавно уходит к своим тихим оборотам."""
        f = self.full(i)
        return f if f <= REST[i] else int(round(REST[i] + (f - REST[i]) * (1.0 if self.load is None else self.load)))

    def why(self, i):
        l, g, c = self.s['live'], self.g.get(), self.b.cpu()
        if i in self.test:
            return 'Идёт проверка'
        if l['mode'] == 'bios':
            return 'Управляет BIOS'
        if self.lost or g is None or c is None:
            return 'Температура не читается, управляет BIOS'
        if self.hot:
            return 'Перегрев, поэтому 100%'
        if l['mode'] == 'manual':
            return 'Так задано ползунком в «Ручном»'
        if self.load is not None and self.load < 1 and self.full(i) > REST[i]:
            return 'Видеокарта %d°, процессор %d°: %s' % (g, c, 'нагрузки нет, кручу тихо' if self.load <= 0 else 'нагрузка небольшая, кручу тише обычного')
        pg, pc = int(round(interp(l['gpu'], g))), int(round(interp(l['cpu'], c)))
        if i == 'aio':
            who, need, cur = 'Процессор %d°' % c, int(round(interp(l['wat'], c))), self.curw
        else:
            who, need, cur = ('Видеокарта %d°' % g if pg >= pc else 'Процессор %d°' % c), max(pg, pc), self.cur
        if l['min'][i] >= cur:
            return '%s: хватило бы %d%%, но под нагрузкой ты задал не ниже %d%%' % (who, need, l['min'][i]) if l['min'][i] > need else '%s: нужно %d%%' % (who, need)
        if cur > need:
            return '%s: нужно %d%%, снижаю плавно' % (who, need) if cur - need > 4 else '%s: нужно около %d%%' % (who, need)
        return '%s: нужно %d%%' % (who, need)

    def learn(self):
        """Запоминаем обороты BIOS: только когда всеми каналами 10 секунд управляет сам BIOS."""
        ok = self.s['live']['mode'] == 'bios' and not self.test and not self.last and all(self.b.rd('pwm%d_enable' % c) == 5 for c in SAFE_CH)
        self.calm = self.calm + 1 if ok else 0
        if self.calm >= 5:
            now = {i: self.b.pct(self.ch(i)) for i in ALL}
            if None not in now.values():
                now = {i: min(100, max(floor(i), v)) for i, v in now.items()}
                if any(abs(now[i] - self.s['bios'][i]) > 1 for i in ALL):
                    self.s['bios'] = now
                    self.save()

    def biosprof(self):
        return dict(self.s['live'], id='bios', name='Как в BIOS', note='Отсюда удобно крутить', mode='manual', man=dict(self.s['bios']))

    def active(self):
        if self.s['active'] == 'bios':
            return self.biosprof()
        return next((p for p in self.s['profiles'] if p['id'] == self.s['active']), None)

    def dirty(self):
        p, l = self.active(), self.s['live']
        return l['mode'] != 'bios' and (p is None or any(p[k] != l[k] for k in KEYS))

    @staticmethod
    def smooth(cur, want):
        """Вверх сразу, вниз плавно и с запасом 4%, чтобы не гулял звук."""
        return want if want >= cur else max(want, cur - STEP) if cur - want > 4 else cur

    def tick(self):
        with self.lock:
            l, gd, now = self.s['live'], self.s['guard'], time.monotonic()
            g, c = self.g.get(), self.b.cpu()
            bios = l['mode'] == 'bios'
            if g is None or c is None:
                self.miss += 1
                if self.miss >= 3 and not self.lost:
                    self.lost = True
                    self.b.bios()
                    self.last.clear()
                    self.alert('lost', '⚠️ Не читается температура %s. Вентиляторы отданы BIOS.' % ('видеокарты' if g is None else 'процессора'))
                if self.miss < 3 and not self.last:
                    return            # только запустились, данных ещё нет
            else:
                self.miss = 0
                if self.lost:
                    self.lost, self.cur, self.curw = False, 0, 0
                    self.notify('✅ Температура снова читается, управление возвращено.')
                if not self.hot and (g >= gd['gpu'] or c >= gd['cpu']):
                    self.hot = True
                    what = 'Видеокарта %d°' % g if g >= gd['gpu'] else 'Процессор %d°' % c
                    self.alert('hot', '🔥 %s. %s' % (what, 'Управляет BIOS, я ничего не трогаю.' if bios else 'Включил все вентиляторы и водянку на 100%. Когда остынет, верну твои настройки.'))
                elif self.hot and g <= gd['gpu'] - 6 and c <= gd['cpu'] - 6:
                    self.hot = False
                    self.alert('cool', '✅ Остыло: видеокарта %d°, процессор %d°.' % (g, c))
                self.rest(g, c)
                self.want = int(round(max(interp(l['gpu'], g), interp(l['cpu'], c))))
                self.cur = self.smooth(self.cur, self.want)
                self.curw = self.smooth(self.curw, int(round(interp(l['wat'], c))))
            if self.lost or bios:
                if self.last:
                    self.b.bios()
                    self.last.clear()
            if self.hot or self.lost:                       # при перегреве проверку сразу прерываем
                self.test = {i: 0 for i in self.test}
            hold = {i for i, t in self.test.items() if t > now}
            for i in [i for i in self.test if i not in hold]:
                del self.test[i]
                if self.lost or bios:
                    self.b.bios()
            for i in ALL:
                if i in hold:
                    p = 100 if i == 'aio' else 0            # водянку не останавливаем никогда
                elif self.lost or bios:
                    continue
                elif self.hot:
                    p = 100
                else:
                    p = l['man'][i] if l['mode'] == 'manual' else self.auto(i)
                try:
                    was = self.b.pct(self.ch(i))
                    if i in self.last and was is not None and abs(was - self.last[i]) > 3:
                        self.over += 1
                        if self.over == 5:
                            self.alert('over', '⚠️ Плата перебивает заданные обороты. Проверь Q-Fan в BIOS.')
                    self.b.put(self.ch(i), p)
                    if i not in hold or not bios:
                        self.last[i] = p
                except OSError as e:
                    self.alert('io' + i, '⚠️ %s: плата не приняла команду (%s).' % (FANS[i]['name'], e.strerror))
            self.learn()
            for i in ALL:
                if self.b.rpm(self.ch(i)) == 0 and (self.b.pct(self.ch(i)) or 0) >= 30:
                    self.zero.setdefault(i, now)
                    if now - self.zero[i] > 20 and self.zero[i] >= 0:
                        self.alert('zero' + i, '⛔ Водянка: 0 об/мин! Проверь помпу и разъём CPU_FAN, лучше останови майнинг на CPU.' if i == 'aio' else '⛔ %s вентилятор стоит (0 об/мин). Проверь разъём и сам вентилятор.' % FANS[i]['name'])
                else:
                    self.zero.pop(i, None)

    def run(self):
        while not self.stop.is_set():
            try:
                self.tick()
            except Exception as e:
                say('ошибка цикла:', type(e).__name__, e)
                self.b.bios()
                self.last.clear()
            self.wake.wait(TICK)
            self.wake.clear()

    # --- команды из панели и бота
    def live(self, d):
        with self.lock:
            was = self.s['live']['mode']
            if d.get('mode') == 'manual' and was == 'bios':
                self.apply('bios')                          # от оборотов BIOS и крутим
            elif d.get('mode') == 'auto' and self.s['active'] == 'bios':
                self.apply(self.s.get('prev') if any(p['id'] == self.s.get('prev') and p['mode'] == 'auto' for p in self.s['profiles']) else next((p['id'] for p in self.s['profiles'] if p['mode'] == 'auto'), 'bios'))
            if 'idle' in d:
                self.s['idle'] = d['idle'] is True
                self.save()
            l = copy.deepcopy(self.s['live'])
            if 'mode' in d:
                if d['mode'] not in ('auto', 'manual', 'bios'):
                    raise Bad('Неизвестный режим')
                l['mode'] = d['mode']
            for k in ('gpu', 'cpu', 'wat'):
                if k in d:
                    l[k] = check_curve(d[k], LOW_AIO if k == 'wat' else LOW)
            for k in ('min', 'man'):
                if k in d:
                    if not isinstance(d[k], dict) or any(i not in ALL for i in d[k]):
                        raise Bad('Неизвестный вентилятор')
                    for i, v in d[k].items():
                        l[k][i] = max(floor(i), num(v, LOW, 100, FANS[i]['name'])) if i == 'rear' else num(v, floor(i), 100, FANS[i]['name'])
            if l != self.s['live']:
                self.s['live'] = l
                self.cur = self.curw = 0
                self.save()
        self.wake.set()

    def apply(self, pid):
        with self.lock:
            p = self.biosprof() if pid == 'bios' else next((p for p in self.s['profiles'] if p['id'] == pid), None)
            if not p:
                raise Bad('Такого профиля уже нет')
            if self.s['active'] != 'bios':
                self.s['prev'] = self.s['active']
            self.s['active'], self.cur, self.curw = pid, 0, 0
            self.s['live'] = {k: copy.deepcopy(p[k]) for k in KEYS}
            self.save()
        self.wake.set()
        return p['name']

    def keep(self, name=None, note=''):
        """name=None: записать в текущий профиль, иначе создать новый."""
        with self.lock:
            l = self.s['live']
            if l['mode'] == 'bios':
                raise Bad('В режиме BIOS сохранять нечего. Включи «Авто» или «Ручной»')
            if name is None:
                if self.s['active'] == 'bios':
                    raise Bad('«Как в BIOS» не перезаписывается. Сохрани как новый')
                p = self.active()
                if not p:
                    raise Bad('Профиль удалён, сохрани как новый')
            else:
                name, note = text(name, 24, 'Имя', True), text(note, 48, 'Подпись')
                if name.lower() == 'как в bios' or any(q['name'].lower() == name.lower() for q in self.s['profiles']):
                    raise Bad('Профиль «%s» уже есть' % name)
                if len(self.s['profiles']) >= 20:
                    raise Bad('Уже 20 профилей, удали лишний')
                p = dict(id=secrets.token_hex(4), name=name, note=note)
                self.s['profiles'].append(p)
                self.s['active'] = p['id']
            for k in KEYS:
                p[k] = copy.deepcopy(l[k])
            self.save()
            return p['name']

    def edit(self, pid, name, note):
        with self.lock:
            name, note = text(name, 24, 'Имя', True), text(note, 48, 'Подпись')
            p = next((p for p in self.s['profiles'] if p['id'] == pid), None)
            if not p:
                raise Bad('Такого профиля уже нет')
            if any(q is not p and q['name'].lower() == name.lower() for q in self.s['profiles']):
                raise Bad('Профиль «%s» уже есть' % name)
            p['name'], p['note'] = name, note
            self.save()

    def drop(self, pid):
        with self.lock:
            if len(self.s['profiles']) < 2:
                raise Bad('Последний профиль удалить нельзя')
            self.s['profiles'] = [p for p in self.s['profiles'] if p['id'] != pid]
            self.save()

    def spin(self, i):
        if i not in ALL:
            raise Bad('Неизвестный вентилятор')
        with self.lock:
            if self.hot or self.lost or self.g.get() is None:
                raise Bad('Сейчас нельзя: перегрев или не читается температура')
            if self.test:
                raise Bad('Подожди, идёт проверка другого вентилятора')
            self.test[i] = time.monotonic() + 15
        self.wake.set()

    def view(self):
        with self.lock:
            fans = [dict(id=i, name=FANS[i]['name'], hdr=FANS[i]['hdr'], ch=self.ch(i), rpm=self.b.rpm(self.ch(i)),
                         pct=self.b.pct(self.ch(i)), test=max(0, int(math.ceil(self.test[i] - time.monotonic()))) if i in self.test else None, stuck=i in self.zero, why=self.why(i)) for i in ALL]
            return dict(version=VERSION, host=socket.gethostname(), gpu=self.g.get(), gpu_name=self.g.name, cpu=self.b.cpu(), want=self.want,
                        fans=fans, live=copy.deepcopy(self.s['live']), active=self.s['active'],
                        dirty=self.dirty(), idle=self.s['idle'], resting=self.load == 0 and self.s['live']['mode'] == 'auto', hot=self.hot, lost=self.lost, guard=dict(self.s['guard']),
                        profiles=[dict(id=p['id'], name=p['name'], note=p['note'], mode=p['mode']) for p in [self.biosprof()] + self.s['profiles']], bios=dict(self.s['bios']))


# ---------------------------------------------------------------- веб-панель
def pw_hash(pw, salt=None):
    salt = salt or secrets.token_bytes(16)
    return base64.b64encode(salt + hashlib.pbkdf2_hmac('sha256', pw.encode(), salt, 200000)).decode()


def pw_ok(pw, h):
    raw = base64.b64decode(h)
    return hmac.compare_digest(pw_hash(pw, raw[:16]), h)


def docker_nets():
    """Сети контейнеров: арендаторам панель не показываем."""
    nets = []
    try:
        with open('/proc/net/route') as f:
            for l in f.readlines()[1:]:
                p = l.split()
                if re.match(r'(docker|br-|veth|clore)', p[0]) and p[1] != '00000000':
                    ip, mask = (socket.inet_ntoa(struct.pack('<L', int(x, 16))) for x in (p[1], p[7]))
                    nets.append(ipaddress.ip_network(ip + '/' + mask, strict=False))
    except (OSError, ValueError, IndexError):
        pass
    return nets


def ip_ok(ip):
    a = ipaddress.ip_address(ip)
    if a.is_loopback:
        return True
    if not (a.is_private or a in ipaddress.ip_network('100.64.0.0/10')):
        return False
    return not any(a in n for n in docker_nets())


class Web(socketserver.ThreadingMixIn, http.server.HTTPServer):
    daemon_threads = True
    allow_reuse_address = True

    def __init__(self, addr, eng, conf):
        super().__init__(addr, Handler)
        self.eng, self.conf, self.fails = eng, conf, {}

    def handle_error(self, request, client_address):
        pass


class Handler(http.server.BaseHTTPRequestHandler):
    server_version, sys_version, timeout = 'case-fan', '', 20

    def log_message(self, *a):
        pass

    def out(self, code, body, ctype='application/json; charset=utf-8', extra=()):
        if not isinstance(body, bytes):
            body = json.dumps(body, ensure_ascii=False).encode()
        self.send_response(code)
        self.send_header('Content-Type', ctype)
        self.send_header('Content-Length', str(len(body)))
        self.send_header('Cache-Control', 'no-store')
        self.send_header('X-Frame-Options', 'DENY')
        self.send_header('X-Content-Type-Options', 'nosniff')
        self.send_header('Content-Security-Policy', "default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline' https://fonts.googleapis.com; font-src https://fonts.gstatic.com; connect-src 'self'; img-src data:; form-action 'none'; base-uri 'none'")
        for k, v in extra:
            self.send_header(k, v)
        self.end_headers()
        self.wfile.write(body)

    def sign(self, exp):
        key = (self.server.conf['secret'] + self.server.conf['password']).encode()
        return '%d.%s' % (exp, hmac.new(key, str(exp).encode(), 'sha256').hexdigest())

    def authed(self):
        m = re.search(r'(?:^|;\s*)cf=(\d{1,12})\.([0-9a-f]{64})(?:;|$)', self.headers.get('Cookie', ''))
        return bool(m) and int(m.group(1)) > time.time() and hmac.compare_digest(self.sign(int(m.group(1))), m.group(1) + '.' + m.group(2))

    def gate(self):
        if ip_ok(self.client_address[0]):
            return True
        self.out(403, {'error': 'Доступ только из локальной сети'})
        return False

    def do_GET(self):
        if not self.gate():
            return
        path = self.path.split('?')[0]
        if path == '/':
            self.out(200, PAGE.encode(), 'text/html; charset=utf-8')
        elif path == '/api/state':
            self.out(200, self.server.eng.view()) if self.authed() else self.out(401, {'error': 'Нужен пароль'})
        else:
            self.out(404, {'error': 'Нет такой страницы'})

    def do_POST(self):
        if not self.gate():
            return
        try:
            n = int(self.headers.get('Content-Length', '0'))
            if not 0 <= n <= 20000 or 'application/json' not in self.headers.get('Content-Type', ''):
                raise ValueError
            d = json.loads(self.rfile.read(n).decode())
            if not isinstance(d, dict):
                raise ValueError
        except ValueError:
            return self.out(400, {'error': 'Неверный запрос'})
        if self.path == '/api/login':
            return self.login(d)
        if not self.authed():
            return self.out(401, {'error': 'Нужен пароль'})
        e, a = self.server.eng, self.path
        try:
            if a == '/api/live':
                e.live(d)
            elif a == '/api/apply':
                e.apply(d.get('id'))
            elif a == '/api/save':
                e.keep()
            elif a == '/api/new':
                e.keep(d.get('name') or '', d.get('note'))
            elif a == '/api/edit':
                e.edit(d.get('id'), d.get('name'), d.get('note'))
            elif a == '/api/delete':
                e.drop(d.get('id'))
            elif a == '/api/spin':
                e.spin(d.get('id'))
            elif a == '/api/logout':
                return self.out(200, {}, extra=[('Set-Cookie', 'cf=; Path=/; Max-Age=0')])
            else:
                return self.out(404, {'error': 'Нет такой команды'})
        except Bad as x:
            return self.out(400, {'error': str(x)})
        self.out(200, e.view())

    def login(self, d):
        ip, now, f = self.client_address[0], time.monotonic(), self.server.fails
        recent = [t for t in f.get(ip, []) if now - t < 300]
        if len(recent) >= 5:
            return self.out(429, {'error': 'Много неверных попыток. Подожди 5 минут'})
        if not isinstance(d.get('password'), str) or len(d['password']) > 200 or not pw_ok(d['password'], self.server.conf['password']):
            f[ip] = recent + [now]
            time.sleep(1)
            return self.out(403, {'error': 'Пароль не подошёл'})
        f.pop(ip, None)
        self.out(200, {}, extra=[('Set-Cookie', 'cf=%s; Path=/; Max-Age=2592000; HttpOnly; SameSite=Strict' % self.sign(int(time.time()) + 2592000))])


# ---------------------------------------------------------------- картинка для бота
def picture(v):
    """PNG с корпусом. None, если нет Pillow или шрифта с кириллицей: тогда бот шлёт текст."""
    try:
        from PIL import Image, ImageDraw, ImageFont
    except ImportError:
        return None
    fonts = [p for p in ('/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf', '/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf') if os.path.exists(p)]
    if not fonts:
        return None
    Z = 2
    W, H = 1000, 760
    bg = Image.new('RGB', (W, 1))
    stops = [(0, (74, 48, 38)), (.4, (28, 42, 55)), (1, (23, 65, 92))]
    for x in range(W):
        t = x / (W - 1.0)
        a, b = next((p, q) for p, q in zip(stops, stops[1:]) if t <= q[0])
        k = (t - a[0]) / (b[0] - a[0])
        bg.putpixel((x, 0), tuple(int(a[1][j] + (b[1][j] - a[1][j]) * k) for j in range(3)))
    im = bg.resize((W * Z, H * Z))
    d = ImageDraw.Draw(im)
    s = lambda *a: [q * Z for q in a]

    def txt(x, y, t, size, col=(255, 255, 255)):
        f = ImageFont.truetype(fonts[0], size * Z)
        b = d.textbbox((0, 0), t, font=f) if hasattr(d, 'textbbox') else (0, 0) + d.textsize(t, font=f)
        d.text((x * Z - (b[0] + b[2]) / 2, y * Z - (b[1] + b[3]) / 2), t, font=f, fill=col)

    def box(x0, y0, x1, y1, r, col):
        d.rectangle(s(x0 + r, y0, x1 - r, y1), fill=col)
        d.rectangle(s(x0, y0 + r, x1, y1 - r), fill=col)
        for x, y in ((x0, y0), (x1 - 2 * r, y0), (x0, y1 - 2 * r), (x1 - 2 * r, y1 - 2 * r)):
            d.ellipse(s(x, y, x + 2 * r, y + 2 * r), fill=col)

    def flow(p, c0, c1):
        for n in range(40):
            if n % 3 == 2:
                continue
            q = []
            for t in (n / 40.0, (n + 1) / 40.0):
                q += [((1 - t) ** 3 * p[0][j] + 3 * (1 - t) ** 2 * t * p[1][j] + 3 * (1 - t) * t * t * p[2][j] + t ** 3 * p[3][j]) * Z for j in (0, 1)]
            d.line(q, fill=tuple(int(c0[j] + (c1[j] - c0[j]) * n / 40.0) for j in range(3)), width=5 * Z)

    cool, warm, ink = (88, 183, 240), (255, 159, 90), (15, 24, 33)

    def heat(t, g, d):
        return (255, 255, 255) if t is None else (255, 107, 87) if t >= g else (255, 230, 0) if t >= g - d else (124, 203, 250)
    hg, hc = heat(v['gpu'], v['guard']['gpu'], 13), heat(v['cpu'], v['guard']['cpu'], 15)
    flow(((740, 140), (600, 60), (330, 160), (250, 230)), cool, warm)
    flow(((740, 380), (560, 470), (340, 420), (250, 280)), cool, warm)
    flow(((740, 620), (520, 720), (240, 640), (170, 350)), cool, warm)
    box(330, 24, 650, 84, 14, ink)
    w = next(f for f in v['fans'] if f['id'] == 'aio')
    txt(490, 54, 'Водянка %s%%' % (w['pct'] if w['pct'] is not None else '?'), 27)
    box(300, 340, 680, 530, 24, ink)
    box(300, 512, 680, 530, 9, hg)
    txt(490, 376, v['gpu_name'][:18], 26, (201, 214, 225))
    txt(490, 448, '%s°' % (v['gpu'] if v['gpu'] is not None else '?'), 82, hg)
    pos = dict(top=(850, 130), mid=(850, 370), low=(850, 610), rear=(135, 250), aio=(490, 198))
    for f in v['fans']:
        x, y = pos[f['id']]
        pump = f['id'] == 'aio'
        col = (229, 72, 60) if f['stuck'] else (95, 214, 176) if pump else warm if f['id'] == 'rear' else cool
        d.ellipse(s(x - 98, y - 98, x + 98, y + 98), fill=col)
        d.ellipse(s(x - 92, y - 92, x + 92, y + 92), fill=(16, 26, 35))
        dim = tuple(int(c * .55) for c in col)
        for n in range(7):
            a = n * 360 / 7.0
            pt = lambda r, g: ((x + r * math.cos(math.radians(g))) * Z, (y + r * math.sin(math.radians(g))) * Z)
            d.polygon([pt(38, a), pt(62, a + 9), pt(86, a + 32), pt(87, a + 47), pt(86, a + 62), pt(62, a + 43), pt(38, a + 34)], fill=dim)
        d.ellipse(s(x - 46, y - 46, x + 46, y + 46), fill=(16, 26, 35))
        pct = '%s%%' % (f['pct'] if f['pct'] is not None else '?')
        if pump:
            txt(x, y - 20, 'CPU', 15, (201, 214, 225))
            txt(x, y + 8, '%s°' % (v['cpu'] if v['cpu'] is not None else '?'), 32, hc)
        else:
            txt(x, y, pct, 30)
        box(x - 104, y + 88, x + 104, y + 122, 17, ink)
        txt(x, y + 105, 'Помпа ' + pct if pump else '%s %s' % (f['name'], f['rpm'] if f['rpm'] is not None else '?'), 21)
    b = io.BytesIO()
    im.resize((W, H), getattr(Image, 'LANCZOS', 1)).save(b, 'PNG')
    return b.getvalue()


# ---------------------------------------------------------------- Telegram
class Bot(threading.Thread):
    ICON = dict(bios='↩️', quiet='🌙', bal='⚖️', rent='💼', max='🚀')
    MODE = dict(auto='Авто', manual='Ручной', bios='BIOS')

    def __init__(self, eng, conf):
        super().__init__(daemon=True)
        self.e, self.c, self.await_name, self.outbox = eng, conf, False, []
        eng.notify = self.queue
        threading.Thread(target=self.sender, daemon=True).start()

    def call(self, method, data, photo=None, timeout=20):
        if photo:
            bd = secrets.token_hex(12)
            parts = b''.join(('--%s\r\nContent-Disposition: form-data; name="%s"\r\n\r\n%s\r\n' % (bd, k, v if isinstance(v, str) else json.dumps(v))).encode() for k, v in data.items())
            body = parts + ('--%s\r\nContent-Disposition: form-data; name="photo"; filename="rig.png"\r\nContent-Type: image/png\r\n\r\n' % bd).encode() + photo + ('\r\n--%s--\r\n' % bd).encode()
            ct = 'multipart/form-data; boundary=' + bd
        else:
            body, ct = json.dumps(data).encode(), 'application/json'
        rq = urllib.request.Request('%s/bot%s/%s' % (TGAPI, self.c['token'], method), body, {'Content-Type': ct})
        try:
            with urllib.request.urlopen(rq, timeout=timeout) as r:
                return json.loads(r.read().decode())['result']
        except urllib.error.HTTPError as x:
            try:
                why = json.loads(x.read().decode()).get('description', '')
            except ValueError:
                why = ''
            if 'not modified' in why:
                return None
            raise IOError('Telegram %d: %s' % (x.code, why))       # без адреса: в нём токен
        except (OSError, ValueError, KeyError) as x:
            raise IOError('нет связи с Telegram (%s)' % type(x).__name__)

    def queue(self, msg):
        if self.c.get('chat'):
            self.outbox.append(msg)

    def sender(self):
        while True:
            if self.outbox:
                try:
                    self.call('sendMessage', dict(chat_id=self.c['chat'], text='%s\n%s' % (socket.gethostname(), self.outbox[0])))
                    self.outbox.pop(0)
                except IOError as x:
                    say(x)
                    del self.outbox[:-20]
                    time.sleep(20)
            time.sleep(1)

    def caption(self, v):
        n = lambda x, u='': '?' if x is None else '%d%s' % (x, u)
        p = next((p['name'] for p in v['profiles'] if p['id'] == v['active']), 'без имени')
        head = '⚙️ Управляет BIOS' if v['live']['mode'] == 'bios' else '%s %s, профиль «%s»%s' % ('🌀' if v['live']['mode'] == 'auto' else '🎚', self.MODE[v['live']['mode']], p, ', изменён' if v['dirty'] else '')
        l = [head, 'Видеокарта %s, процессор %s' % (n(v['gpu'], '°'), n(v['cpu'], '°'))]
        l += ['%s: %s, %s об/мин%s' % (f['name'], n(f['pct'], '%'), n(f['rpm']), ' ⛔ стоит' if f['stuck'] else '') for f in v['fans']]
        if v['hot']:
            l.insert(1, '🔥 Перегрев' + ('' if v['live']['mode'] == 'bios' else ', всё на 100%'))
        if v['lost']:
            l.insert(1, '⚠️ Температура не читается, управляет BIOS')
        if v['resting']:
            l.insert(1, '💤 Нагрузки нет, кручу тихо')
        return '\n'.join(l)

    def keys(self, v, page):
        b = lambda t, d: dict(text=t, callback_data=d)
        if page == 'man':
            rows = [[b('−10', 'f:%s:-10' % f['id']), b('%s %d%%' % (f['name'], v['live']['man'][f['id']]), 'v:man'), b('+10', 'f:%s:10' % f['id'])] for f in v['fans']]
            return rows + [[b('Корпус %d%%' % x, 'a:%d' % x) for x in (30, 60, 100)], [b('◀️ Назад', 'v:main'), b('💾 Как профиль', 'n')]]
        m = v['live']['mode']
        rows = [[b(('✅ ' if m == k else i + ' ') + self.MODE[k], 'm:' + k) for k, i in (('auto', '🌀'), ('manual', '🎚'), ('bios', '⚙️'))]]
        ps = [b(('✅ ' if p['id'] == v['active'] and m != 'bios' else self.ICON.get(p['id'], '📌') + ' ') + p['name'], 'p:' + p['id']) for p in v['profiles']]
        rows += [ps[i:i + 2] for i in range(0, len(ps), 2)]
        return rows + [[b('💾 Сохранить', 's'), b('➕ Как новый', 'n')], [b('🔄 Обновить', 'v:main')]]

    def show(self, page='main', msg=None):
        v = self.e.view()
        cap, kb = self.caption(v), dict(inline_keyboard=self.keys(v, page))
        try:
            pic = picture(v)
        except Exception as x:
            say('картинка не получилась:', type(x).__name__, x)
            pic = None
        base = dict(chat_id=self.c['chat'], reply_markup=kb)
        if msg and bool(msg.get('photo')) == bool(pic):
            base['message_id'] = msg['message_id']
            if pic:
                self.call('editMessageMedia', dict(base, media=dict(type='photo', media='attach://photo', caption=cap)), pic)
            else:
                self.call('editMessageText', dict(base, text=cap))
        elif pic:
            self.call('sendPhoto', dict(base, caption=cap), pic)
        else:
            self.call('sendMessage', dict(base, text=cap))

    def message(self, m):
        t, uid = (m.get('text') or '').strip(), m.get('from', {}).get('id')
        if m.get('chat', {}).get('type') != 'private' or time.time() - m.get('date', 0) > 300:
            return
        code = self.c.get('pair')
        if code and t.startswith('/start ') and time.time() < self.c.get('pair_until', 0):
            if hmac.compare_digest(t[7:].strip().encode(), code.encode()):
                self.c.update(chat=uid, pair=None)
                store(CONF, self.c)
                self.call('sendMessage', dict(chat_id=uid, text='Готово, бот слушает только тебя.'))
                return self.show()
        if uid != self.c.get('chat'):
            return
        if self.await_name and t and not t.startswith('/'):
            name, _, note = t.partition('|')
            try:
                n = self.e.keep(name, note)
            except Bad as x:
                return self.call('sendMessage', dict(chat_id=uid, text='%s. Напиши ещё раз или нажми /menu' % x))
            self.await_name = False
            self.call('sendMessage', dict(chat_id=uid, text='Профиль «%s» сохранён.' % n))
        self.await_name = False
        self.show()

    def button(self, q):
        d, msg, note, page = q.get('data', ''), q.get('message'), None, 'main'
        if q['from']['id'] != self.c.get('chat'):
            return
        k, _, a = d.partition(':')
        try:
            if k == 'm':
                self.e.live(dict(mode=a))
                page = 'man' if a == 'manual' else 'main'
            elif k == 'p':
                note = 'Включён «%s»' % self.e.apply(a)
            elif k == 'f':
                i, _, dv = a.partition(':')
                old = self.e.view()['live']['man'][i]
                self.e.live(dict(mode='manual', man={i: max(floor(i), min(100, old + int(dv)))}))
                page = 'man'
            elif k == 'a':
                self.e.live(dict(mode='manual', man=every(int(a))))
                page = 'man'
            elif k == 's':
                note = 'Сохранено в «%s»' % self.e.keep()
            elif k == 'n':
                if self.e.view()['live']['mode'] == 'bios':
                    raise Bad('В режиме BIOS сохранять нечего. Включи «Авто» или «Ручной»')
                self.await_name = True
                self.call('answerCallbackQuery', dict(callback_query_id=q['id']))
                return self.call('sendMessage', dict(chat_id=self.c['chat'], text='Напиши имя профиля. Подпись можно добавить через черту:\nНочь | тихо, окно открыто'))
            elif k == 'v':
                page = a
        except (Bad, KeyError, ValueError) as x:
            note = str(x) if isinstance(x, Bad) else 'Кнопка устарела, нажми /menu'
        try:
            self.call('answerCallbackQuery', dict(callback_query_id=q['id'], text=note or ''))
        except IOError:
            pass
        if k in 'mpfa':
            time.sleep(1.2)            # даём вентиляторам отреагировать
        self.show(page, msg)

    def run(self):
        off, first = 0, True
        try:
            self.call('setMyCommands', dict(commands=[dict(command='menu', description='Показать пульт')]))
        except IOError as x:
            say(x)
        while True:
            try:
                ups = self.call('getUpdates', dict(offset=off, timeout=25, allowed_updates=['message', 'callback_query']), timeout=40) or []
            except IOError as x:
                say(x)
                time.sleep(15)
                continue
            for u in ups:
                off = u['update_id'] + 1
                try:
                    if 'message' in u:
                        self.message(u['message'])
                    elif 'callback_query' in u and not first:     # старые нажатия после перезапуска не выполняем
                        self.button(u['callback_query'])
                except Exception as x:
                    say('бот:', type(x).__name__, x)
            first = False


# ---------------------------------------------------------------- команды в консоли
def root():
    if os.geteuid() != 0:
        sys.exit('Запусти от root')


def sysctl(*a):
    return subprocess.call(('systemctl',) + a)


def ask_password():
    while True:
        a = getpass.getpass('Придумай пароль для панели (не короче 8 символов, ввод не виден): ')
        if len(a) < 8:
            print('Коротко, нужно хотя бы 8 символов.')
        elif a != getpass.getpass('Повтори пароль: '):
            print('Пароли не совпали, ещё раз.')
        else:
            return pw_hash(a)


def urls(port):
    o = subprocess.run(['ip', '-4', '-o', 'addr'], stdout=subprocess.PIPE).stdout.decode()
    return ['http://%s:%d' % (m.group(2), port) for m in re.finditer(r'^\d+:\s+(\S+)\s+inet ([\d.]+)', o, re.M)
            if not re.match(r'(lo|docker|br-|veth|clore)', m.group(1))]


UNIT_TEXT = '''[Unit]
Description=case-fan: пульт корпусных вентиляторов
After=network.target
[Service]
ExecStartPre=-/sbin/modprobe nct6775
ExecStart=%s run
ExecStopPost=-%s restore
Restart=always
RestartSec=10
TimeoutStopSec=15
Nice=-5
[Install]
WantedBy=multi-user.target
''' % (BIN, BIN)


def install():
    root()
    subprocess.call(['modprobe', 'nct6775'])
    if not Board.find(CHIP):
        sys.exit('Чип %s не найден. Программа сделана под hive5090A7950X, здесь ставить нельзя.' % CHIP)
    conf = load(CONF, {})
    if not conf.get('password'):
        conf['password'] = ask_password()
    conf.setdefault('secret', secrets.token_hex(32))
    conf.setdefault('port', 8787)
    try:
        import PIL                                                         # noqa: F401
        need = not os.path.exists('/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf')
    except ImportError:
        need = True
    if need:
        print('Ставлю Pillow и шрифт для картинок бота...')
        if subprocess.call(['apt-get', 'install', '-y', '--no-upgrade', 'python3-pil', 'fonts-dejavu-core'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL):
            print('Не поставилось. Не страшно: бот будет присылать текст вместо картинки.')
    if os.path.exists(UNIT):
        sysctl('stop', 'case-fan')
    store(CONF, conf)
    me = os.path.realpath(__file__)
    if me != BIN:
        shutil.copyfile(me, BIN + '.new')
        os.chmod(BIN + '.new', 0o755)
        os.replace(BIN + '.new', BIN)
    with open(UNIT, 'w') as f:
        f.write(UNIT_TEXT)
    sysctl('daemon-reload')
    sysctl('enable', 'case-fan')
    sysctl('restart', 'case-fan')
    time.sleep(3)
    if sysctl('is-active', '--quiet', 'case-fan'):
        sys.exit('Служба не запустилась. Пришли вывод: journalctl -u case-fan -n 30 --no-pager')
    m = (load(STATE, None) or defaults())['live']['mode']
    print('\nГотово, версия %s. Сейчас включён режим «%s».\nПанель: %s' % (VERSION, Bot.MODE[m], '  '.join(urls(conf['port']))))


def telegram():
    root()
    conf = load(CONF, {})
    if not conf.get('password'):
        sys.exit('Сначала установи программу: install')
    tok = getpass.getpass('Вставь токен от @BotFather (ввод не виден) и нажми Enter: ').strip()
    if not re.match(r'^\d+:[\w-]{30,}$', tok):
        sys.exit('Это не похоже на токен.')
    conf.update(token=tok, chat=None, pair=secrets.token_urlsafe(9), pair_until=time.time() + 900)
    b = Bot.__new__(Bot)
    b.c = conf
    try:
        me = b.call('getMe', {})
    except IOError as x:
        sys.exit('Не получилось: %s' % x)
    store(CONF, conf)
    sysctl('restart', 'case-fan')
    print('\nОткрой ссылку в течение 15 минут и нажми Start:\nhttps://t.me/%s?start=%s' % (me['username'], conf['pair']))


def swap(a, b):
    root()
    names = {FANS[i]['name'].lower(): i for i in IDS}
    a, b = (names.get(x.lower(), x) for x in (a, b))
    if a not in IDS or b not in IDS:
        sys.exit('Имена: верхний, средний, нижний, задний')
    sysctl('stop', 'case-fan')
    s = load(STATE, None) or defaults()
    c = s['channels']
    c[a], c[b] = c[b], c[a]
    store(STATE, s)
    sysctl('start', 'case-fan')
    print('Поменял местами: %s и %s' % (FANS[a]['name'], FANS[b]['name']))


def status():
    b = Board()
    if not b.n:
        sys.exit('Чип не найден')
    s = load(STATE, None) or defaults()
    print('Режим: %s, процессор %s°' % (Bot.MODE[s['live']['mode']], b.cpu()))
    for i in ALL:
        c = s['channels'][i]
        print('%-8s канал %d: %s%%, %s об/мин' % (FANS[i]['name'], c, b.pct(c), b.rpm(c)))


def rear_test(minutes=8.0):
    """Задний 76% и 100% по два раза, остальные закреплены. Сравниваем температуры."""
    root()
    b = Board()
    mode = lambda: (load(STATE, None) or defaults())['live']['mode']
    if not b.n:
        sys.exit('Чип не найден')
    if mode() != 'bios':
        sys.exit('Сначала включи в панели режим BIOS, иначе программа будет менять обороты во время замера.')
    rear = (load(STATE, None) or defaults())['channels']['rear']
    others = {c: max(LOW_AIO, b.pct(c) or 0) for c in SAFE_CH if c != rear}
    extra = []
    for f in sorted(glob.glob(HWROOT + '/hwmon*/temp*_input')):
        chip = open(os.path.dirname(f) + '/name').read().strip()
        if chip.startswith(('asus', 'spd5118')):
            try:
                lab = open(f.replace('_input', '_label')).read().strip()
            except OSError:
                lab = os.path.basename(f)[:-6]
            if 'cpu' not in lab.lower():
                extra.append(('Память ' + os.path.basename(os.path.dirname(f))[5:] if chip == 'spd5118' else 'Плата: ' + lab, f))

    def sample():
        o = subprocess.run(['nvidia-smi', '--query-gpu=temperature.gpu,fan.speed,power.draw', '--format=csv,noheader,nounits'],
                           stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=10).stdout.decode().splitlines()[0].split(',')
        r = {}
        for k, x in zip(('Видеокарта, °', 'Вент. видеокарты, %', 'Мощность, Вт'), o):
            try:
                r[k] = float(x)
            except ValueError:
                pass
        r['Процессор, °'] = float(b.cpu())
        for k, f in extra:
            try:
                t = int(open(f).read()) / 1000.0
                if 10 < t < 115:
                    r[k + ', °'] = t
            except (OSError, ValueError):
                pass
        r['Задний, об/мин'] = float(b.rpm(rear) or 0)
        return r

    def quit_(*_):
        raise SystemExit('\nПрервано.')
    for s in (signal.SIGTERM, signal.SIGHUP, signal.SIGINT):
        signal.signal(s, quit_)
    print('Замер на %d минут. Майнинг не трогай, корпус не открывай. Прервать: Ctrl+C, вентиляторы вернутся под BIOS.' % round(minutes * 4))
    res = {76: [], 100: []}
    try:
        for c, p in others.items():
            b.put(c, p)
        for n, p in enumerate((76, 100, 76, 100)):
            b.put(rear, p)
            t0, acc = time.monotonic(), []
            while time.monotonic() - t0 < minutes * 60:
                time.sleep(min(5, minutes * 6))
                r = sample()
                if r.get('Видеокарта, °', 99) >= 80 or r['Процессор, °'] >= 92:
                    raise SystemExit('\nСлишком горячо, замер остановлен.')
                if mode() != 'bios':
                    raise SystemExit('\nВ панели сменили режим, замер остановлен.')
                left = max(0, minutes * 60 - (time.monotonic() - t0))
                print('\rЭтап %d из 4: задний %3d%%, видеокарта %.0f°, процессор %.0f°, осталось %d:%02d  ' % (n + 1, p, r['Видеокарта, °'], r['Процессор, °'], left // 60, left % 60), end='', flush=True)
                if time.monotonic() - t0 > minutes * 60 * .6:       # первые 60% этапа ждём, пока всё прогреется
                    acc.append(r)
            print()
            keys = [k for k in acc[0] if all(k in a for a in acc)]
            res[p].append({k: sum(a[k] for a in acc) / len(acc) for k in keys})
    except (IndexError, KeyError, subprocess.SubprocessError):
        raise SystemExit('\nНе читается видеокарта, замер остановлен.')
    finally:
        b.bios()
    print('\n%-26s %8s %8s %9s %9s' % ('', '76%', '100%', 'разница', 'разброс'))
    for k in res[76][0]:
        if all(k in r for r in res[76] + res[100]):
            a, c = [r[k] for r in res[76]], [r[k] for r in res[100]]
            print('%-26s %8.1f %8.1f %+9.1f %9.1f' % (k, sum(a) / 2, sum(c) / 2, sum(c) / 2 - sum(a) / 2, max(abs(a[0] - a[1]), abs(c[0] - c[1]))))
    print('\nРазброс: насколько отличались два одинаковых этапа. Если разница не больше разброса, эффекта нет.\nВентиляторы снова под BIOS.')


def serve():
    b = Board()
    if not b.n:
        sys.exit('чип %s не найден' % CHIP)
    conf = load(CONF, {})
    if not conf.get('password'):
        sys.exit('нет пароля, выполни install')
    g = Gpu()
    g.start()
    e = Engine(b, g)

    def bye(*_):
        e.stop.set()
        e.wake.set()
    signal.signal(signal.SIGTERM, bye)
    signal.signal(signal.SIGINT, bye)
    try:
        web = Web(('0.0.0.0', conf['port']), e, conf)
        threading.Thread(target=web.serve_forever, daemon=True).start()
    except OSError as x:                       # порт занят: вентиляторы всё равно должны работать
        say('панель не запустилась, порт %s: %s' % (conf['port'], x.strerror))
    if conf.get('token'):
        Bot(e, conf).start()
    try:
        e.run()
    finally:
        with e.lock:
            b.bios()
        say('остановлен, вентиляторы под BIOS')


def main():
    a = sys.argv[1:] or ['help']
    if a[0] == 'run':
        serve()
    elif a[0] == 'install':
        install()
    elif a[0] == 'telegram':
        telegram()
    elif a[0] == 'password':
        root()
        c = load(CONF, {})
        c['password'] = ask_password()
        store(CONF, c)
        sysctl('restart', 'case-fan')
    elif a[0] == 'status':
        status()
    elif a[0] == 'restore':
        b = Board()
        if b.n:
            b.bios()
    elif a[0] == 'rear-test':
        rear_test(float(a[1]) if len(a) > 1 else 8.0)
    elif a[0] == 'swap' and len(a) == 3:
        swap(a[1], a[2])
    elif a[0] == 'uninstall':
        root()
        sysctl('disable', '--now', 'case-fan')
        for f in (UNIT, BIN):
            if os.path.exists(f):
                os.remove(f)
        sysctl('daemon-reload')
        print('Удалено, вентиляторы под BIOS. Профили остались в', DIR)
    else:
        print('case-fan %s\n  status     показать обороты\n  telegram   подключить бота\n  password   сменить пароль панели\n'
              '  swap A B   поменять вентиляторы местами (верхний средний нижний задний)\n  rear-test  сравнить задний на 76%% и 100%% (32 минуты)\n  uninstall  удалить программу' % VERSION)


PAGE = r'''<!doctype html>
<html lang="ru"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Вентиляторы</title>
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Golos+Text:wght@400;500;600&family=Unbounded:wght@400;500&display=swap">
<style>
:root{color-scheme:dark;--bg:#16212C;--pit:#0F1821;--panel:#213040;--ink:#EDF3F8;--soft:#B9C8D6;--cool:#58B7F0;--warm:#FF9F5A;--line:#4B6279}
*{box-sizing:border-box}[hidden]{display:none!important}
body{margin:0;background:var(--bg);color:var(--ink);font:15px/1.4 'Golos Text',system-ui,sans-serif}
button,input{font:inherit;color:inherit}button{cursor:pointer}button:disabled{opacity:.45;cursor:default}
:focus-visible{outline:3px solid #fff;outline-offset:2px}
#app{max-width:1500px;margin:auto;padding:24px 32px 28px;display:flex;flex-direction:column;gap:18px}
header{display:flex;flex-wrap:wrap;align-items:center;justify-content:space-between;gap:14px 24px}
h1{margin:0;font:500 20px Unbounded,system-ui,sans-serif}h2{margin:0;font-size:19px;font-weight:600}p{margin:0}
.seg{display:flex;gap:4px;padding:4px;background:var(--pit);border-radius:26px}
.seg button{min-height:44px;padding:0 26px;border:0;border-radius:22px;background:none;font-weight:500}
.seg [aria-pressed=true]{background:var(--ink);color:#0B1822}
#note{padding:12px 18px;border-radius:14px;background:#6B2D17;font-weight:500}
#why{padding:12px 16px;border-radius:12px;background:var(--bg)}#why b{display:block;font-size:17px;font-weight:600}
#idlebox{display:flex;gap:12px;align-items:flex-start;cursor:pointer}#idlebox input{flex:none;width:22px;height:22px;margin:0;accent-color:var(--cool)}#idlebox small{display:block;font-size:13px;color:var(--soft)}
#testbar{padding:14px 20px;border-radius:14px;background:var(--ink);color:#0B1822;font-size:18px;font-weight:600}
main{display:flex;flex-wrap:wrap;gap:24px;align-items:flex-start}
.left{flex:999 1 560px;min-width:0}.right{flex:1 1 380px;min-width:0;display:flex;flex-direction:column;gap:24px}
.case{container-type:inline-size;position:relative;width:100%;aspect-ratio:8/7}.case>svg{position:absolute;inset:0;width:100%;height:100%}
.num{transition:fill .4s;font-family:Unbounded,system-ui,sans-serif;font-weight:500;fill:#fff}
.fan{position:absolute;width:18.5%;padding:0;border:0;border-radius:16%;background:none;--c:var(--cool)}
.fan.rear{--c:var(--warm)}.fan.stuck{--c:#FF6B57}
.fan svg{display:block;width:100%}.fan .fr{fill:#101A23;stroke:#40566B;stroke-width:2}
.fan[aria-pressed=true] .fr{stroke:#fff;stroke-width:3.5}
.fan .rim{fill:#1E2E3C;stroke:var(--c);stroke-width:3}.fan .bl{fill:var(--c);fill-opacity:.5;transform-origin:50px 50px;animation:spin 1.5s linear infinite}
.tag{position:absolute;left:50%;bottom:-13px;transform:translateX(-50%);padding:3px 12px;border-radius:14px;background:var(--pit);font-size:14px;white-space:nowrap}
.fan[aria-pressed=true] .tag{background:#fff;color:#0B1822}
.aio{position:absolute;left:22%;top:5.71%;width:49%;height:9.72%;padding:0 3% 0 0;border:2px solid #40566B;border-radius:10px;background:none;text-align:right;display:flex;flex-direction:column;justify-content:center;font-size:min(1.72cqw,18px);line-height:1.25}.aio b{font:500 1.25em Unbounded,system-ui,sans-serif}.aio[aria-pressed=true]{border-color:#fff;box-shadow:0 0 0 1px #fff}.aio.stuck{border-color:#FF6B57}
.rb{fill:#5FD6B0;fill-opacity:.6;transform-box:fill-box;transform-origin:center;animation:spin 1.5s linear infinite}.fan.pump{--c:#5FD6B0;left:33.25%;top:24.3%}.fan.pump.hot{--c:#FF6B57}
.aio i{font-style:normal}.aio em{display:none;font-style:normal}
@container (max-width:700px){.aio em{display:inline}.aio{font-size:2.5cqw}.aio i{display:none}.aio b{font-size:1.5em}.tag{font-size:max(10px,2.1cqw)!important}}
@container (max-width:480px){.tag{font-size:9px!important;padding:1px 5px!important;bottom:-8px!important}}
@keyframes spin{to{transform:rotate(-360deg)}}@keyframes flow{to{stroke-dashoffset:-96}}
.air{animation:flow 1.6s linear infinite}
.panel{padding:20px 22px 22px;background:var(--panel);border-radius:20px;display:flex;flex-direction:column;gap:14px}
.row{display:flex;flex-wrap:wrap;gap:10px;align-items:center}.sp{justify-content:space-between}
.tab{display:flex;align-items:center;gap:6px;min-height:40px;padding:0 9px;border:2px solid transparent;border-radius:20px;background:none}
.tab[aria-pressed=true]{border-color:var(--line);background:var(--bg)}.tab i{width:14px;height:4px;border-radius:2px;background:var(--k)}
.sl label{display:flex;justify-content:space-between}.sl.on label{font-weight:600}.sl small{font-size:13px;font-weight:400;color:var(--soft);white-space:nowrap}
input[type=range]{width:100%;height:30px;margin:0;accent-color:var(--cool)}
.profs{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:10px}
.prof{position:relative}.prof>button:first-child{width:100%;height:100%;min-height:84px;text-align:left;padding:12px 40px 12px 14px;border:2px solid var(--panel);border-radius:14px;background:var(--panel);overflow-wrap:anywhere}
.prof.on>button:first-child{border-color:var(--cool);background:#1C4460}.prof b{display:block;font-size:16px;font-weight:600}.prof span{font-size:14px}
.pen{position:absolute;top:6px;right:6px;width:36px;height:36px;padding:9px;border:0;border-radius:10px;background:none}.pen:hover{background:#ffffff1f}.pen svg{display:block}
.btn{min-height:46px;padding:0 20px;border:2px solid var(--line);border-radius:23px;background:none;font-weight:500}
.btn.go{border-color:var(--cool);background:var(--cool);color:#0B1822;font-weight:600}.btn.sm{min-height:40px;padding:0 16px}.grow{flex:1 1 150px}
#cwrap{position:relative;flex:1 1 auto;min-height:190px}#curve{position:absolute;inset:0;width:100%;height:100%;display:block;touch-action:none;user-select:none}#curve .pt{cursor:grab}
dialog{width:min(420px,calc(100vw - 32px));padding:24px;border:0;border-radius:20px;background:var(--panel);color:var(--ink)}dialog::backdrop{background:#0B1219cc}
form{display:flex;flex-direction:column;gap:14px}.f{display:flex;flex-direction:column;gap:6px}
.f input{min-height:46px;padding:0 14px;border:2px solid var(--line);border-radius:12px;background:var(--bg);width:100%}
.err{color:#FFB59E;min-height:21px}
#login{min-height:100vh;display:grid;place-items:center;padding:20px}#login form{width:min(380px,100%)}
#toast{position:fixed;left:50%;bottom:24px;transform:translateX(-50%);max-width:calc(100vw - 32px);padding:12px 20px;border-radius:14px;background:var(--ink);color:#0B1822;font-weight:500}
@media(max-width:600px){#app{padding:16px 14px 24px}.seg{width:100%}.seg button{flex:1;padding:0 8px}.tag{font-size:11px;padding:2px 8px;bottom:-10px}}
@media(prefers-reduced-motion:reduce){.fan .bl,.air,.rb{animation:none!important}}
#profs .prof>button:first-child{padding-right:84px}#profs .prof>button:only-of-type{padding-right:14px}@media(max-width:700px){#profs{grid-template-columns:minmax(0,1fr)}#profs .prof>button:first-child{min-height:64px}}.bin{right:44px;color:#FFB0A3}.pen:not(.bin){right:6px}
.sure{position:absolute;inset:0;display:flex;align-items:center;justify-content:space-between;gap:8px;flex-wrap:wrap;padding:6px 14px;border-radius:14px;background:#5A2C24;overflow:hidden}.sure>div{display:flex;gap:6px}.sure button{min-height:34px;padding:0 14px;border:2px solid #A9685C;border-radius:17px;background:none}.sure .yes{border-color:#FF6B57;background:#FF6B57;color:#1B0A07;font-weight:600}
#bars{flex:1 1 200px;min-width:0;display:flex;flex-direction:column;gap:6px}#bars:not(:has(p:not([hidden]))){flex:0 0 0;display:none}
.card{background:var(--panel);border-radius:20px;padding:18px}
.left{overflow:clip;display:flex;flex-direction:column;gap:12px;padding:18px;border-radius:20px;background:linear-gradient(#3A4D60,#243342)}
.room{position:relative;width:100%;aspect-ratio:732/522}.case{position:absolute;width:109.29%;left:-4.645%;top:-6.13%}
.psu{flex:1 0 60px;display:flex;align-items:center;justify-content:space-between;padding:0 24px;border-radius:12px;background:#1B2732;color:var(--soft)}
.psu span{white-space:nowrap}.psu i{flex:0 1 140px;height:38px;background:repeating-linear-gradient(#0F1821 0 6px,transparent 6px 16px)}
.right{gap:14px}.right .panel{padding:0;background:none;border-radius:0;flex:1}.who{display:flex;flex-direction:column;gap:10px}#spin{width:100%}
.third{flex:1 1 230px;min-width:0;display:flex;flex-direction:column;gap:14px}.prof>button:first-child{background:var(--bg);border-color:var(--bg)}.saves{margin-top:auto}
@media(min-width:1100px){
:root{--g:20px;--head:52px;--h:calc(100dvh - 3*var(--g) - var(--head))}
#app{height:100dvh;max-width:none;padding:var(--g);gap:var(--g)}header{flex:none;height:var(--head);flex-wrap:nowrap}#aiohint{display:none}#mans{flex:1;display:flex;flex-direction:column;justify-content:space-evenly}#note,#testbar{padding:8px 16px;font-size:16px}
main{flex:none;height:var(--h);display:grid;gap:var(--g);align-items:stretch;grid-template-columns:minmax(0,calc((var(--h) - 108px)*732/522 + 36px)) minmax(290px,1fr) minmax(290px,1fr)}
.left,.right,.third{min-height:0;min-width:0;height:100%}.right{overflow-y:auto}
.profs{grid-template-columns:minmax(0,1fr);overflow-y:auto;min-height:0;flex:1;grid-auto-rows:minmax(min-content,1fr)}.prof>button:first-child{min-height:58px;padding:8px 44px 8px 14px}
.saves{flex:none}.saves .btn{flex:1 1 100%}.tab{padding:0 8px;font-size:14px}}
@media(min-width:1100px) and (max-height:830px){:root{--g:14px;--head:48px}.seg button{min-height:40px}.card{padding:14px}.right{gap:8px}.right .panel{gap:6px}.right h2{font-size:17px}.who{gap:6px}#why{padding:8px 12px}#cwrap{min-height:130px}.btn{min-height:40px}.tab,.btn.sm{min-height:32px}.third{gap:10px}.prof>button:first-child{min-height:50px;padding-top:4px;padding-bottom:4px}.profs{gap:6px}#mans input,#minbox input{height:22px}#aiohint{display:none}}
@media(max-width:1099px){.left,.right,.third{flex:1 1 100%}}
</style></head><body>
<div id="login" hidden><form class="panel"><h1>Вентиляторы рига</h1><label class="f">Пароль<input type="password" name="password" autocomplete="current-password" required></label><p class="err" role="alert"></p><button class="btn go">Войти</button></form></div>
<div id="app" hidden>
<header><h1 id="host"></h1><div id="bars"><p id="note" role="status" hidden></p><p id="testbar" role="status" hidden></p></div><div class="seg" id="modes"><button data-m="auto">Авто</button><button data-m="manual">Ручной</button><button data-m="bios">BIOS</button></div></header>
<main><div class="left"><div class="room"><div class="case" id="case">
<svg viewBox="0 0 800 700" role="img" aria-label="Корпус изнутри: воздух идёт от передних вентиляторов к заднему">
<defs><linearGradient id="shell" x1="0" y1="0" x2="0" y2="1"><stop offset="0" stop-color="#3A4D60"/><stop offset="1" stop-color="#243342"/></linearGradient><linearGradient id="room" x1="1" y1="0" x2="0" y2="0"><stop offset="0" stop-color="#17374C"/><stop offset=".55" stop-color="#1A2733"/><stop offset="1" stop-color="#3A2A26"/></linearGradient><linearGradient id="air" gradientUnits="userSpaceOnUse" x1="600" y1="0" x2="170" y2="0"><stop offset="0" stop-color="#58B7F0"/><stop offset=".5" stop-color="#A9B4C0"/><stop offset="1" stop-color="#FF9F5A"/></linearGradient><linearGradient id="gc" x1="0" y1="0" x2="0" y2="1"><stop offset="0" stop-color="#5B6B7A"/><stop offset=".14" stop-color="#303D49"/><stop offset="1" stop-color="#1B252F"/></linearGradient></defs>
<rect x="34" y="32" width="732" height="522" rx="14" fill="url(#room)"/>

<rect x="196" y="128" width="336" height="412" rx="10" fill="#22384A"/><g stroke="#34536B" stroke-width="2" fill="none"><path d="M216 330H300l18 18H510M216 500H380l22-20H512M216 516H420M500 150V330"/></g>
<g fill="#3A5167"><rect x="210" y="146" width="42" height="150" rx="6"/><rect x="268" y="140" width="130" height="28" rx="6"/></g><g fill="#51697F"><rect x="432" y="150" width="11" height="156" rx="3"/><rect x="450" y="150" width="11" height="156" rx="3"/><rect x="468" y="150" width="11" height="156" rx="3"/><rect x="486" y="150" width="11" height="156" rx="3"/></g><g fill="#8FD0F6"><rect x="450" y="150" width="11" height="12" rx="3"/><rect x="486" y="150" width="11" height="12" rx="3"/></g>
<rect x="176" y="40" width="392" height="68" rx="10" fill="#0F1821"/><g id="rad"></g>
<path d="M318 214C300 160 292 140 292 108M362 214C380 160 386 140 386 108" fill="none" stroke="#0B1219" stroke-width="15"/><path d="M315 212C297 160 289 140 289 108M359 212C377 160 383 140 383 108" fill="none" stroke="#40566B" stroke-width="3"/>
<g class="air" fill="none" stroke="url(#air)" stroke-width="5" stroke-linecap="round" stroke-dasharray="26 22"><path d="M590 128C520 118 470 112 420 116C340 122 250 330 188 230"/><path d="M590 300C540 322 450 330 380 326C300 322 240 320 186 246"/><path d="M590 474C540 508 420 512 330 508C250 504 150 470 132 292"/></g>

<rect x="176" y="358" width="390" height="122" rx="14" fill="url(#gc)"/><rect id="gbar" x="176" y="466" width="390" height="5" fill="#58B7F0"/><path d="M452 384l60 76M476 384l60 76M428 384l60 76" stroke="#465665" stroke-width="7"/><text id="gname" x="200" y="396" font-size="17" fill="#C9D6E1"></text><text id="gpu" class="num" x="198" y="448" font-size="44"></text>
</svg></div></div><div class="psu"><span>Блок питания 2000 Вт</span><i></i></div></div>
<div class="right card"><div class="who"><div id="why"><b></b><span></span></div><button class="btn sm" id="spin"></button></div>
<section class="panel" id="auto"><h2>Обороты по температуре</h2><div id="cwrap"><svg id="curve" viewBox="0 0 360 196" role="group" aria-label="Кривая, точки можно двигать"></svg></div>
<div class="row sp"><div class="row" id="tabs" style="gap:2px"><button class="tab" data-c="gpu" style="--k:var(--warm)"><i></i>Видеокарта</button><button class="tab" data-c="cpu" style="--k:var(--cool)"><i></i>Процессор</button><button class="tab" data-c="wat" style="--k:#5FD6B0"><i></i>Водянка</button></div><div class="row"><button class="btn sm" id="ptadd">Добавить точку</button><button class="btn sm" id="ptdel">Убрать</button></div></div><div class="sl" id="minbox"></div><label id="idlebox"><input type="checkbox" id="idle"><span>Тише без нагрузки<small>Всё остыло (видеокарта до 40°, процессор до 48°): передние 20%, задний 40%, водянка 30%</small></span></label><p id="aiohint" style="color:var(--soft)">Идёт по температуре процессора. Помпа и вентиляторы радиатора крутятся вместе.</p></section>
<section class="panel" id="manual"><h2>Обороты вручную</h2><div id="mans"></div></section>
<section class="panel" id="bios"><h2>Управляет BIOS</h2><p>Панель только показывает обороты. Чтобы управлять отсюда, включи «Авто» или «Ручной».</p></section>
</div><section class="third card"><h2>Профили</h2><div class="profs" id="profs"></div>
<div class="row saves"><button class="btn go grow" id="save">Сохранить</button><button class="btn grow" id="saveas">Сохранить как новый</button></div></section></main></div>
<dialog id="dlg"><form method="dialog"><h2></h2><label class="f">Имя<input name="name" maxlength="24" required autocomplete="off"></label><label class="f">Подпись<input name="note" maxlength="48" autocomplete="off" placeholder="Например: на ночь, окно открыто"></label><p class="err" role="alert"></p><div class="row"><button class="btn go grow" value="ok">Сохранить</button><button class="btn" type="button" id="cancel">Отмена</button><button class="btn" type="button" id="del">Удалить</button></div></form></dialog>
<div id="toast" role="status" hidden></div>
<script>
'use strict';
const $=q=>document.querySelector(q),esc=s=>String(s).replace(/[&<>"']/g,c=>'&#'+c.charCodeAt(0)+';'),n=(v,u='')=>v==null?'?':v+u;
const POS={top:['75.5%','6.5%'],mid:['75.5%','30.5%'],low:['75.5%','54.5%'],rear:['6%','18%']};
let ask=null,S=null,sel='low',cv='gpu',pi=-1,busy=0,drag=false,timer=0,pend={},dlgId=null,toastT=0;
const pt=(r,a)=>{a*=Math.PI/180;return(50+r*Math.cos(a)).toFixed(1)+' '+(50+r*Math.sin(a)).toFixed(1)};
let BL='';for(let i=0;i<7;i++){const a=i*360/7;BL+=`M${pt(20,a)}Q${pt(32,a+4)} ${pt(42,a+32)}A42 42 0 0 1 ${pt(42,a+62)}Q${pt(32,a+40)} ${pt(20,a+34)}Z`}
function toast(t){const e=$('#toast');e.textContent=t;e.hidden=false;clearTimeout(toastT);toastT=setTimeout(()=>e.hidden=true,4000)}
async function api(path,body){
  const r=await fetch(path,body?{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(body)}:{});
  const d=await r.json().catch(()=>({}));
  if(r.status===401){$('#app').hidden=true;$('#login').hidden=false;throw Error('')}
  if(!r.ok)throw Error(d.error||'Риг ответил ошибкой');return d}
async function act(path,body,ok){busy++;try{S=await api(path,body);if(ok)toast(ok);return true}catch(e){if(e.message)toast(e.message==='Failed to fetch'?'Риг не отвечает':e.message);return false}finally{busy--;if(S&&!drag)draw()}}
function live(p){for(const k in p)S.live[k]=typeof p[k]==='object'&&!Array.isArray(p[k])?{...S.live[k],...p[k]}:p[k];
  for(const k in p)pend[k]=S.live[k];clearTimeout(timer);timer=setTimeout(flush,250)}
function flush(){clearTimeout(timer);const p=pend;pend={};timer=0;if(Object.keys(p).length)return act('/api/live',p)}
async function poll(){if(!busy&&!drag&&!timer){try{const d=await api('/api/state');if(!busy&&!drag&&!timer){S=d;$('#login').hidden=true;$('#app').hidden=false;draw()}}catch(e){if(e.message&&S){$('#note').hidden=false;$('#note').textContent='Нет связи с ригом, показаны последние данные'}}}setTimeout(poll,2000)}
function init(){
  for(const id in POS){const b=document.createElement('button');b.className='fan '+id;b.dataset.f=id;b.style.left=POS[id][0];b.style.top=POS[id][1];
    b.innerHTML=`<svg viewBox="0 0 100 100" aria-hidden="true"><rect class="fr" x="2" y="2" width="96" height="96" rx="15"/><circle class="rim" cx="50" cy="50" r="45"/><path class="bl" d="${BL}"/><circle cx="50" cy="50" r="22" fill="#101A23"/><text class="num" x="50" y="55" text-anchor="middle" font-size="13.5"></text></svg><span class="tag"></span>`;
    b.onclick=()=>{sel=id;if(cv==='wat'){cv='gpu';pi=-1}draw()};$('#case').append(b)}
  $('#rad').innerHTML=[212,276,340].map(x=>`<circle cx="${x}" cy="74" r="29" fill="#1E2E3C" stroke="#5FD6B0" stroke-width="2"/><g transform="translate(${x-30} 44) scale(.6)"><g class="rb"><circle cx="50" cy="50" r="43" fill="none"/><path d="${BL}"/></g></g><circle cx="${x}" cy="74" r="9" fill="#101A23"/>`).join('');
  const w=document.createElement('button');w.className='aio';w.dataset.f='aio';w.innerHTML='<b></b><span></span>';w.onclick=()=>{sel='aio';cv='wat';pi=-1;draw()};$('#case').append(w);
  const u=$('.fan.low').cloneNode(true);u.className='fan pump';u.dataset.f='aio';u.style.left=u.style.top='';const t=u.querySelector('text');t.id='cpu';t.setAttribute('y',59);t.insertAdjacentHTML('beforebegin','<text x="50" y="43" text-anchor="middle" font-size="8" fill="#B9C8D6">CPU</text>');u.onclick=w.onclick;$('#case').append(u)
  $('#modes').onclick=e=>{const m=e.target.dataset.m;if(m){live({mode:m});flush();draw()}};
  $('#tabs').onclick=e=>{const b=e.target.closest('[data-c]');if(b){cv=b.dataset.c;pi=-1;if(cv==='wat')sel='aio';else if(sel==='aio')sel='low';draw()}};
  $('#save').onclick=async()=>{await flush();act('/api/save',{},'Сохранено')};
  $('#saveas').onclick=()=>dialog(null);$('#cancel').onclick=()=>$('#dlg').close();
  $('#spin').onclick=()=>act('/api/spin',{id:sel});
  $('#del').onclick=async()=>{const b=$('#del');if(!b.dataset.sure){b.dataset.sure=1;b.textContent='Точно удалить?';return}if(await act('/api/delete',{id:dlgId},'Профиль удалён'))$('#dlg').close()};
  $('#dlg form').onsubmit=async e=>{e.preventDefault();const f=e.target,b={name:f.name.value,note:f.note.value};await flush();try{S=await api(dlgId?'/api/edit':'/api/new',dlgId?{...b,id:dlgId}:b);$('#dlg').close();toast('Сохранено');draw()}catch(x){f.querySelector('.err').textContent=x.message}};
  $('#login form').onsubmit=async e=>{e.preventDefault();const f=e.target,er=f.querySelector('.err');er.textContent='';try{await api('/api/login',{password:f.password.value});f.reset();S=await api('/api/state');$('#login').hidden=true;$('#app').hidden=false;draw()}catch(x){er.textContent=x.message||'Браузер не сохранил вход, проверь cookie'}};
  $('#ptadd').onclick=()=>{const c=S.live[cv].map(p=>[...p]);let g=0;for(let i=1;i<c.length-1;i++)if(c[i+1][0]-c[i][0]>c[g+1][0]-c[g][0])g=i;if(c[g+1][0]-c[g][0]<2)return;c.splice(g+1,0,[Math.round((c[g][0]+c[g+1][0])/2),Math.round((c[g][1]+c[g+1][1])/2)]);pi=g+1;live({[cv]:c});draw()};
  $('#ptdel').onclick=()=>{const c=S.live[cv].map(p=>[...p]);c.splice(pi,1);pi=-1;live({[cv]:c});draw()};
  sliders();curveEvents();poll()}
function dialog(p){dlgId=p?p.id:null;const f=$('#dlg form');f.reset();f.querySelector('h2').textContent=p?'Имя и подпись':'Новый профиль';f.querySelector('.err').textContent='';if(p){f.name.value=p.name;f.note.value=p.note}
  const d=$('#del');d.hidden=!p;delete d.dataset.sure;d.textContent='Удалить';$('#dlg').showModal()}
function range(id,name,lo=20){return `<div class="sl" data-s="${id}"><label for="r-${id}"><span>${name} <small></small></span><span class="v"></span></label><input type="range" id="r-${id}" min="${lo}" max="100"></div>`}
function sliders(){
  $('#mans').innerHTML=range('all','Все корпусные')+range('top','Верхний')+range('mid','Средний')+range('low','Нижний')+range('rear','Задний',76)+range('aio','Водянка и помпа',30);
  $('#mans').oninput=e=>{const id=e.target.id.slice(2),v=+e.target.value;live({man:id==='all'?{top:v,mid:v,low:v,rear:Math.max(76,v)}:{[id]:v}});if(id!=='all')sel=id;draw()};
  $('#minbox').innerHTML='<label for="r-min"><span></span><b></b></label><input type="range" id="r-min" min="20" max="100">';
  $('#idle').onchange=e=>live({idle:e.target.checked});
  $('#r-min').oninput=e=>{live({min:{[sel]:+e.target.value}});draw()}}
const heat=(t,g,d)=>t==null?'#fff':t>=g?'#FF6B57':t>=g-d?'#FFE600':'#7CCBFA';
let VH=196;const X=t=>36+(t-30)*314/65,Y=p=>VH-40-p*(VH-56)/100;
function curveEvents(){const c=$('#curve');
  const at=e=>{const r=c.getBoundingClientRect(),k=360/r.width;return[30+((e.clientX-r.left)*k-36)*65/314,(VH-40-(e.clientY-r.top)*k)*100/(VH-56)]};
  const move=(i,t,p)=>{const a=S.live[cv].map(q=>[...q]);t=Math.round(t);p=Math.round(p);
    a[i]=[Math.min(i<a.length-1?a[i+1][0]-1:95,Math.max(i?a[i-1][0]+1:30,t)),Math.min(i<a.length-1?a[i+1][1]:100,Math.max(i?a[i-1][1]:cv==='wat'?30:20,p))];live({[cv]:a});draw()};
  c.onpointerdown=e=>{const g=e.target.closest('[data-i]');if(!g)return;pi=+g.dataset.i;drag=true;c.setPointerCapture(e.pointerId);draw()};
  c.onpointermove=e=>{if(drag)move(pi,...at(e))};c.onpointerup=c.onpointercancel=()=>{if(drag){drag=false;flush()}};
  c.onkeydown=e=>{const g=e.target.closest('[data-i]'),d={ArrowLeft:[-1,0],ArrowRight:[1,0],ArrowUp:[0,1],ArrowDown:[0,-1]}[e.key];if(!g||!d)return;e.preventDefault();pi=+g.dataset.i;const q=S.live[cv][pi];move(pi,q[0]+d[0],q[1]+d[1]);c.querySelector(`[data-i="${pi}"]`).focus()}}
function drawCurve(){
  const cw=$('#cwrap');if(cw.clientWidth){VH=Math.round(Math.max(150,360*cw.clientHeight/cw.clientWidth));$('#curve').setAttribute('viewBox',`0 0 360 ${VH}`)}
  const C={gpu:'#FF9F5A',cpu:'#58B7F0',wat:'#5FD6B0'},line=k=>{const a=S.live[k];return`M36 ${Y(a[0][1])}`+a.map(p=>`L${X(p[0])} ${Y(p[1])}`).join('')+`H350`},o={gpu:'cpu',cpu:'gpu'}[cv];
  let h=`<path d="M36 ${Y(100)}H350M36 ${Y(50)}H350M36 ${Y(0)}H350" stroke="#3B4F63"/><g font-size="13" fill="#B9C8D6"><g text-anchor="end"><text x="30" y="${Y(100)+5}">100</text><text x="30" y="${Y(50)+5}">50</text><text x="30" y="${Y(0)+4}">0</text></g><g text-anchor="middle">`+[30,50,70,90].map(t=>`<text x="${X(t)}" y="${VH-16}">${t}°</text>`).join('')+'</g></g>';
  if(o)h+=`<path d="${line(o)}" fill="none" stroke="${C[o]}" stroke-width="2.5" stroke-opacity=".6"/>`;h+=`<path d="${line(cv)}" fill="none" stroke="${C[cv]}" stroke-width="4" stroke-linejoin="round"/>`;
  const t=S[cv==='wat'?'cpu':cv];if(t!=null){const a=S.live[cv];let p=a[a.length-1][1];if(t<=a[0][0])p=a[0][1];else for(let i=1;i<a.length;i++)if(t<=a[i][0]){p=a[i-1][1]+(a[i][1]-a[i-1][1])*(t-a[i-1][0])/(a[i][0]-a[i-1][0]);break}
    const x=X(Math.min(95,Math.max(30,t)));h+=`<path d="M${x} ${Y(0)}V${Y(p)}" stroke="#fff" stroke-width="1.5"/><circle cx="${x}" cy="${Y(p)}" r="5" fill="#fff"/>`}
  S.live[cv].forEach((p,i)=>{h+=`<g class="pt" data-i="${i}" tabindex="0" role="button" aria-label="Точка ${p[0]}°, ${p[1]}%"><circle cx="${X(p[0])}" cy="${Y(p[1])}" r="18" fill="transparent"/><circle cx="${X(p[0])}" cy="${Y(p[1])}" r="8" fill="${C[cv]}" stroke="${i===pi?'#fff':'#213040'}" stroke-width="3"/></g>`});
  if(pi>=0&&S.live[cv][pi]){const p=S.live[cv][pi],r=X(p[0])>270;h+=`<text x="${X(p[0])+(r?-14:14)}" y="${Y(p[1])+(p[1]>85?24:-12)}" text-anchor="${r?'end':'start'}" font-size="14" font-weight="600" fill="#fff" pointer-events="none">${p[0]}°, ${p[1]}%</text>`}
  $('#curve').innerHTML=h}
let tst=null;
function tick(){const f=S&&S.fans.find(f=>f.test!=null),b=$('#testbar'),w=f&&f.id==='aio';
  if(f){const end=Date.now()+f.test*1000;if(!tst||tst.id!==f.id||Math.abs(tst.end-end)>1500)tst={id:f.id,name:f.name,end,min:null};if(tst.end-Date.now()<12500&&f.rpm!=null)tst.min=tst.min==null?f.rpm:Math.min(tst.min,f.rpm)}
  else if(tst){const t=tst;tst=null;t.done=1;b.textContent=t.id==='aio'?'ВОДЯНКА: проверка закончена':`${t.name.toUpperCase()}: было ${n(t.min)} об/мин, снова крутится`;b.hidden=false;setTimeout(()=>{if(!tst)b.hidden=true},8000);return}
  if(tst){const s=Math.max(0,Math.ceil((tst.end-Date.now())/1000));b.hidden=false;b.textContent=(tst.id==='aio'?'ВОДЯНКА на 100% на 15 секунд. ':`Остановлен ${tst.name.toUpperCase()} на 15 секунд. `)+`Осталось ${s}`}}
setInterval(()=>{if(tst)tick()},500);
function draw(){
  if(sel==='aio'&&cv!=='wat'){cv='wat';pi=-1}else if(sel!=='aio'&&cv==='wat'){cv='gpu';pi=-1}
  const l=S.live,m=l.mode;$('#host').textContent=S.host;document.title=`${n(S.gpu,'°')} ${S.host}`;
  document.querySelectorAll('#modes button').forEach(b=>b.setAttribute('aria-pressed',b.dataset.m===m));
  const stuck=S.fans.filter(f=>f.stuck).map(f=>f.name.toLowerCase());
  const t=S.lost?'Температура не читается, вентиляторами управляет BIOS':S.hot?(m==='bios'?'Перегрев. Управляет BIOS':'Перегрев: всё включено на 100%, пока не остынет'):stuck.length?'Не крутится: '+stuck.join(', ')+'. Проверь разъём':'';
  $('#note').hidden=!t;$('#note').textContent=t;
  $('#cpu').textContent=n(S.cpu,'°');$('#gpu').textContent=n(S.gpu,'°');$('#gname').textContent=S.gpu_name;
  $('#gbar').setAttribute('fill',heat(S.gpu,S.guard.gpu,13));$('#gpu').style.fill=heat(S.gpu,S.guard.gpu,13);$('#cpu').style.fill=heat(S.cpu,S.guard.cpu,15);
  for(const f of S.fans){if(f.id==='aio'){const w=$('.aio'),d=f.rpm?Math.min(6,2400/f.rpm).toFixed(1)+'s':'0s';w.setAttribute('aria-pressed',sel==='aio');w.classList.toggle('stuck',f.stuck);w.querySelector('b').innerHTML='<i>Водянка </i>'+n(f.pct,'%');w.setAttribute('aria-label','Водянка, '+n(f.pct,'%'));w.querySelector('span').innerHTML='<em>Водянка, </em>'+n(f.rpm)+'<i> об/мин</i>';const u=$('.pump');u.setAttribute('aria-pressed',sel==='aio');u.classList.toggle('stuck',f.stuck);u.classList.toggle('hot',S.cpu>=S.guard.cpu);u.setAttribute('aria-label','Помпа, процессор '+n(S.cpu,'°'));u.title='CPU_FAN';u.querySelector('.tag').textContent='Помпа, '+n(f.pct,'%');document.querySelectorAll('.rb,.pump .bl').forEach(e=>{if(e.style.animationDuration!==d)e.style.animationDuration=d});continue}
    const b=$(`[data-f=${f.id}]`),d=f.rpm?Math.min(6,2400/f.rpm).toFixed(1)+'s':'0s',bl=b.querySelector('.bl');b.setAttribute('aria-pressed',f.id===sel);b.classList.toggle('stuck',f.stuck);
    b.querySelector('text').textContent=n(f.pct,'%');b.querySelector('.tag').textContent=`${f.name}, ${n(f.rpm)}`;b.setAttribute('aria-label',`${f.name} вентилятор, ${n(f.pct)} процентов`);b.title=f.hdr;if(bl.style.animationDuration!==d)bl.style.animationDuration=d}
  $('#auto').hidden=m!=='auto';$('#manual').hidden=m!=='manual';$('#bios').hidden=m!=='bios';
  const cur=S.fans.find(f=>f.id===sel);
  $('#why b').textContent=`${sel==='aio'?'Водянка и помпа':cur.name}: ${n(cur.pct,'%')}`;$('#why span').textContent=cur.why;
  if(m==='auto'){$('#idle').checked=S.idle;drawCurve();document.querySelectorAll('#tabs button').forEach(b=>b.setAttribute('aria-pressed',b.dataset.c===cv));$('#ptadd').disabled=l[cv].length>5;$('#ptdel').disabled=pi<0||l[cv].length<3;
    const w=sel==='aio';$('#aiohint').hidden=!w;{$('#minbox span').textContent=(w?'Водянка и помпа':cur.name)+': под нагрузкой не ниже';$('#minbox b').textContent=l.min[sel]+'%';$('#r-min').min=sel==='rear'?76:w?30:20;$('#r-min').value=l.min[sel]}}
  if(m==='manual'){const v=l.man,all=Math.round((v.top+v.mid+v.low+v.rear)/4);document.querySelectorAll('#mans .sl').forEach(e=>{const id=e.dataset.s,x=id==='all'?all:v[id],i=e.querySelector('input');e.classList.toggle('on',id===sel);e.querySelector('.v').textContent=x+'%';e.querySelector('small').textContent=id==='all'?'':`в BIOS ${S.bios[id]}%`;if(document.activeElement!==i||+i.value!==x)i.value=x})}
  $('#spin').textContent=(cur.test!=null?'Идёт проверка: ':sel==='aio'?'Проверить: ':'Остановить: ')+cur.name.toLowerCase();$('#spin').disabled=S.fans.some(f=>f.test!=null);tick();
  const key=JSON.stringify([S.profiles,S.active,S.dirty,m==='bios',ask]);if($('#profs').dataset.k!==key){$('#profs').dataset.k=key;
    $('#profs').innerHTML=S.profiles.map(p=>{const on=p.id===S.active&&m!=='bios';return`<div class="prof${on?' on':''}"><button data-p="${esc(p.id)}" aria-pressed="${on}"><b>${esc(p.name)}</b><span>${esc(on&&S.dirty?'Изменён, не сохранён':p.note)}</span></button>${p.id==='bios'?'':`<button class="pen" data-e="${esc(p.id)}" aria-label="Изменить имя и подпись: ${esc(p.name)}"><svg viewBox="0 0 18 18" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linejoin="round"><path d="M3 15l.8-3.6L12.2 3l2.8 2.8-8.4 8.4z"/></svg></button><button class="pen bin" data-x="${esc(p.id)}" aria-label="Удалить профиль: ${esc(p.name)}"><svg viewBox="0 0 18 18" fill="none" stroke="currentColor" stroke-width="1.7" stroke-linecap="round" stroke-linejoin="round"><path d="M3 5h12M7 5V3h4v2M4.5 5l.8 10h7.4l.8-10M7.5 8v4.5M10.5 8v4.5"/></svg></button>`}${ask===p.id?`<div class="sure" role="alertdialog" aria-label="Удалить профиль ${esc(p.name)}?"><b>Удалить «${esc(p.name)}»?</b><div><button class="yes" data-y="${esc(p.id)}">Удалить</button><button data-n>Отмена</button></div></div>`:''}</div>`}).join('')}
  $('#save').disabled=m==='bios'||S.active==='bios'||!S.dirty||!S.profiles.some(p=>p.id===S.active);$('#saveas').disabled=m==='bios'}
$('#profs').onclick=async e=>{const b=e.target.closest('button');if(!b)return;if(b.dataset.x){ask=b.dataset.x;draw();$('.sure [data-n]').focus();return}if('n' in b.dataset){ask=null;draw();return}if(b.dataset.y){const id=b.dataset.y;ask=null;act('/api/delete',{id},'Профиль удалён');return}if(b.dataset.e)return dialog(S.profiles.find(p=>p.id===b.dataset.e));clearTimeout(timer);timer=0;pend={};pi=-1;act('/api/apply',{id:b.dataset.p})};
init();addEventListener('resize',()=>{if(S&&!drag)draw()});
</script></body></html>
'''


if __name__ == '__main__':
    main()
