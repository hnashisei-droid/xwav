# -*- coding: utf-8 -*-
"""全電磁波可変分割を指定Hz刻みで仮想待機登録するWindows/Tkinterアプリ。
注意: 実際の電磁波発生・受信は行いません。テスト音のみPCのスピーカーから出力します。
数千兆件の周波数を展開せず、区間と間隔だけを保存します。
"""
import json
import sys
import re
from decimal import Decimal, InvalidOperation
import os
import winsound
import wave
import math
import struct
import tempfile
try:
    import sounddevice as sd
    import numpy as np
except ImportError:
    sd = None
    np = None
from html import escape
import tkinter as tk
from tkinter import ttk, messagebox
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DATA = ROOT / 'xwav_binary_entries'
STORE = DATA / 'em_all_3hz_waiting.json'  # 元アプリのデータは変更しない
DEFAULT_STEP = 3
DEFAULT_MULTIPLIER = "NESTDEPTH[1000000](10{1000000}10)"  # 初回起動時から短い新表記
PRECISION = 10000  # 周波数・位相・方向とも最大小数第10000位まで（指数表記推奨）
SCALE = 10**PRECISION  # 固定小数点整数で正確に管理
# 10000桁の整数を文字列化する場合のPython 3.11+の安全上限を解除。
# 入力文字数と指数は下記パーサで厳しく制限する。
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)
PAGE_SIZE = 150
MAX_SYMBOLIC_EXPONENT_DIGITS = 100  # protect UI from unbounded input
def symbolic_tiny_step(raw):
    value = str(raw).strip().replace('＾', '^').replace(' ', '')
    value = value.replace(r'\(', '(').replace(r'\)', ')')
    if value.startswith('10^-(') and value.endswith(')') and valid_operand(value[5:-1], MAX_BIT_INDEX_CHARS):
        return value
    match = re.fullmatch(r'10\^-(\d{1,100})', value)
    if match and int(match.group(1)) > PRECISION:
        return '10^-' + str(int(match.group(1)))
    return None

# 方位角0〜359°、仰角-89〜89°、上下の極は方位角に依存しないため各1件
ANGLE_SCALE = SCALE  # 位相・方向も小数第10000位まで

def parse_fixed(raw, scale=SCALE, max_whole_digits=100):
    """10^-N または通常小数を、展開文字列を作らず固定小数点整数へ変換。"""
    raw = str(raw).strip().replace(',', '').replace('，', '').replace('＾', '^').replace(' ', '')
    if len(raw) > PRECISION + max_whole_digits + 5:
        raise ValueError('入力が長すぎます。10^-10000 のような指数表記を使用してください。')
    match = re.fullmatch(r'10\^-(\d{1,5})', raw)
    if match:
        exponent = int(match.group(1))
        if not 1 <= exponent <= PRECISION:
            raise ValueError(f'指数は1〜{PRECISION}で指定してください。')
        return 10 ** (PRECISION - exponent)
    match = re.fullmatch(r'(\d{1,' + str(max_whole_digits) + r'})(?:\.(\d{1,' + str(PRECISION) + r'}))?', raw)
    if not match:
        raise ValueError(f'通常小数または10^-N（N=1〜{PRECISION}）で入力してください。')
    whole, fractional = match.groups()
    return int(whole) * scale + (int(fractional.ljust(PRECISION, '0')) if fractional else 0)


def compact_fixed(ticks, scale=SCALE):
    """巨大な小数を画面に展開せず、可能なら指数表記で返す。"""
    if ticks == 0:
        return '0'
    sign = '-' if ticks < 0 else ''
    magnitude = abs(ticks)
    if magnitude < scale:
        # 10^-N を文字列変換なしで判定する（固定小数点整数の10進末尾ゼロ）。
        digits = str(magnitude)
        if digits[0] == '1' and digits[1:].strip('0') == '':
            return sign + '10^-' + str(PRECISION - len(digits) + 1)
        if PRECISION > 100 and len(digits) < PRECISION - 100:
            # 長いゼロ列は表示せず、正確な値は内部の整数で保持。
            return sign + digits[:12] + '…×10^-' + str(PRECISION)
    whole, frac = divmod(magnitude, scale)
    if frac == 0:
        return sign + str(whole)
    fractional = str(frac).zfill(PRECISION).rstrip('0')
    if len(fractional) > 120:
        return sign + str(whole) + '.' + fractional[:25] + '…（小数' + str(len(fractional)) + '桁）'
    return sign + str(whole) + '.' + fractional


def storage_fixed(ticks, scale=SCALE):
    """保存には正確な値を用いる。10^-N の場合は短い指数表記。"""
    if ticks == 0:
        return '0'
    if ticks > 0 and ticks < scale:
        digits = str(ticks)
        if digits[0] == '1' and digits[1:].strip('0') == '':
            return '10^-' + str(PRECISION - len(digits) + 1)
    whole, frac = divmod(ticks, scale)
    if not frac:
        return str(whole)
    return str(whole) + '.' + str(frac).zfill(PRECISION).rstrip('0')

def validate_angle_step(raw):
    ticks = parse_fixed(raw, ANGLE_SCALE, 3)
    if not 1 <= ticks <= 360 * ANGLE_SCALE:
        raise ValueError(f'位相刻みは10^-{PRECISION}°〜360°にしてください。')
    return ticks


def format_angle(ticks):
    return compact_fixed(ticks, ANGLE_SCALE)

def angle_counts(step):
    phase_count = (360 * ANGLE_SCALE + step - 1) // step
    az_count = phase_count
    # 極は各1件。内部仰角は -90° + step, ... , 90°未満
    interior = (180 * ANGLE_SCALE - 1) // step
    direction_count = az_count * interior + 2
    return phase_count, az_count, interior, direction_count


# 境界は概算。区間は [start, end) として重複を避ける。
BANDS = [
    ('静的電磁場','静的 0Hz',0,1),
    ('超低周波変動','0Hz超〜3Hz未満',0,3),
    ('電波','ELF',3,30),('電波','SLF',30,300),('電波','ULF',300,3_000),
    ('電波','VLF',3_000,30_000),('電波','LF',30_000,300_000),
    ('電波','MF',300_000,3_000_000),('電波','HF',3_000_000,30_000_000),
    ('電波','VHF',30_000_000,300_000_000),('電波','UHF',300_000_000,3_000_000_000),
    ('電波','SHF',3_000_000_000,30_000_000_000),('電波','EHF',30_000_000_000,300_000_000_000),
    ('赤外線','遠赤外線 FIR',300_000_000_000,20_000_000_000_000),
    ('赤外線','中赤外線 MIR',20_000_000_000_000,100_000_000_000_000),
    ('赤外線','近赤外線 NIR',100_000_000_000_000,400_000_000_000_000),
    ('可視光','赤色',400_000_000_000_000,480_000_000_000_000),
    ('可視光','橙色',480_000_000_000_000,510_000_000_000_000),
    ('可視光','黄色',510_000_000_000_000,530_000_000_000_000),
    ('可視光','緑色',530_000_000_000_000,610_000_000_000_000),
    ('可視光','青色',610_000_000_000_000,670_000_000_000_000),
    ('可視光','藍色',670_000_000_000_000,700_000_000_000_000),
    ('可視光','紫色',700_000_000_000_000,750_000_000_000_000),
    ('紫外線','UVA',750_000_000_000_000,952_000_000_000_000),
    ('紫外線','UVB',952_000_000_000_000,1_070_000_000_000_000),
    ('紫外線','UVC',1_070_000_000_000_000,3_000_000_000_000_000),
    ('紫外線','EUV',3_000_000_000_000_000,30_000_000_000_000_000),
    ('X線','軟X線',30_000_000_000_000_000,3_000_000_000_000_000_000),
    ('X線','硬X線',3_000_000_000_000_000_000,30_000_000_000_000_000_000),
    ('ガンマ線','γ線',30_000_000_000_000_000_000,300_000_000_000_000_000_000),
    ('ガンマ線','超高周波γ線 3×10^20〜10^30Hz',300_000_000_000_000_000_000,10**30),
    ('ガンマ線','超高周波γ線 10^30〜10^100Hz',10**30,10**100),
    ('ガンマ線','超高周波γ線 10^100〜10^1000Hz',10**100,10**1000),
    ('ガンマ線','超高周波γ線 10^1000Hz以上（上限なし）',10**1000,None),
]
# Individually configurable subdivisions.
ORIGINAL_BANDS = BANDS
BANDS = []
BAND_PARENT = {}
from fractions import Fraction
from decimal import Decimal, localcontext

# Application-specific logarithmic parent bands, not physical EM categories.
GAMMA_OLD = '超高周波γ線 3×10^20〜10^30Hz'
GAMMA_NAMES = []
GAMMA_INDEX = {}

SOUND_BANDS = [
    ('音波','音波：超低周波音（20Hz未満）',1,20),
    ('音波','音波：可聴音（20Hz〜20kHz）',20,20001),
    ('音波','音波：超音波（20kHz超・上限なし）',20001,None),
]
ORIGINAL_BANDS.extend(SOUND_BANDS)
# Symbolic registration domains, not physical frequency limits.
ORIGINAL_BANDS.extend([("力学波","力学波：弾性波",1,None),("力学波","力学波：地震波",1,None),("力学波","力学波：水面波",1,None),("力学波","力学波：内部波",1,None),("力学波","力学波：衝撃波",1,None),("重力波","重力波：時空の変動",1,None),("物質波","物質波：電子波",1,None),("物質波","物質波：中性子波",1,None),("物質波","物質波：原子波",1,None),("プラズマ波","プラズマ波：電子波",1,None),("プラズマ波","プラズマ波：イオン波",1,None),("スピン波","スピン波：磁性体",1,None),("熱波","熱波：温度変動",1,None),("反応・興奮波","反応・興奮波：化学波",1,None),("反応・興奮波","反応・興奮波：神経興奮波",1,None)])
BASE_PARENTS = list(ORIGINAL_BANDS)
PARENT_SPLITS = {}
ANCESTORS = {}
def rebuild_parents():
    ANCESTORS.clear()
    def expand(b, chain=()):
        group,name,lo,hi=b
        n=PARENT_SPLITS.get(name,1)
        if n==1:
            ANCESTORS[name]=chain
            return [b]
        with localcontext() as ctx:
            ctx.prec=80
            l,h=Decimal(lo).ln(),Decimal(hi).ln()
            edges=[lo]+[int((l+(h-l)*i/n).exp().to_integral_value()) for i in range(1,n)]+[hi]
        return [row for i in range(n) for row in expand((group,f'{name} / {i+1:03d}of{n}',edges[i],edges[i+1]),((name,i,n),)+chain)]
    ORIGINAL_BANDS[:]=[row for b in BASE_PARENTS for row in expand(b)]

def build_bands(parts):
    rows, parents = [], {}
    for group, name, lo, hi in ORIGINAL_BANDS:
        n = 1 if name == '静的 0Hz' else max(1, min(10000, int(parts.get(name, 13))))
        if name == '静的 0Hz':
            edges = [lo, hi]
        elif hi is None:
            edges = [lo]
            factor = 10**500
            for i in range(1,n): edges.append(edges[-1]*factor)
            edges.append(None)
        elif lo == 0:
            edges = [Fraction(3*i,n) for i in range(n+1)]
        else:
            with localcontext() as ctx:
                ctx.prec = 80
                l, h = Decimal(lo).ln(), Decimal(hi).ln()
                edges = [lo] + [Fraction((l+(h-l)*i/n).exp()) for i in range(1,n)] + [hi]
        for i,(a,b) in enumerate(zip(edges,edges[1:])):
            label = name if n == 1 else f'{name} [{i+1}/{n}]'
            rows.append((group,label,a,b)); parents[label] = name
    BANDS[:] = rows
    BAND_PARENT.clear(); BAND_PARENT.update(parents)

build_bands({})

def matching_label(label, old_labels):
    m = re.search(r' \[(\d+)/(\d+)\]$', label)
    parent = label[:m.start()] if m else label
    if parent in old_labels: return parent
    if label in old_labels: return label
    pos = Fraction(2*int(m[1])-1,2*int(m[2])) if m else Fraction(1,2)
    for old in old_labels:
        q = re.fullmatch(re.escape(parent)+r' \[(\d+)/(\d+)\]',old)
        if q and Fraction(int(q[1])-1,int(q[2])) <= pos < Fraction(int(q[1]),int(q[2])): return old
    return None

def remap_labels(old_labels):
    sizes = {}
    for old in old_labels:
        m = re.search(r' \[(\d+)/(\d+)\]$', old)
        if m: sizes.setdefault(old[:m.start()], set()).add(int(m[2]))
    def match(label):
        m = re.search(r' \[(\d+)/(\d+)\]$', label)
        parent = label[:m.start()] if m else label
        if parent in old_labels: return parent
        num, den = (2*int(m[1])-1,2*int(m[2])) if m else (1,2)
        an,ad=num,den
        for ancestor,i,count in ANCESTORS.get(parent,()):
            an,ad=i*ad+an,count*ad
            if ancestor in old_labels: return ancestor
            for n in sizes.get(ancestor,()):
                candidate=f'{ancestor} [{an*n//ad+1}/{n}]'
                if candidate in old_labels: return candidate
        if parent in GAMMA_INDEX:
            if GAMMA_OLD in old_labels: return GAMMA_OLD
            for n in sizes.get(GAMMA_OLD, ()):
                candidate = f'{GAMMA_OLD} [{(GAMMA_INDEX[parent]*den+num)*n//(100*den)+1}/{n}]'
                if candidate in old_labels: return candidate
        for n in sizes.get(parent, ()):
            candidate = f'{parent} [{num*n//den+1}/{n}]'
            if candidate in old_labels: return candidate
        return None
    return match

def band_ticks(v):
    return int(v*SCALE)

def band_text(v):
    return compact_fixed(band_ticks(v)) if isinstance(v, Fraction) else str(v)

VISIBLE_COLORS = {'赤色':'#ffe0e0', '橙色':'#ffecd6', '黄色':'#fff8c9', '緑色':'#e0f5df', '青色':'#deebff', '藍色':'#e7e2fa', '紫色':'#f0e0fa'}
GROUPS = ['静的電磁場','超低周波変動','電波','赤外線','可視光','紫外線','X線','ガンマ線','音波']
# ガンマ線に既知の厳密な周波数上限はありません。最後の帯域は上限なしの記号管理です。


def compact_number(value, precision=5):
    """Exact integer is untouched; shorten only its on-screen representation."""
    digits = str(value).replace(',', '')
    if not digits.isdigit() or len(digits) <= 15:
        return f'{int(digits):,}' if digits.isdigit() else str(value)
    exponent = len(digits) - 1
    lead = digits[0] + ('.' + digits[1:precision].rstrip('0') if digits[1:precision].rstrip('0') else '')
    return f'{lead}×10^{exponent} ({len(digits)}桁)'


def split_arrow_expression(value):
    """Split an outer 10{arrow-count}right-operand, allowing nested braces."""
    if not value.startswith('10{'):
        return None
    depth = 1
    for pos in range(3, len(value)):
        ch = value[pos]
        if ch == '{':
            depth += 1
        elif ch == '}':
            depth -= 1
            if depth == 0:
                return value[3:pos], value[pos + 1:]
            if depth < 0:
                return None
    return None


def split_nest_expression(value):
    """Split NEST[count](seed), supporting nested NEST in either operand."""
    if not value.startswith('NEST['):
        return None
    depth = 1
    end = None
    for pos in range(5, len(value)):
        ch = value[pos]
        if ch == '[':
            depth += 1
        elif ch == ']':
            depth -= 1
            if depth == 0:
                end = pos
                break
    if end is None or not value.startswith('(', end + 1):
        return None
    # The outer seed must occupy the entire trailing parenthesized expression.
    paren_depth = 0
    for pos in range(end + 1, len(value)):
        ch = value[pos]
        if ch == '(':
            paren_depth += 1
        elif ch == ')':
            paren_depth -= 1
            if paren_depth == 0 and pos != len(value) - 1:
                return None
            if paren_depth < 0:
                return None
    if paren_depth != 0 or not value.endswith(')'):
        return None
    count = value[5:end]
    seed = value[end + 2:-1]
    return (count, seed) if count and seed else None


MAX_MULTIPLIER_CHARS = 10000
MAX_BIT_INDEX_CHARS = 1000000  # bit指数専用。その他の巨大数設定は従来どおり
# HYPERDEPTH は独自の記号構文です。数値への展開・大小比較は行いません。
# HYPERDEPTH[count](seed): SUPERDEPTH を count 回反復適用するという形式的な定義。
# count 自体も記号式で保持し、実際の反復は実行しません。


def valid_operand(value, max_chars=MAX_MULTIPLIER_CHARS):
    """Validate symbolic positive integer syntax without evaluating any number.

    DEPTH[count](seed) is a symbolic iteration descriptor, not evaluated.
    NESTDEPTH[count](seed) means a symbolic nested construction; the
    shorthand NESTDEPTH(count) uses the fixed seed 10{1000000}10.
    Validation is iterative and bounded by input length.
    """
    value = str(value).strip().replace(' ', '').replace('＾', '^')
    if not value or len(value) > max_chars:
        return False
    stack = [value]
    visits = 0
    while stack:
        visits += 1
        if visits > max_chars * 2:
            return False
        part = stack.pop()
        if not part:
            return False
        if re.fullmatch(r'[1-9][0-9]*', part):
            continue
        if re.fullmatch(r'10\^{2,}[1-9][0-9]*', part):
            continue
        if part.startswith(('NESTDEPTH[', 'SUPERDEPTH[', 'HYPERDEPTH[', 'ULTRADEPTH[', 'DEPTH[', 'DEPTHREPEAT[')):
            # Explicit seed syntax: NESTDEPTH[count](seed)
            prefix_len = len(part.split('[', 1)[0]) + 1
            depth = 1
            closing = -1
            for pos in range(prefix_len, len(part)):
                if part[pos] == '[': depth += 1
                elif part[pos] == ']':
                    depth -= 1
                    if depth == 0:
                        closing = pos
                        break
            if closing < 0 or part[closing+1:closing+2] != '(' or not part.endswith(')'):
                return False
            count, seed = part[prefix_len:closing], part[closing+2:-1]
            if not count or not seed:
                return False
            m = re.fullmatch(r"(.+)×\((10\{.+\}10)\)", count) if part.startswith("DEPTHREPEAT[") else None
            stack.extend((m.group(1), m.group(2), seed) if m else (count, seed))
            continue
        if part.startswith(('NESTDEPTH(', 'SUPERDEPTH(', 'HYPERDEPTH(', 'ULTRADEPTH(', 'DEPTH(')) and part.endswith(')'):
            # Short form with a fixed symbolic seed; never expand it.
            stack.append(part[part.index('(')+1:-1])
            continue
        if any(part.startswith(prefix) and re.fullmatch(r'[1-9][0-9]*', part[len(prefix):]) for prefix in ('NESTDEPTH', 'SUPERDEPTH', 'HYPERDEPTH', 'ULTRADEPTH', 'DEPTH')):
            continue
        nest = split_nest_expression(part)
        if nest:
            stack.extend(nest)
            continue
        pair = split_arrow_expression(part)
        if pair is not None:
            if not all(pair):
                return False
            stack.extend(pair)
            continue
        if re.fullmatch(r'[1-9][0-9]*\*10\^[1-9][0-9]*', part):
            continue
        if part.startswith(('POW10[', 'POWSTACK[')) and part.endswith(')'):
            m = split_pow10(part) if part.startswith("POW10[") else split_powstack(part)
            if not m: return False
            stack.extend(m)
            continue
        if part.startswith(('ADD[', 'MUL[', 'SUB[', 'POW[')) and part.endswith(']'):
            inner = part[4:-1]
            depth = 0
            split = None
            for i, ch in enumerate(inner):
                if ch in '([{': depth += 1
                elif ch in ')]}': depth -= 1
                elif ch == ';' and depth == 0:
                    split = i
                    break
            if split is None or not re.fullmatch(r'[1-9][0-9]*', inner[split+1:]):
                return False
            stack.append(inner[:split])
            continue
        if part.startswith('10^(') and part.endswith(')'):
            stack.append(part[4:-1])
            continue
        if part.startswith('10^') and re.fullmatch(r'[1-9][0-9]*', part[3:]):
            continue
        return False
    return True


def validate_registration_multiplier(raw):
    """Keep huge multipliers symbolic; never expand powers into integers."""
    value = str(raw).strip().replace(',', '').replace(' ', '').replace('＾', '^')
    if len(value) > MAX_MULTIPLIER_CHARS or not valid_operand(value):
        raise ValueError('正の整数、10^N、10^^6、10{100}10、NESTDEPTH1000、NESTDEPTH(10{100}10)、NESTDEPTH[1000](10{100}10)（最大1万文字）。')
    return value


def compress_integer(value):
    if re.fullmatch(r'[1-9][0-9]*', value):
        head = value.rstrip('0')
        zeros = len(value)-len(head)
        if zeros >= 3:
            return ('' if head == '1' else head+'*') + '10^'+str(zeros)
    return value


def compress_bit_expression(value):
    # Compress only integer coefficients, never alter the seed or other operands.
    return re.sub(r'DEPTHREPEAT\[([1-9][0-9]*)×\(10\{1000000\}10\)\]',
                  lambda m: 'DEPTHREPEAT['+compress_integer(m[1])+'×(10{1000000}10)]', value)


def compact_depthrepeat(raw, increment=0):
    base = raw.strip().replace(r'\(', '(').replace(r'\)', ')')
    if base.startswith('-'):
        return '-' + compact_depthrepeat(base[1:], increment)
    level = increment
    prefix = re.compile(r'DEPTHREPEAT\[(?:([1-9][0-9]*)×\(10\{1000000\}10\)|10\{1000000\}10)\]\(')
    while True:
        m = prefix.match(base)
        if not m or not base.endswith(')'):
            break
        level += int(m.group(1) or '1')
        base = base[m.end():-1]
    if not valid_operand(base, MAX_BIT_INDEX_CHARS):
        raise ValueError('巨大化の基準値が無効です')
    return compress_bit_expression(f'DEPTHREPEAT[{level}×(10{{1000000}}10)]({base})' if level else base)


def split_pow10(value):
    if not value.startswith('POW10['): return None
    depth = 1
    for i in range(6, len(value)):
        if value[i] == '[': depth += 1
        elif value[i] == ']': depth -= 1
        if depth == 0:
            if value[i+1:i+2] == '(' and value.endswith(')'):
                return value[6:i], value[i+2:-1]
            return None
    return None


def split_powstack(value):
    if not value.startswith('POWSTACK['): return None
    return split_pow10('POW10[' + value[9:])


def compact_powstack(value):
    # F(x)=POW10[x](10); POWSTACK[n](x)=F iterated n times.
    pattern = re.compile(r'(?:POW10\[){2,}')
    offset = 0
    while True:
        m = pattern.search(value, offset)
        if not m: break
        n = len(m[0]) // 6
        depth = 0
        end = m.end()
        while end < len(value):
            c = value[end]
            if c == '[': depth += 1
            elif c == ']':
                if depth == 0: break
                depth -= 1
            end += 1
        suffix = '](10)' * n
        if value.startswith(suffix, end):
            value = value[:m.start()] + f'POWSTACK[{n}]({value[m.end():end]})' + value[end+len(suffix):]
            offset = m.start()
        else:
            offset = m.start()+6
    return value


def grow_bit_index_digit(raw, mode='digit'):
    value = validate_bit_index(raw)
    if value.startswith('-'):
        return validate_bit_index('-' + grow_bit_index_digit(value[1:], mode))
    m = None
    if value.startswith('DEPTHREPEAT['):
        depth = 1
        for i in range(len('DEPTHREPEAT['), len(value)):
            if value[i] == '[': depth += 1
            elif value[i] == ']': depth -= 1
            if depth == 0:
                m = (value[len('DEPTHREPEAT['):i], value[i+2:-1])
                break
    coefficient, seed = m if m else (value, None)
    factor = ''
    if '×(' in coefficient:
        coefficient, tail = coefficient.rsplit('×(', 1)
        factor = '×(' + tail
    if mode in ('heightpower', 'heightburst'):
        if not valid_operand(coefficient, MAX_BIT_INDEX_CHARS):
            raise ValueError('超巨大化には正の整数のbit指数が必要です')
        # Apply F(x)=POW10[x](10) 10**10 times per click, symbolically.
        step = 10**10
        def next_stack(expr):
            sm = split_powstack(expr)
            if sm:
                height, base = sm
                if height.isdecimal() and len(height) < 1000:
                    height = str(int(height) + step)
                else:
                    height = f'ADD[{height};{step}]'
                return f'POWSTACK[{height}]({base})'
            pm = split_pow10(expr)
            if pm and pm[1] == '10':
                return next_stack(f'POWSTACK[1]({pm[0]})')
            return f'POWSTACK[{step}]({expr})'
        pm = split_pow10(coefficient)
        if pm:
            coefficient = next_stack(coefficient) if pm[1] == '10' else f'POW10[{next_stack(pm[0])}]({pm[1]})'
        elif split_powstack(coefficient):
            coefficient = next_stack(coefficient)
        else:
            coefficient = next_stack(f'POWSTACK[1]({coefficient})')
    elif mode in ('exppower', 'digit'):
        coefficient = pow10_repeat(coefficient, 10**10)
    elif mode == 'powburst':
        coefficient = pow10_repeat(coefficient, 10**100)
    else:
        raise ValueError('未対応の操作')
    return validate_bit_index(f'DEPTHREPEAT[{coefficient}{factor}]({seed})' if m else coefficient)


def auto_stack_digit(raw):
    value = validate_bit_index(raw)
    m = re.search(r'POWSTACK\[', value)
    if not m: raise ValueError('POWSTACKがありません')
    start=m.end(); depth=1
    for end in range(start,len(value)):
        if value[end]=='[': depth+=1
        elif value[end]==']': depth-=1
        if depth==0: break
    h=value[start:end]
    if h.isdecimal(): new=compress_integer(h+'0')
    else:
        match=re.fullmatch(r'(?:(\d+)\*)?10\^(\d+)',h)
        if match: new=(match[1]+'*' if match[1] else '')+'10^'+str(int(match[2])+1)
        else:
            match=re.fullmatch(r'MUL\[(.+);(\d+)\]',h)
            new=f'MUL[{match[1]};{match[2]}0]' if match else f'MUL[{h};10]'
    return validate_bit_index(value[:start]+new+value[end:])


def grow_innermost_height(height, steps):
    # Increase the entire iteration count by a symbolic tower of height height.
    # No integer expansion, no ADD/MUL, and preserve the outer seed.
    return f'POW10[{height}](10)'


def pow10_repeat(seed, count):
    # Merge only small literal counts; symbolic counts remain exact nested POW10.
    m = split_pow10(seed)
    if m and m[0].isdecimal() and len(m[0]) <= 1000 and str(count).isdecimal():
        return f'POW10[{int(m[0])+int(count)}]({m[1]})'
    return f'POW10[{count}]({seed})'


def growth_count_times_ten(raw):
    count = str(raw).strip().replace(',', '').replace('，', '')
    if not re.fullmatch(r'[1-9][0-9]*', count):
        raise ValueError('回数×10は正の整数で入力してください。')
    if len(count) >= MAX_MULTIPLIER_CHARS:
        raise ValueError('巨大化回数の文字数上限です。')
    return count + '0'


def grow_symbolic_setting(raw, tiny=False):
    raw = raw.strip().replace(r'\(', '(').replace(r'\)', ')')
    if tiny:
        if raw.startswith('10^-(') and raw.endswith(')'):
            seed = raw[5:-1]
        elif re.fullmatch(r'10^-[1-9][0-9]*', raw.replace('^','',1)):
            seed = raw[4:]
        elif re.fullmatch(r'10\^-[1-9][0-9]*', raw):
            seed = raw[4:]
        else:
            d = Decimal(raw)
            if not d.is_finite() or d <= 0: raise ValueError('正の刻みを指定してください')
            seed = str(max(1, -d.adjusted()+1))
    else:
        seed = raw
    result = compact_depthrepeat(seed, 1)
    return '10^-(' + result + ')' if tiny else result


def validate_harmonic_step(raw):
    """Validate a positive fractional order increment without expanding it."""
    value = str(raw).strip().replace(' ', '').replace('＾', '^').replace(',', '')
    if not value or len(value) > 1000000:
        raise ValueError('次数刻みは1～100万文字で指定してください。')
    symbolic = symbolic_tiny_step(value)
    if symbolic:
        return symbolic
    # Arbitrarily tiny powers are retained symbolically, even beyond precision.
    m = re.fullmatch(r'10\^-([1-9][0-9]{0,999999})', value)
    if m:
        return '10^-' + m.group(1)
    if re.fullmatch(r'(?:[0-9]+(?:\.[0-9]+)?|\.[0-9]+)', value):
        if not any(c in '123456789' for c in value):
            raise ValueError('次数刻みは0より大きくしてください。')
        return value
    # Keep support for the existing symbolic huge positive steps.
    return validate_registration_multiplier(value)


def multiplier_display(value):
    return operand_hint(value)


def multiplied_total_display(total, multiplier):
    """Avoid computing astronomically large numbers; retain exact symbolic factor."""
    if multiplier.isascii() and multiplier.isdecimal() and len(multiplier) <= 1000:
        return compact_number(total * int(multiplier))
    return f'{compact_number(total)} × ({multiplier_display(multiplier)})'


def operand_hint(value):
    if value.startswith(('NEST[', 'NESTDEPTH', 'SUPERDEPTH', 'HYPERDEPTH', 'ULTRADEPTH', 'DEPTH', 'DEPTHREPEAT')):
        return value if len(value) <= 65 else value[:45] + '…' + value[-12:]
    if value.startswith('10^'):
        return value if len(value) < 65 else value[:45] + '…' + value[-12:]
    return compact_number(value)


def compact_amplitude(value):
    parsed = parse_arrow_amplitude(value)
    if parsed:
        return '10{' + operand_hint(parsed[0]) + '}' + operand_hint(parsed[1])
    return value if len(value) <= 65 else value[:30] + '…' + value[-18:] + f' ({len(value)}文字)'


def parse_arrow_amplitude(raw):
    """Parse arrow notation with arbitrarily nested symbolic operands."""
    raw = raw.strip().replace(' ', '').replace('＾', '^')
    pair = split_arrow_expression(raw)
    if pair is not None and all(valid_operand(x) for x in pair):
        return pair
    m = re.fullmatch(r'10(\^{2,})([1-9][0-9]*)', raw)
    if m:
        return str(len(m.group(1))), m.group(2)
    return None


def validate_amplitude(raw):
    """Store symbolic operands verbatim, never evaluate enormous powers."""
    raw = raw.strip().replace(' ', '').replace('×', '*').replace('＾', '^')
    if not raw or len(raw) > 1000000:
        raise ValueError('倍率は1〜1,000,000文字で指定してください。')
    if raw.startswith('NEST[') and valid_operand(raw):
        return raw
    parsed = parse_arrow_amplitude(raw)
    if parsed:
        return f'10{{{parsed[0]}}}{parsed[1]}'
    m = re.fullmatch(r'10\^([+-]?[0-9]+)', raw)
    if m:
        return '10^' + m.group(1).lstrip('+')
    m = re.fullmatch(r'([+]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+))(?:[eE]([+-]?[0-9]+))?', raw)
    if not m:
        raise ValueError('例：10{10^100}10^1000、NEST[1000000](10{100}10)')
    mantissa, exponent = m.groups()
    return mantissa.lstrip('+') + (('e' + exponent) if exponent is not None else '')


def format_hz(ticks):
    if ticks.bit_length()>12000:
        exponent=round((ticks.bit_length()-1)*0.3010299956639812)-100
        return f'約10^{exponent}（桁概算）'
    rendered = compact_fixed(ticks)
    return rendered if '10^-' in rendered or '…' in rendered else (f'{int(rendered):,}' if rendered.lstrip('-').isdigit() else rendered)

def first_multiple(v, step):
    # v と step はいずれも10^-100 Hz単位の整数
    return ((v + step - 1) // step) * step

def band_first(b, step):
    if b[1] == '静的 0Hz':
        return 0
    minimum = 1 if b[2] == 0 else band_ticks(b[2])
    return first_multiple(minimum, step)

def band_count(b, step):
    if b[3] is None:
        return 0  # 上限なしの帯域は有限件数に換算できない
    if b[1] == '静的 0Hz':
        return 1
    first = band_first(b, step)
    last_exclusive = band_ticks(b[3])
    return max(0, (last_exclusive - 1 - first) // step + 1)

def validate_step(raw):
    ticks = parse_fixed(raw)
    if ticks < 1:
        raise ValueError(f'刻み間隔は10^-{PRECISION}Hz以上にしてください。')
    return ticks

def load_state():
    try:
        with STORE.open('r', encoding='utf-8') as f:
            state = json.load(f)
        if state.get('version') == 1:
            return state
    except (OSError, ValueError, TypeError):
        pass
    # 旧15帯域版の設定を読み込み、新規保存先へ移行（旧ファイルは残す）
    legacy = DATA / 'em_uv_3hz_waiting.json'
    try:
        old = json.loads(legacy.read_text(encoding='utf-8'))
        if isinstance(old, dict) and old.get('version') == 1:
            return old
    except (OSError, ValueError, TypeError):
        pass
    return {'version': 1, 'active': [], 'band_signs': {}}

def save_state(state):
    DATA.mkdir(parents=True, exist_ok=True)
    tmp = STORE.with_suffix('.tmp')
    with tmp.open('w', encoding='utf-8') as f:
        json.dump(state, f, ensure_ascii=False, indent=2)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, STORE)


def virtual_strength_expression(amplitude, count, coherence, resonance, power):
    """Symbolic model only; never evaluate gigantic values."""
    return f"(({amplitude})×({count})×({coherence})×({resonance}))^({power})"


def strength_preview(expression, limit=105):
    return expression if len(expression) <= limit else expression[:limit] + "…（全式はコピー可能）"


def make_safe_test_tone(sample_rate=48000, frequency=100, peak=0.12, gain_db=0.0):
    """Generate 16-bit PCM at a selectable peak up to full scale.

    Only integer-cycle 1-second tones are accepted to avoid loop discontinuity.
    The huge virtual amplitude never enters this signal path.
    """
    if not isinstance(sample_rate, int) or sample_rate <= 0:
        raise ValueError('Invalid sample rate')
    if not isinstance(frequency, int) or not (0 < frequency < sample_rate // 2):
        raise ValueError('Invalid frequency')
    if not math.isfinite(peak) or not (0 < peak <= 1.0):
        raise ValueError('出力ピークは0より大きく100%以下で指定してください')
    pcm = bytearray(sample_rate * 2)
    max_sample = 0
    for i in range(sample_rate):
        value = round(32767 * max(-1.0, min(1.0, peak * 10 ** (gain_db / 20.0) * math.sin(2 * math.pi * frequency * i / sample_rate))))
        max_sample = max(max_sample, abs(value))
        struct.pack_into('<h', pcm, i * 2, value)
    assert max_sample <= round(32767 * min(1.0, peak * 10 ** (gain_db / 20.0))) + 1
    assert max_sample <= 32767
    return pcm


# DEPTHREPEAT[n](x) and DEPTH[n](x) use the formal iteration F(x)=10{x}10. Legacy seeds are preserved symbolically.
# The count and initial value are symbolic; no expansion or physical gain.
def simplify_bit_arithmetic(value):
    pattern = re.compile(r'(ADD|MUL)\[([1-9][0-9]*);([1-9][0-9]*)\]')
    chain = re.compile(r'(ADD|MUL)\[\1\[([^;\[\]]+);([1-9][0-9]*)\];([1-9][0-9]*)\]')
    # Limit concrete arithmetic to small coefficients; never expand powers.
    def fold(m):
        op, a, b = m.groups()
        if max(len(a), len(b)) > 1000: return m[0]
        return str(int(a)+int(b) if op == 'ADD' else int(a)*int(b))
    def merge(m):
        op, base, a, b = m.groups()
        if max(len(a), len(b)) > 1000: return m[0]
        n = int(a)+int(b) if op == 'ADD' else int(a)*int(b)
        return f'{op}[{base};{n}]'
    while True:
        new = chain.sub(merge, pattern.sub(fold, value))
        if new == value: return value
        value = new


def validate_bit_index(raw):
    """bit指数を記号のまま検証・保存する。PCM振幅への変換はしない。"""
    value = str(raw).strip().replace(' ', '').replace('＾', '^').replace(r'\(', '(').replace(r'\)', ')')
    value = value.replace('−', '-').replace('－', '-')
    if value.startswith('-'):
        if len(value) > MAX_BIT_INDEX_CHARS or value[1:].startswith('-'):
            raise ValueError('bit指数の符号または文字数が無効です')
        magnitude = validate_bit_index(value[1:])
        return '0' if re.fullmatch(r'0(?:\.0+)?', magnitude) else '-' + magnitude
    value = simplify_bit_arithmetic(compress_bit_expression(value))
    # Collapse consecutive nested powers without evaluating them.
    pattern = re.compile(r'(?:10\^\(){2,}')
    while True:
        match = pattern.search(value)
        if not match: break
        n = len(match[0]) // 4
        start = match.end(); depth = 0; end = start
        while end < len(value):
            ch = value[end]
            if ch == '(': depth += 1
            elif ch == ')':
                if depth == 0: break
                depth -= 1
            end += 1
        if value[end:end+n] != ')' * n: break
        value = value[:match.start()] + pow10_repeat(value[start:end], n) + value[end+n:]
    value = compact_powstack(simplify_bit_arithmetic(value))
    if not value or len(value) > MAX_BIT_INDEX_CHARS:
        raise ValueError('bit指数は1〜1000000文字で入力してください。')
    if re.fullmatch(r'(?:0|[1-9][0-9]*)(?:\.[0-9]{1,100})?', value):
        return value
    if valid_operand(value, MAX_BIT_INDEX_CHARS):
        return value
    raise ValueError('例: DEPTHREPEAT[10{1000000}10](1000000000000)、DEPTH[1000000000000](10{1000000}10)')


def bit_index_gain_db(expression):
    """実験用の明示的な対応: bit指数1=0dB、1増加ごとに約+6.02dB。

    巨大な記号値は展開せず、音声ゲインへの換算を行わない。
    """
    expression = validate_bit_index(expression)
    if not re.fullmatch(r'-?(?:0|[1-9][0-9]*)(?:\.[0-9]{1,100})?', expression):
        return None
    if len(expression) > 1000:
        return -math.inf if expression.startswith('-') else math.inf
    value = Decimal(expression)
    try:
        return float(value - 1) * 20.0 * math.log10(2.0)
    except (OverflowError, ValueError):
        return -math.inf if value < 0 else math.inf


DB_UNIT_POWERS = {'なし': 0, '万': 4, '億': 8, '兆': 12, '京': 16, '垓': 20, '秭': 24, '穣': 28, '溝': 32, '澗': 36, '正': 40, '載': 44, '極': 48, '恒河沙': 52, '阿僧祇': 56, '那由他': 60, '不可思議': 64, '無量大数': 68, '10^100': 100, '10^1000': 1000, '10^10000': 10000, '10^1000000': 1000000}


def parse_db_unit_power(raw):
    """Return decimal exponent when small; huge symbolic exponents as +infinity.

    This is for representing requested dB values, not producing extra sound pressure.
    """
    value = str(raw).strip().replace(' ', '').replace('＾', '^')
    if value in DB_UNIT_POWERS:
        return DB_UNIT_POWERS[value]
    match = re.fullmatch(r'10\^([0-9]{1,10000})', value)
    if match:
        digits = match.group(1).lstrip('0') or '0'
        return int(digits) if len(digits) <= 6 else math.inf
    # Symbolic exponent: 10^(10^N), 10^^N, 10{N}10, NESTDEPTH[N](seed)
    if value.startswith('10^(') and value.endswith(')') and valid_operand(value[4:-1]):
        return math.inf
    if valid_operand(value) and not value.isdecimal():
        return math.inf
    raise ValueError('dB単位は万〜無量大数、10^N、10^(10^N)、10^^Nなどで指定してください')

# 仮想待機用の波形プリセット名。実音声生成ではなく、波形タイプを記号保存する。
WAVEFORM_NAMES = (
    '正弦波',
    '矩形波',
    '三角波',
    'のこぎり波',
    '逆のこぎり波',
    'パルス波',
    '半波整流波',
    '全波整流波',
    '台形波',
    '階段波',
    '指数波',
    'チャープ波',
    '任意波形（高調波合成）',
    '余弦波',
    '直流波',
    'バイポーラパルス波',
    '単極パルス波',
    '非対称三角波',
    '非対称台形波',
    'サイン二乗波',
    'サイン三乗波',
    '絶対値正弦波',
    'クリップ正弦波',
    '折り返し波',
    'ガウスパルス列',
    'ローレンツパルス列',
    '三角パルス列',
    'PWM波',
    '階段正弦波',
    '周波数交互切替波',
    '正弦波・高調波次数 第2',
    '正弦波・高調波次数 第3',
    '正弦波・高調波次数 第4',
    '正弦波・高調波次数 第5',
    '正弦波・高調波次数 第6',
    '正弦波・高調波次数 第7',
    '正弦波・高調波次数 第8',
    '正弦波・高調波次数 第9',
    '正弦波・高調波次数 第10',
    '正弦波・高調波次数 第12',
    '正弦波・高調波次数 第16',
    '正弦波・高調波次数 第24',
    '正弦波・高調波次数 第32',
    '正弦波・高調波次数 第64',
    '正弦波・高調波次数 第128',
    '正弦波・高調波次数 第256',
    '正弦波・高調波次数 第512',
    '正弦波・高調波次数 第1024',
    '正弦波・高調波次数 第2048',
    '正弦波・高調波次数 第4096',
    'パルス波・デューティ比 1%',
    'パルス波・デューティ比 2%',
    'パルス波・デューティ比 3%',
    'パルス波・デューティ比 4%',
    'パルス波・デューティ比 5%',
    'パルス波・デューティ比 10%',
    'パルス波・デューティ比 12.5%',
    'パルス波・デューティ比 15%',
    'パルス波・デューティ比 20%',
    'パルス波・デューティ比 25%',
    'パルス波・デューティ比 30%',
    'パルス波・デューティ比 35%',
    'パルス波・デューティ比 40%',
    'パルス波・デューティ比 45%',
    'パルス波・デューティ比 55%',
    'パルス波・デューティ比 60%',
    'パルス波・デューティ比 65%',
    'パルス波・デューティ比 70%',
    'パルス波・デューティ比 75%',
    'パルス波・デューティ比 80%',
    'パルス波・デューティ比 85%',
    'パルス波・デューティ比 90%',
    'パルス波・デューティ比 95%',
    'パルス波・デューティ比 99%',
    '三角波・非対称率 5%',
    '三角波・非対称率 10%',
    '三角波・非対称率 15%',
    '三角波・非対称率 20%',
    '三角波・非対称率 25%',
    '三角波・非対称率 30%',
    '三角波・非対称率 35%',
    '三角波・非対称率 40%',
    '三角波・非対称率 45%',
    '三角波・非対称率 55%',
    '三角波・非対称率 60%',
    '三角波・非対称率 65%',
    '三角波・非対称率 70%',
    '三角波・非対称率 75%',
    '三角波・非対称率 80%',
    '三角波・非対称率 85%',
    '三角波・非対称率 90%',
    '三角波・非対称率 95%',
    '台形波・平坦部比率 5%',
    '台形波・平坦部比率 10%',
    '台形波・平坦部比率 15%',
    '台形波・平坦部比率 20%',
    '台形波・平坦部比率 25%',
    '台形波・平坦部比率 30%',
    '台形波・平坦部比率 35%',
    '台形波・平坦部比率 40%',
    '台形波・平坦部比率 45%',
    '台形波・平坦部比率 50%',
    '台形波・平坦部比率 55%',
    '台形波・平坦部比率 60%',
    '台形波・平坦部比率 65%',
    '台形波・平坦部比率 70%',
    '台形波・平坦部比率 75%',
    '台形波・平坦部比率 80%',
    '台形波・平坦部比率 85%',
    '台形波・平坦部比率 90%',
    '台形波・平坦部比率 95%',
    '正弦波・べき乗 4乗',
    '正弦波・べき乗 5乗',
    '正弦波・べき乗 6乗',
    '正弦波・べき乗 7乗',
    '正弦波・べき乗 8乗',
    '正弦波・べき乗 9乗',
    '正弦波・べき乗 10乗',
    '正弦波・べき乗 11乗',
    '正弦波・べき乗 12乗',
    '正弦波・べき乗 13乗',
    '正弦波・べき乗 14乗',
    '正弦波・べき乗 15乗',
    '正弦波・べき乗 16乗',
    '正弦波・べき乗 17乗',
    '正弦波・べき乗 18乗',
    '正弦波・べき乗 19乗',
    '正弦波・べき乗 20乗',
    '正弦波・べき乗 21乗',
    '正弦波・べき乗 22乗',
    '正弦波・べき乗 23乗',
    '正弦波・クリップ閾値 5%',
    '正弦波・クリップ閾値 10%',
    '正弦波・クリップ閾値 15%',
    '正弦波・クリップ閾値 20%',
    '正弦波・クリップ閾値 25%',
    '正弦波・クリップ閾値 30%',
    '正弦波・クリップ閾値 35%',
    '正弦波・クリップ閾値 40%',
    '正弦波・クリップ閾値 45%',
    '正弦波・クリップ閾値 50%',
    '正弦波・クリップ閾値 55%',
    '正弦波・クリップ閾値 60%',
    '正弦波・クリップ閾値 65%',
    '正弦波・クリップ閾値 70%',
    '正弦波・クリップ閾値 75%',
    '正弦波・クリップ閾値 80%',
    '正弦波・クリップ閾値 85%',
    '正弦波・クリップ閾値 90%',
    '正弦波・クリップ閾値 95%',
    'ガウスパルス・幅 1%',
    'ガウスパルス・幅 2%',
    'ガウスパルス・幅 3%',
    'ガウスパルス・幅 4%',
    'ガウスパルス・幅 5%',
    'ガウスパルス・幅 7%',
    'ガウスパルス・幅 10%',
    'ガウスパルス・幅 12%',
    'ガウスパルス・幅 15%',
    'ガウスパルス・幅 20%',
    'ガウスパルス・幅 25%',
    'ガウスパルス・幅 30%',
    'ガウスパルス・幅 35%',
    'ガウスパルス・幅 40%',
    'ガウスパルス・幅 45%',
    'ガウスパルス・幅 50%',
    '階段波・段数 2段',
    '階段波・段数 3段',
    '階段波・段数 4段',
    '階段波・段数 5段',
    '階段波・段数 6段',
    '階段波・段数 7段',
    '階段波・段数 8段',
    '階段波・段数 9段',
    '階段波・段数 10段',
    '階段波・段数 12段',
    '階段波・段数 16段',
    '階段波・段数 24段',
    '階段波・段数 32段',
    '階段波・段数 64段',
    '階段波・段数 128段',
    '階段波・段数 256段',
    '周波数変調・変調指数 0.1',
    '周波数変調・変調指数 0.25',
    '周波数変調・変調指数 0.5',
    '周波数変調・変調指数 0.75',
    '周波数変調・変調指数 1',
    '周波数変調・変調指数 1.5',
    '周波数変調・変調指数 2',
    '周波数変調・変調指数 3',
    '周波数変調・変調指数 4',
    '周波数変調・変調指数 5',
    '周波数変調・変調指数 8',
    '周波数変調・変調指数 10',
    '周波数変調・変調指数 16',
    '周波数変調・変調指数 32',
    '周波数変調・変調指数 64',
    '周波数変調・変調指数 128',
    '振幅変調・変調度 5%',
    '振幅変調・変調度 10%',
)
WAVEFORM_NAMES += (
    'パルス波・デューティ比 0.1%',
    'パルス波・デューティ比 0.2%',
    'パルス波・デューティ比 0.3%',
    'パルス波・デューティ比 0.4%',
    'パルス波・デューティ比 0.5%',
    'パルス波・デューティ比 0.6%',
    'パルス波・デューティ比 0.7%',
    'パルス波・デューティ比 0.8%',
    'パルス波・デューティ比 0.9%',
    'パルス波・デューティ比 1.0%',
    'パルス波・デューティ比 1.1%',
    'パルス波・デューティ比 1.2%',
    'パルス波・デューティ比 1.3%',
    'パルス波・デューティ比 1.4%',
    'パルス波・デューティ比 1.5%',
    'パルス波・デューティ比 1.6%',
    'パルス波・デューティ比 1.7%',
    'パルス波・デューティ比 1.8%',
    'パルス波・デューティ比 1.9%',
    'パルス波・デューティ比 2.0%',
    'パルス波・デューティ比 2.1%',
    'パルス波・デューティ比 2.2%',
    'パルス波・デューティ比 2.3%',
    'パルス波・デューティ比 2.4%',
    'パルス波・デューティ比 2.5%',
    'パルス波・デューティ比 2.6%',
    'パルス波・デューティ比 2.7%',
    'パルス波・デューティ比 2.8%',
    'パルス波・デューティ比 2.9%',
    'パルス波・デューティ比 3.0%',
    'パルス波・デューティ比 3.1%',
    'パルス波・デューティ比 3.2%',
    'パルス波・デューティ比 3.3%',
    'パルス波・デューティ比 3.4%',
    'パルス波・デューティ比 3.5%',
    'パルス波・デューティ比 3.6%',
    'パルス波・デューティ比 3.7%',
    'パルス波・デューティ比 3.8%',
    'パルス波・デューティ比 3.9%',
    'パルス波・デューティ比 4.0%',
    'パルス波・デューティ比 4.1%',
    'パルス波・デューティ比 4.2%',
    'パルス波・デューティ比 4.3%',
    'パルス波・デューティ比 4.4%',
    'パルス波・デューティ比 4.5%',
    'パルス波・デューティ比 4.6%',
    'パルス波・デューティ比 4.7%',
    'パルス波・デューティ比 4.8%',
    'パルス波・デューティ比 4.9%',
    'パルス波・デューティ比 5.0%',
    'パルス波・デューティ比 5.1%',
    'パルス波・デューティ比 5.2%',
    'パルス波・デューティ比 5.3%',
    'パルス波・デューティ比 5.4%',
    'パルス波・デューティ比 5.5%',
    'パルス波・デューティ比 5.6%',
    'パルス波・デューティ比 5.7%',
    'パルス波・デューティ比 5.8%',
    'パルス波・デューティ比 5.9%',
    'パルス波・デューティ比 6.0%',
    'パルス波・デューティ比 6.1%',
    'パルス波・デューティ比 6.2%',
    'パルス波・デューティ比 6.3%',
    'パルス波・デューティ比 6.4%',
    'パルス波・デューティ比 6.5%',
    'パルス波・デューティ比 6.6%',
    'パルス波・デューティ比 6.7%',
    'パルス波・デューティ比 6.8%',
    'パルス波・デューティ比 6.9%',
    'パルス波・デューティ比 7.0%',
    'パルス波・デューティ比 7.1%',
    'パルス波・デューティ比 7.2%',
    'パルス波・デューティ比 7.3%',
    'パルス波・デューティ比 7.4%',
    'パルス波・デューティ比 7.5%',
    'パルス波・デューティ比 7.6%',
    'パルス波・デューティ比 7.7%',
    'パルス波・デューティ比 7.8%',
    'パルス波・デューティ比 7.9%',
    'パルス波・デューティ比 8.0%',
    'パルス波・デューティ比 8.1%',
    'パルス波・デューティ比 8.2%',
    'パルス波・デューティ比 8.3%',
    'パルス波・デューティ比 8.4%',
    'パルス波・デューティ比 8.5%',
    'パルス波・デューティ比 8.6%',
    'パルス波・デューティ比 8.7%',
    'パルス波・デューティ比 8.8%',
    'パルス波・デューティ比 8.9%',
    'パルス波・デューティ比 9.0%',
    'パルス波・デューティ比 9.1%',
    'パルス波・デューティ比 9.2%',
    'パルス波・デューティ比 9.3%',
    'パルス波・デューティ比 9.4%',
    'パルス波・デューティ比 9.5%',
    'パルス波・デューティ比 9.6%',
    'パルス波・デューティ比 9.7%',
    'パルス波・デューティ比 9.8%',
    'パルス波・デューティ比 9.9%',
    'パルス波・デューティ比 10.0%',
    'パルス波・デューティ比 10.1%',
    'パルス波・デューティ比 10.2%',
    'パルス波・デューティ比 10.3%',
    'パルス波・デューティ比 10.4%',
    'パルス波・デューティ比 10.5%',
    'パルス波・デューティ比 10.6%',
    'パルス波・デューティ比 10.7%',
    'パルス波・デューティ比 10.8%',
    'パルス波・デューティ比 10.9%',
    'パルス波・デューティ比 11.0%',
    'パルス波・デューティ比 11.1%',
    'パルス波・デューティ比 11.2%',
    'パルス波・デューティ比 11.3%',
    'パルス波・デューティ比 11.4%',
    'パルス波・デューティ比 11.5%',
    'パルス波・デューティ比 11.6%',
    'パルス波・デューティ比 11.7%',
    'パルス波・デューティ比 11.8%',
    'パルス波・デューティ比 11.9%',
    'パルス波・デューティ比 12.0%',
    'パルス波・デューティ比 12.1%',
    'パルス波・デューティ比 12.2%',
    'パルス波・デューティ比 12.3%',
    'パルス波・デューティ比 12.4%',
    'パルス波・デューティ比 12.6%',
    'パルス波・デューティ比 12.7%',
    'パルス波・デューティ比 12.8%',
    'パルス波・デューティ比 12.9%',
    'パルス波・デューティ比 13.0%',
    'パルス波・デューティ比 13.1%',
    'パルス波・デューティ比 13.2%',
    'パルス波・デューティ比 13.3%',
    'パルス波・デューティ比 13.4%',
    'パルス波・デューティ比 13.5%',
    'パルス波・デューティ比 13.6%',
    'パルス波・デューティ比 13.7%',
    'パルス波・デューティ比 13.8%',
    'パルス波・デューティ比 13.9%',
    'パルス波・デューティ比 14.0%',
    'パルス波・デューティ比 14.1%',
    'パルス波・デューティ比 14.2%',
    'パルス波・デューティ比 14.3%',
    'パルス波・デューティ比 14.4%',
    'パルス波・デューティ比 14.5%',
    'パルス波・デューティ比 14.6%',
    'パルス波・デューティ比 14.7%',
    'パルス波・デューティ比 14.8%',
    'パルス波・デューティ比 14.9%',
    'パルス波・デューティ比 15.0%',
    'パルス波・デューティ比 15.1%',
    'パルス波・デューティ比 15.2%',
    'パルス波・デューティ比 15.3%',
    'パルス波・デューティ比 15.4%',
    'パルス波・デューティ比 15.5%',
    'パルス波・デューティ比 15.6%',
    'パルス波・デューティ比 15.7%',
    'パルス波・デューティ比 15.8%',
    'パルス波・デューティ比 15.9%',
    'パルス波・デューティ比 16.0%',
    'パルス波・デューティ比 16.1%',
    'パルス波・デューティ比 16.2%',
    'パルス波・デューティ比 16.3%',
    'パルス波・デューティ比 16.4%',
    'パルス波・デューティ比 16.5%',
    'パルス波・デューティ比 16.6%',
    'パルス波・デューティ比 16.7%',
    'パルス波・デューティ比 16.8%',
    'パルス波・デューティ比 16.9%',
    'パルス波・デューティ比 17.0%',
    'パルス波・デューティ比 17.1%',
    'パルス波・デューティ比 17.2%',
    'パルス波・デューティ比 17.3%',
    'パルス波・デューティ比 17.4%',
    'パルス波・デューティ比 17.5%',
    'パルス波・デューティ比 17.6%',
    'パルス波・デューティ比 17.7%',
    'パルス波・デューティ比 17.8%',
    'パルス波・デューティ比 17.9%',
    'パルス波・デューティ比 18.0%',
    'パルス波・デューティ比 18.1%',
    'パルス波・デューティ比 18.2%',
    'パルス波・デューティ比 18.3%',
    'パルス波・デューティ比 18.4%',
    'パルス波・デューティ比 18.5%',
    'パルス波・デューティ比 18.6%',
    'パルス波・デューティ比 18.7%',
    'パルス波・デューティ比 18.8%',
    'パルス波・デューティ比 18.9%',
    'パルス波・デューティ比 19.0%',
    'パルス波・デューティ比 19.1%',
    'パルス波・デューティ比 19.2%',
    'パルス波・デューティ比 19.3%',
    'パルス波・デューティ比 19.4%',
    'パルス波・デューティ比 19.5%',
    'パルス波・デューティ比 19.6%',
    'パルス波・デューティ比 19.7%',
    'パルス波・デューティ比 19.8%',
    'パルス波・デューティ比 19.9%',
    'パルス波・デューティ比 20.0%',
    'パルス波・デューティ比 20.1%',
    'パルス波・デューティ比 20.2%',
    'パルス波・デューティ比 20.3%',
    'パルス波・デューティ比 20.4%',
    'パルス波・デューティ比 20.5%',
    'パルス波・デューティ比 20.6%',
    'パルス波・デューティ比 20.7%',
    'パルス波・デューティ比 20.8%',
    'パルス波・デューティ比 20.9%',
    'パルス波・デューティ比 21.0%',
    'パルス波・デューティ比 21.1%',
    'パルス波・デューティ比 21.2%',
    'パルス波・デューティ比 21.3%',
    'パルス波・デューティ比 21.4%',
    'パルス波・デューティ比 21.5%',
    'パルス波・デューティ比 21.6%',
    'パルス波・デューティ比 21.7%',
    'パルス波・デューティ比 21.8%',
    'パルス波・デューティ比 21.9%',
    'パルス波・デューティ比 22.0%',
    'パルス波・デューティ比 22.1%',
    'パルス波・デューティ比 22.2%',
    'パルス波・デューティ比 22.3%',
    'パルス波・デューティ比 22.4%',
    'パルス波・デューティ比 22.5%',
    'パルス波・デューティ比 22.6%',
    'パルス波・デューティ比 22.7%',
    'パルス波・デューティ比 22.8%',
    'パルス波・デューティ比 22.9%',
    'パルス波・デューティ比 23.0%',
    'パルス波・デューティ比 23.1%',
    'パルス波・デューティ比 23.2%',
    'パルス波・デューティ比 23.3%',
    'パルス波・デューティ比 23.4%',
    'パルス波・デューティ比 23.5%',
    'パルス波・デューティ比 23.6%',
    'パルス波・デューティ比 23.7%',
    'パルス波・デューティ比 23.8%',
    'パルス波・デューティ比 23.9%',
    'パルス波・デューティ比 24.0%',
    'パルス波・デューティ比 24.1%',
    'パルス波・デューティ比 24.2%',
    'パルス波・デューティ比 24.3%',
    'パルス波・デューティ比 24.4%',
    'パルス波・デューティ比 24.5%',
    'パルス波・デューティ比 24.6%',
    'パルス波・デューティ比 24.7%',
    'パルス波・デューティ比 24.8%',
    'パルス波・デューティ比 24.9%',
    'パルス波・デューティ比 25.0%',
    'パルス波・デューティ比 25.1%',
    'パルス波・デューティ比 25.2%',
    'パルス波・デューティ比 25.3%',
    'パルス波・デューティ比 25.4%',
    'パルス波・デューティ比 25.5%',
    'パルス波・デューティ比 25.6%',
    'パルス波・デューティ比 25.7%',
    'パルス波・デューティ比 25.8%',
    'パルス波・デューティ比 25.9%',
    'パルス波・デューティ比 26.0%',
    'パルス波・デューティ比 26.1%',
    'パルス波・デューティ比 26.2%',
    'パルス波・デューティ比 26.3%',
    'パルス波・デューティ比 26.4%',
    'パルス波・デューティ比 26.5%',
    'パルス波・デューティ比 26.6%',
    'パルス波・デューティ比 26.7%',
    'パルス波・デューティ比 26.8%',
    'パルス波・デューティ比 26.9%',
    'パルス波・デューティ比 27.0%',
    'パルス波・デューティ比 27.1%',
    'パルス波・デューティ比 27.2%',
    'パルス波・デューティ比 27.3%',
    'パルス波・デューティ比 27.4%',
    'パルス波・デューティ比 27.5%',
    'パルス波・デューティ比 27.6%',
    'パルス波・デューティ比 27.7%',
    'パルス波・デューティ比 27.8%',
    'パルス波・デューティ比 27.9%',
    'パルス波・デューティ比 28.0%',
    'パルス波・デューティ比 28.1%',
    'パルス波・デューティ比 28.2%',
    'パルス波・デューティ比 28.3%',
    'パルス波・デューティ比 28.4%',
    'パルス波・デューティ比 28.5%',
    'パルス波・デューティ比 28.6%',
    'パルス波・デューティ比 28.7%',
    'パルス波・デューティ比 28.8%',
    'パルス波・デューティ比 28.9%',
    'パルス波・デューティ比 29.0%',
    'パルス波・デューティ比 29.1%',
    'パルス波・デューティ比 29.2%',
    'パルス波・デューティ比 29.3%',
    'パルス波・デューティ比 29.4%',
    'パルス波・デューティ比 29.5%',
    'パルス波・デューティ比 29.6%',
    'パルス波・デューティ比 29.7%',
    'パルス波・デューティ比 29.8%',
    'パルス波・デューティ比 29.9%',
    'パルス波・デューティ比 30.0%',
    'パルス波・デューティ比 30.1%',
    'パルス波・デューティ比 30.2%',
    'パルス波・デューティ比 30.3%',
    'パルス波・デューティ比 30.4%',
    'パルス波・デューティ比 30.5%',
    'パルス波・デューティ比 30.6%',
    'パルス波・デューティ比 30.7%',
    'パルス波・デューティ比 30.8%',
    'パルス波・デューティ比 30.9%',
    'パルス波・デューティ比 31.0%',
    'パルス波・デューティ比 31.1%',
    'パルス波・デューティ比 31.2%',
    'パルス波・デューティ比 31.3%',
    'パルス波・デューティ比 31.4%',
    'パルス波・デューティ比 31.5%',
    'パルス波・デューティ比 31.6%',
    'パルス波・デューティ比 31.7%',
    'パルス波・デューティ比 31.8%',
    'パルス波・デューティ比 31.9%',
    'パルス波・デューティ比 32.0%',
    'パルス波・デューティ比 32.1%',
    'パルス波・デューティ比 32.2%',
    'パルス波・デューティ比 32.3%',
    'パルス波・デューティ比 32.4%',
    'パルス波・デューティ比 32.5%',
    'パルス波・デューティ比 32.6%',
    'パルス波・デューティ比 32.7%',
    'パルス波・デューティ比 32.8%',
    'パルス波・デューティ比 32.9%',
    'パルス波・デューティ比 33.0%',
    'パルス波・デューティ比 33.1%',
    'パルス波・デューティ比 33.2%',
    'パルス波・デューティ比 33.3%',
    'パルス波・デューティ比 33.4%',
    'パルス波・デューティ比 33.5%',
    'パルス波・デューティ比 33.6%',
    'パルス波・デューティ比 33.7%',
    'パルス波・デューティ比 33.8%',
    'パルス波・デューティ比 33.9%',
    'パルス波・デューティ比 34.0%',
    'パルス波・デューティ比 34.1%',
    'パルス波・デューティ比 34.2%',
    'パルス波・デューティ比 34.3%',
    'パルス波・デューティ比 34.4%',
    'パルス波・デューティ比 34.5%',
    'パルス波・デューティ比 34.6%',
    'パルス波・デューティ比 34.7%',
    'パルス波・デューティ比 34.8%',
    'パルス波・デューティ比 34.9%',
    'パルス波・デューティ比 35.0%',
    'パルス波・デューティ比 35.1%',
    'パルス波・デューティ比 35.2%',
    'パルス波・デューティ比 35.3%',
    'パルス波・デューティ比 35.4%',
    'パルス波・デューティ比 35.5%',
    'パルス波・デューティ比 35.6%',
    'パルス波・デューティ比 35.7%',
    'パルス波・デューティ比 35.8%',
    'パルス波・デューティ比 35.9%',
    'パルス波・デューティ比 36.0%',
    'パルス波・デューティ比 36.1%',
    'パルス波・デューティ比 36.2%',
    'パルス波・デューティ比 36.3%',
    'パルス波・デューティ比 36.4%',
    'パルス波・デューティ比 36.5%',
    'パルス波・デューティ比 36.6%',
    'パルス波・デューティ比 36.7%',
    'パルス波・デューティ比 36.8%',
    'パルス波・デューティ比 36.9%',
    'パルス波・デューティ比 37.0%',
    'パルス波・デューティ比 37.1%',
    'パルス波・デューティ比 37.2%',
    'パルス波・デューティ比 37.3%',
    'パルス波・デューティ比 37.4%',
    'パルス波・デューティ比 37.5%',
    'パルス波・デューティ比 37.6%',
    'パルス波・デューティ比 37.7%',
    'パルス波・デューティ比 37.8%',
    'パルス波・デューティ比 37.9%',
    'パルス波・デューティ比 38.0%',
    'パルス波・デューティ比 38.1%',
    'パルス波・デューティ比 38.2%',
    'パルス波・デューティ比 38.3%',
    'パルス波・デューティ比 38.4%',
    'パルス波・デューティ比 38.5%',
    'パルス波・デューティ比 38.6%',
    'パルス波・デューティ比 38.7%',
    'パルス波・デューティ比 38.8%',
    'パルス波・デューティ比 38.9%',
    'パルス波・デューティ比 39.0%',
    'パルス波・デューティ比 39.1%',
    'パルス波・デューティ比 39.2%',
    'パルス波・デューティ比 39.3%',
    'パルス波・デューティ比 39.4%',
    'パルス波・デューティ比 39.5%',
    'パルス波・デューティ比 39.6%',
    'パルス波・デューティ比 39.7%',
    'パルス波・デューティ比 39.8%',
    'パルス波・デューティ比 39.9%',
    'パルス波・デューティ比 40.0%',
    'パルス波・デューティ比 40.1%',
    'パルス波・デューティ比 40.2%',
    'パルス波・デューティ比 40.3%',
    'パルス波・デューティ比 40.4%',
    'パルス波・デューティ比 40.5%',
    'パルス波・デューティ比 40.6%',
    'パルス波・デューティ比 40.7%',
    'パルス波・デューティ比 40.8%',
    'パルス波・デューティ比 40.9%',
    'パルス波・デューティ比 41.0%',
    'パルス波・デューティ比 41.1%',
    'パルス波・デューティ比 41.2%',
    'パルス波・デューティ比 41.3%',
    'パルス波・デューティ比 41.4%',
    'パルス波・デューティ比 41.5%',
    'パルス波・デューティ比 41.6%',
    'パルス波・デューティ比 41.7%',
    'パルス波・デューティ比 41.8%',
    'パルス波・デューティ比 41.9%',
    'パルス波・デューティ比 42.0%',
    'パルス波・デューティ比 42.1%',
    'パルス波・デューティ比 42.2%',
    'パルス波・デューティ比 42.3%',
    'パルス波・デューティ比 42.4%',
    'パルス波・デューティ比 42.5%',
    'パルス波・デューティ比 42.6%',
    'パルス波・デューティ比 42.7%',
    'パルス波・デューティ比 42.8%',
    'パルス波・デューティ比 42.9%',
    'パルス波・デューティ比 43.0%',
    'パルス波・デューティ比 43.1%',
    'パルス波・デューティ比 43.2%',
    'パルス波・デューティ比 43.3%',
    'パルス波・デューティ比 43.4%',
    'パルス波・デューティ比 43.5%',
    'パルス波・デューティ比 43.6%',
    'パルス波・デューティ比 43.7%',
    'パルス波・デューティ比 43.8%',
    'パルス波・デューティ比 43.9%',
    'パルス波・デューティ比 44.0%',
    'パルス波・デューティ比 44.1%',
    'パルス波・デューティ比 44.2%',
    'パルス波・デューティ比 44.3%',
    'パルス波・デューティ比 44.4%',
    'パルス波・デューティ比 44.5%',
    'パルス波・デューティ比 44.6%',
    'パルス波・デューティ比 44.7%',
    'パルス波・デューティ比 44.8%',
    'パルス波・デューティ比 44.9%',
    'パルス波・デューティ比 45.0%',
    'パルス波・デューティ比 45.1%',
    'パルス波・デューティ比 45.2%',
    'パルス波・デューティ比 45.3%',
    'パルス波・デューティ比 45.4%',
    'パルス波・デューティ比 45.5%',
    'パルス波・デューティ比 45.6%',
    'パルス波・デューティ比 45.7%',
    'パルス波・デューティ比 45.8%',
    'パルス波・デューティ比 45.9%',
    'パルス波・デューティ比 46.0%',
    'パルス波・デューティ比 46.1%',
    'パルス波・デューティ比 46.2%',
    'パルス波・デューティ比 46.3%',
    'パルス波・デューティ比 46.4%',
    'パルス波・デューティ比 46.5%',
    'パルス波・デューティ比 46.6%',
    'パルス波・デューティ比 46.7%',
    'パルス波・デューティ比 46.8%',
    'パルス波・デューティ比 46.9%',
    'パルス波・デューティ比 47.0%',
    'パルス波・デューティ比 47.1%',
    'パルス波・デューティ比 47.2%',
    'パルス波・デューティ比 47.3%',
    'パルス波・デューティ比 47.4%',
    'パルス波・デューティ比 47.5%',
    'パルス波・デューティ比 47.6%',
    'パルス波・デューティ比 47.7%',
    'パルス波・デューティ比 47.8%',
    'パルス波・デューティ比 47.9%',
    'パルス波・デューティ比 48.0%',
    'パルス波・デューティ比 48.1%',
    'パルス波・デューティ比 48.2%',
    'パルス波・デューティ比 48.3%',
    'パルス波・デューティ比 48.4%',
    'パルス波・デューティ比 48.5%',
    'パルス波・デューティ比 48.6%',
    'パルス波・デューティ比 48.7%',
    'パルス波・デューティ比 48.8%',
    'パルス波・デューティ比 48.9%',
    'パルス波・デューティ比 49.0%',
    'パルス波・デューティ比 49.1%',
    '非対称三角波・上昇区間比 0.1%',
    '非対称三角波・上昇区間比 0.2%',
    '非対称三角波・上昇区間比 0.3%',
    '非対称三角波・上昇区間比 0.4%',
    '非対称三角波・上昇区間比 0.5%',
    '非対称三角波・上昇区間比 0.6%',
    '非対称三角波・上昇区間比 0.7%',
    '非対称三角波・上昇区間比 0.8%',
    '非対称三角波・上昇区間比 0.9%',
    '非対称三角波・上昇区間比 1.0%',
    '非対称三角波・上昇区間比 1.1%',
    '非対称三角波・上昇区間比 1.2%',
    '非対称三角波・上昇区間比 1.3%',
    '非対称三角波・上昇区間比 1.4%',
    '非対称三角波・上昇区間比 1.5%',
    '非対称三角波・上昇区間比 1.6%',
    '非対称三角波・上昇区間比 1.7%',
    '非対称三角波・上昇区間比 1.8%',
    '非対称三角波・上昇区間比 1.9%',
    '非対称三角波・上昇区間比 2.0%',
    '非対称三角波・上昇区間比 2.1%',
    '非対称三角波・上昇区間比 2.2%',
    '非対称三角波・上昇区間比 2.3%',
    '非対称三角波・上昇区間比 2.4%',
    '非対称三角波・上昇区間比 2.5%',
    '非対称三角波・上昇区間比 2.6%',
    '非対称三角波・上昇区間比 2.7%',
    '非対称三角波・上昇区間比 2.8%',
    '非対称三角波・上昇区間比 2.9%',
    '非対称三角波・上昇区間比 3.0%',
    '非対称三角波・上昇区間比 3.1%',
    '非対称三角波・上昇区間比 3.2%',
    '非対称三角波・上昇区間比 3.3%',
    '非対称三角波・上昇区間比 3.4%',
    '非対称三角波・上昇区間比 3.5%',
    '非対称三角波・上昇区間比 3.6%',
    '非対称三角波・上昇区間比 3.7%',
    '非対称三角波・上昇区間比 3.8%',
    '非対称三角波・上昇区間比 3.9%',
    '非対称三角波・上昇区間比 4.0%',
    '非対称三角波・上昇区間比 4.1%',
    '非対称三角波・上昇区間比 4.2%',
    '非対称三角波・上昇区間比 4.3%',
    '非対称三角波・上昇区間比 4.4%',
    '非対称三角波・上昇区間比 4.5%',
    '非対称三角波・上昇区間比 4.6%',
    '非対称三角波・上昇区間比 4.7%',
    '非対称三角波・上昇区間比 4.8%',
    '非対称三角波・上昇区間比 4.9%',
    '非対称三角波・上昇区間比 5.0%',
    '非対称三角波・上昇区間比 5.1%',
    '非対称三角波・上昇区間比 5.2%',
    '非対称三角波・上昇区間比 5.3%',
    '非対称三角波・上昇区間比 5.4%',
    '非対称三角波・上昇区間比 5.5%',
    '非対称三角波・上昇区間比 5.6%',
    '非対称三角波・上昇区間比 5.7%',
    '非対称三角波・上昇区間比 5.8%',
    '非対称三角波・上昇区間比 5.9%',
    '非対称三角波・上昇区間比 6.0%',
    '非対称三角波・上昇区間比 6.1%',
    '非対称三角波・上昇区間比 6.2%',
    '非対称三角波・上昇区間比 6.3%',
    '非対称三角波・上昇区間比 6.4%',
    '非対称三角波・上昇区間比 6.5%',
    '非対称三角波・上昇区間比 6.6%',
    '非対称三角波・上昇区間比 6.7%',
    '非対称三角波・上昇区間比 6.8%',
    '非対称三角波・上昇区間比 6.9%',
    '非対称三角波・上昇区間比 7.0%',
    '非対称三角波・上昇区間比 7.1%',
    '非対称三角波・上昇区間比 7.2%',
    '非対称三角波・上昇区間比 7.3%',
    '非対称三角波・上昇区間比 7.4%',
    '非対称三角波・上昇区間比 7.5%',
    '非対称三角波・上昇区間比 7.6%',
    '非対称三角波・上昇区間比 7.7%',
    '非対称三角波・上昇区間比 7.8%',
    '非対称三角波・上昇区間比 7.9%',
    '非対称三角波・上昇区間比 8.0%',
    '非対称三角波・上昇区間比 8.1%',
    '非対称三角波・上昇区間比 8.2%',
    '非対称三角波・上昇区間比 8.3%',
    '非対称三角波・上昇区間比 8.4%',
    '非対称三角波・上昇区間比 8.5%',
    '非対称三角波・上昇区間比 8.6%',
    '非対称三角波・上昇区間比 8.7%',
    '非対称三角波・上昇区間比 8.8%',
    '非対称三角波・上昇区間比 8.9%',
    '非対称三角波・上昇区間比 9.0%',
    '非対称三角波・上昇区間比 9.1%',
    '非対称三角波・上昇区間比 9.2%',
    '非対称三角波・上昇区間比 9.3%',
    '非対称三角波・上昇区間比 9.4%',
    '非対称三角波・上昇区間比 9.5%',
    '非対称三角波・上昇区間比 9.6%',
    '非対称三角波・上昇区間比 9.7%',
    '非対称三角波・上昇区間比 9.8%',
    '非対称三角波・上昇区間比 9.9%',
    '非対称三角波・上昇区間比 10.0%',
    '非対称三角波・上昇区間比 10.1%',
    '非対称三角波・上昇区間比 10.2%',
    '非対称三角波・上昇区間比 10.3%',
    '非対称三角波・上昇区間比 10.4%',
    '非対称三角波・上昇区間比 10.5%',
    '非対称三角波・上昇区間比 10.6%',
    '非対称三角波・上昇区間比 10.7%',
    '非対称三角波・上昇区間比 10.8%',
    '非対称三角波・上昇区間比 10.9%',
    '非対称三角波・上昇区間比 11.0%',
    '非対称三角波・上昇区間比 11.1%',
    '非対称三角波・上昇区間比 11.2%',
    '非対称三角波・上昇区間比 11.3%',
    '非対称三角波・上昇区間比 11.4%',
    '非対称三角波・上昇区間比 11.5%',
    '非対称三角波・上昇区間比 11.6%',
    '非対称三角波・上昇区間比 11.7%',
    '非対称三角波・上昇区間比 11.8%',
    '非対称三角波・上昇区間比 11.9%',
    '非対称三角波・上昇区間比 12.0%',
    '非対称三角波・上昇区間比 12.1%',
    '非対称三角波・上昇区間比 12.2%',
    '非対称三角波・上昇区間比 12.3%',
    '非対称三角波・上昇区間比 12.4%',
    '非対称三角波・上昇区間比 12.5%',
    '非対称三角波・上昇区間比 12.6%',
    '非対称三角波・上昇区間比 12.7%',
    '非対称三角波・上昇区間比 12.8%',
    '非対称三角波・上昇区間比 12.9%',
    '非対称三角波・上昇区間比 13.0%',
    '非対称三角波・上昇区間比 13.1%',
    '非対称三角波・上昇区間比 13.2%',
    '非対称三角波・上昇区間比 13.3%',
    '非対称三角波・上昇区間比 13.4%',
    '非対称三角波・上昇区間比 13.5%',
    '非対称三角波・上昇区間比 13.6%',
    '非対称三角波・上昇区間比 13.7%',
    '非対称三角波・上昇区間比 13.8%',
    '非対称三角波・上昇区間比 13.9%',
    '非対称三角波・上昇区間比 14.0%',
    '非対称三角波・上昇区間比 14.1%',
    '非対称三角波・上昇区間比 14.2%',
    '非対称三角波・上昇区間比 14.3%',
    '非対称三角波・上昇区間比 14.4%',
    '非対称三角波・上昇区間比 14.5%',
    '非対称三角波・上昇区間比 14.6%',
    '非対称三角波・上昇区間比 14.7%',
    '非対称三角波・上昇区間比 14.8%',
    '非対称三角波・上昇区間比 14.9%',
    '非対称三角波・上昇区間比 15.0%',
    '非対称三角波・上昇区間比 15.1%',
    '非対称三角波・上昇区間比 15.2%',
    '非対称三角波・上昇区間比 15.3%',
    '非対称三角波・上昇区間比 15.4%',
    '非対称三角波・上昇区間比 15.5%',
    '非対称三角波・上昇区間比 15.6%',
    '非対称三角波・上昇区間比 15.7%',
    '非対称三角波・上昇区間比 15.8%',
    '非対称三角波・上昇区間比 15.9%',
    '非対称三角波・上昇区間比 16.0%',
    '非対称三角波・上昇区間比 16.1%',
    '非対称三角波・上昇区間比 16.2%',
    '非対称三角波・上昇区間比 16.3%',
    '非対称三角波・上昇区間比 16.4%',
    '非対称三角波・上昇区間比 16.5%',
    '非対称三角波・上昇区間比 16.6%',
    '非対称三角波・上昇区間比 16.7%',
    '非対称三角波・上昇区間比 16.8%',
    '非対称三角波・上昇区間比 16.9%',
    '非対称三角波・上昇区間比 17.0%',
    '非対称三角波・上昇区間比 17.1%',
    '非対称三角波・上昇区間比 17.2%',
    '非対称三角波・上昇区間比 17.3%',
    '非対称三角波・上昇区間比 17.4%',
    '非対称三角波・上昇区間比 17.5%',
    '非対称三角波・上昇区間比 17.6%',
    '非対称三角波・上昇区間比 17.7%',
    '非対称三角波・上昇区間比 17.8%',
    '非対称三角波・上昇区間比 17.9%',
    '非対称三角波・上昇区間比 18.0%',
    '非対称三角波・上昇区間比 18.1%',
    '非対称三角波・上昇区間比 18.2%',
    '非対称三角波・上昇区間比 18.3%',
    '非対称三角波・上昇区間比 18.4%',
    '非対称三角波・上昇区間比 18.5%',
    '非対称三角波・上昇区間比 18.6%',
    '非対称三角波・上昇区間比 18.7%',
    '非対称三角波・上昇区間比 18.8%',
    '非対称三角波・上昇区間比 18.9%',
    '非対称三角波・上昇区間比 19.0%',
    '非対称三角波・上昇区間比 19.1%',
    '非対称三角波・上昇区間比 19.2%',
    '非対称三角波・上昇区間比 19.3%',
    '非対称三角波・上昇区間比 19.4%',
    '非対称三角波・上昇区間比 19.5%',
    '非対称三角波・上昇区間比 19.6%',
    '非対称三角波・上昇区間比 19.7%',
    '非対称三角波・上昇区間比 19.8%',
    '非対称三角波・上昇区間比 19.9%',
    '非対称三角波・上昇区間比 20.0%',
    '非対称三角波・上昇区間比 20.1%',
    '非対称三角波・上昇区間比 20.2%',
    '非対称三角波・上昇区間比 20.3%',
    '非対称三角波・上昇区間比 20.4%',
    '非対称三角波・上昇区間比 20.5%',
    '非対称三角波・上昇区間比 20.6%',
    '非対称三角波・上昇区間比 20.7%',
    '非対称三角波・上昇区間比 20.8%',
    '非対称三角波・上昇区間比 20.9%',
    '非対称三角波・上昇区間比 21.0%',
    '非対称三角波・上昇区間比 21.1%',
    '非対称三角波・上昇区間比 21.2%',
    '非対称三角波・上昇区間比 21.3%',
    '非対称三角波・上昇区間比 21.4%',
    '非対称三角波・上昇区間比 21.5%',
    '非対称三角波・上昇区間比 21.6%',
    '非対称三角波・上昇区間比 21.7%',
    '非対称三角波・上昇区間比 21.8%',
    '非対称三角波・上昇区間比 21.9%',
    '非対称三角波・上昇区間比 22.0%',
    '非対称三角波・上昇区間比 22.1%',
    '非対称三角波・上昇区間比 22.2%',
    '非対称三角波・上昇区間比 22.3%',
    '非対称三角波・上昇区間比 22.4%',
    '非対称三角波・上昇区間比 22.5%',
    '非対称三角波・上昇区間比 22.6%',
    '非対称三角波・上昇区間比 22.7%',
    '非対称三角波・上昇区間比 22.8%',
    '非対称三角波・上昇区間比 22.9%',
    '非対称三角波・上昇区間比 23.0%',
    '非対称三角波・上昇区間比 23.1%',
    '非対称三角波・上昇区間比 23.2%',
    '非対称三角波・上昇区間比 23.3%',
    '非対称三角波・上昇区間比 23.4%',
    '非対称三角波・上昇区間比 23.5%',
    '非対称三角波・上昇区間比 23.6%',
    '非対称三角波・上昇区間比 23.7%',
    '非対称三角波・上昇区間比 23.8%',
    '非対称三角波・上昇区間比 23.9%',
    '非対称三角波・上昇区間比 24.0%',
    '非対称三角波・上昇区間比 24.1%',
    '非対称三角波・上昇区間比 24.2%',
    '非対称三角波・上昇区間比 24.3%',
    '非対称三角波・上昇区間比 24.4%',
    '非対称三角波・上昇区間比 24.5%',
    '非対称三角波・上昇区間比 24.6%',
    '非対称三角波・上昇区間比 24.7%',
    '非対称三角波・上昇区間比 24.8%',
    '非対称三角波・上昇区間比 24.9%',
    '非対称三角波・上昇区間比 25.0%',
    '非対称三角波・上昇区間比 25.1%',
    '非対称三角波・上昇区間比 25.2%',
    '非対称三角波・上昇区間比 25.3%',
    '非対称三角波・上昇区間比 25.4%',
    '非対称三角波・上昇区間比 25.5%',
    '非対称三角波・上昇区間比 25.6%',
    '非対称三角波・上昇区間比 25.7%',
    '非対称三角波・上昇区間比 25.8%',
    '非対称三角波・上昇区間比 25.9%',
    '非対称三角波・上昇区間比 26.0%',
    '非対称三角波・上昇区間比 26.1%',
    '非対称三角波・上昇区間比 26.2%',
    '非対称三角波・上昇区間比 26.3%',
    '非対称三角波・上昇区間比 26.4%',
    '非対称三角波・上昇区間比 26.5%',
    '非対称三角波・上昇区間比 26.6%',
    '非対称三角波・上昇区間比 26.7%',
    '非対称三角波・上昇区間比 26.8%',
    '非対称三角波・上昇区間比 26.9%',
    '非対称三角波・上昇区間比 27.0%',
    '非対称三角波・上昇区間比 27.1%',
    '非対称三角波・上昇区間比 27.2%',
    '非対称三角波・上昇区間比 27.3%',
    '非対称三角波・上昇区間比 27.4%',
    '非対称三角波・上昇区間比 27.5%',
    '非対称三角波・上昇区間比 27.6%',
    '非対称三角波・上昇区間比 27.7%',
    '非対称三角波・上昇区間比 27.8%',
    '非対称三角波・上昇区間比 27.9%',
    '非対称三角波・上昇区間比 28.0%',
    '非対称三角波・上昇区間比 28.1%',
    '非対称三角波・上昇区間比 28.2%',
    '非対称三角波・上昇区間比 28.3%',
    '非対称三角波・上昇区間比 28.4%',
    '非対称三角波・上昇区間比 28.5%',
    '非対称三角波・上昇区間比 28.6%',
    '非対称三角波・上昇区間比 28.7%',
    '非対称三角波・上昇区間比 28.8%',
    '非対称三角波・上昇区間比 28.9%',
    '非対称三角波・上昇区間比 29.0%',
    '非対称三角波・上昇区間比 29.1%',
    '非対称三角波・上昇区間比 29.2%',
    '非対称三角波・上昇区間比 29.3%',
    '非対称三角波・上昇区間比 29.4%',
    '非対称三角波・上昇区間比 29.5%',
    '非対称三角波・上昇区間比 29.6%',
    '非対称三角波・上昇区間比 29.7%',
    '非対称三角波・上昇区間比 29.8%',
    '非対称三角波・上昇区間比 29.9%',
    '非対称三角波・上昇区間比 30.0%',
    '非対称三角波・上昇区間比 30.1%',
    '非対称三角波・上昇区間比 30.2%',
    '非対称三角波・上昇区間比 30.3%',
    '非対称三角波・上昇区間比 30.4%',
    '非対称三角波・上昇区間比 30.5%',
    '非対称三角波・上昇区間比 30.6%',
    '非対称三角波・上昇区間比 30.7%',
    '非対称三角波・上昇区間比 30.8%',
    '非対称三角波・上昇区間比 30.9%',
    '非対称三角波・上昇区間比 31.0%',
    '非対称三角波・上昇区間比 31.1%',
    '非対称三角波・上昇区間比 31.2%',
    '非対称三角波・上昇区間比 31.3%',
    '非対称三角波・上昇区間比 31.4%',
    '非対称三角波・上昇区間比 31.5%',
    '非対称三角波・上昇区間比 31.6%',
    '非対称三角波・上昇区間比 31.7%',
    '非対称三角波・上昇区間比 31.8%',
    '非対称三角波・上昇区間比 31.9%',
    '非対称三角波・上昇区間比 32.0%',
    '非対称三角波・上昇区間比 32.1%',
    '非対称三角波・上昇区間比 32.2%',
    '非対称三角波・上昇区間比 32.3%',
    '非対称三角波・上昇区間比 32.4%',
    '非対称三角波・上昇区間比 32.5%',
    '非対称三角波・上昇区間比 32.6%',
    '非対称三角波・上昇区間比 32.7%',
    '非対称三角波・上昇区間比 32.8%',
    '非対称三角波・上昇区間比 32.9%',
    '非対称三角波・上昇区間比 33.0%',
    '非対称三角波・上昇区間比 33.1%',
    '非対称三角波・上昇区間比 33.2%',
    '非対称三角波・上昇区間比 33.3%',
    '非対称三角波・上昇区間比 33.4%',
    '非対称三角波・上昇区間比 33.5%',
    '非対称三角波・上昇区間比 33.6%',
    '非対称三角波・上昇区間比 33.7%',
    '非対称三角波・上昇区間比 33.8%',
    '非対称三角波・上昇区間比 33.9%',
    '非対称三角波・上昇区間比 34.0%',
    '非対称三角波・上昇区間比 34.1%',
    '非対称三角波・上昇区間比 34.2%',
    '非対称三角波・上昇区間比 34.3%',
    '非対称三角波・上昇区間比 34.4%',
    '非対称三角波・上昇区間比 34.5%',
    '非対称三角波・上昇区間比 34.6%',
    '非対称三角波・上昇区間比 34.7%',
    '非対称三角波・上昇区間比 34.8%',
    '非対称三角波・上昇区間比 34.9%',
    '非対称三角波・上昇区間比 35.0%',
    '非対称三角波・上昇区間比 35.1%',
    '非対称三角波・上昇区間比 35.2%',
    '非対称三角波・上昇区間比 35.3%',
    '非対称三角波・上昇区間比 35.4%',
    '非対称三角波・上昇区間比 35.5%',
    '非対称三角波・上昇区間比 35.6%',
    '非対称三角波・上昇区間比 35.7%',
    '非対称三角波・上昇区間比 35.8%',
    '非対称三角波・上昇区間比 35.9%',
    '非対称三角波・上昇区間比 36.0%',
    '非対称三角波・上昇区間比 36.1%',
    '非対称三角波・上昇区間比 36.2%',
    '非対称三角波・上昇区間比 36.3%',
    '非対称三角波・上昇区間比 36.4%',
    '非対称三角波・上昇区間比 36.5%',
    '非対称三角波・上昇区間比 36.6%',
    '非対称三角波・上昇区間比 36.7%',
    '非対称三角波・上昇区間比 36.8%',
    '非対称三角波・上昇区間比 36.9%',
    '非対称三角波・上昇区間比 37.0%',
    '非対称三角波・上昇区間比 37.1%',
    '非対称三角波・上昇区間比 37.2%',
    '非対称三角波・上昇区間比 37.3%',
    '非対称三角波・上昇区間比 37.4%',
    '非対称三角波・上昇区間比 37.5%',
    '非対称三角波・上昇区間比 37.6%',
    '非対称三角波・上昇区間比 37.7%',
    '非対称三角波・上昇区間比 37.8%',
    '非対称三角波・上昇区間比 37.9%',
    '非対称三角波・上昇区間比 38.0%',
    '非対称三角波・上昇区間比 38.1%',
    '非対称三角波・上昇区間比 38.2%',
    '非対称三角波・上昇区間比 38.3%',
    '非対称三角波・上昇区間比 38.4%',
    '非対称三角波・上昇区間比 38.5%',
    '非対称三角波・上昇区間比 38.6%',
    '非対称三角波・上昇区間比 38.7%',
    '非対称三角波・上昇区間比 38.8%',
    '非対称三角波・上昇区間比 38.9%',
    '非対称三角波・上昇区間比 39.0%',
    '非対称三角波・上昇区間比 39.1%',
    '非対称三角波・上昇区間比 39.2%',
    '非対称三角波・上昇区間比 39.3%',
    '非対称三角波・上昇区間比 39.4%',
    '非対称三角波・上昇区間比 39.5%',
    '非対称三角波・上昇区間比 39.6%',
    '非対称三角波・上昇区間比 39.7%',
    '非対称三角波・上昇区間比 39.8%',
    '非対称三角波・上昇区間比 39.9%',
    '非対称三角波・上昇区間比 40.0%',
    '非対称三角波・上昇区間比 40.1%',
    '非対称三角波・上昇区間比 40.2%',
    '非対称三角波・上昇区間比 40.3%',
    '非対称三角波・上昇区間比 40.4%',
    '非対称三角波・上昇区間比 40.5%',
    '非対称三角波・上昇区間比 40.6%',
    '非対称三角波・上昇区間比 40.7%',
    '非対称三角波・上昇区間比 40.8%',
    '非対称三角波・上昇区間比 40.9%',
    '非対称三角波・上昇区間比 41.0%',
    '非対称三角波・上昇区間比 41.1%',
    '非対称三角波・上昇区間比 41.2%',
    '非対称三角波・上昇区間比 41.3%',
    '非対称三角波・上昇区間比 41.4%',
    '非対称三角波・上昇区間比 41.5%',
    '非対称三角波・上昇区間比 41.6%',
    '非対称三角波・上昇区間比 41.7%',
    '非対称三角波・上昇区間比 41.8%',
    '非対称三角波・上昇区間比 41.9%',
    '非対称三角波・上昇区間比 42.0%',
    '非対称三角波・上昇区間比 42.1%',
    '非対称三角波・上昇区間比 42.2%',
    '非対称三角波・上昇区間比 42.3%',
    '非対称三角波・上昇区間比 42.4%',
    '非対称三角波・上昇区間比 42.5%',
    '非対称三角波・上昇区間比 42.6%',
    '非対称三角波・上昇区間比 42.7%',
    '非対称三角波・上昇区間比 42.8%',
    '非対称三角波・上昇区間比 42.9%',
    '非対称三角波・上昇区間比 43.0%',
    '非対称三角波・上昇区間比 43.1%',
    '非対称三角波・上昇区間比 43.2%',
    '非対称三角波・上昇区間比 43.3%',
    '非対称三角波・上昇区間比 43.4%',
    '非対称三角波・上昇区間比 43.5%',
    '非対称三角波・上昇区間比 43.6%',
    '非対称三角波・上昇区間比 43.7%',
    '非対称三角波・上昇区間比 43.8%',
    '非対称三角波・上昇区間比 43.9%',
    '非対称三角波・上昇区間比 44.0%',
    '非対称三角波・上昇区間比 44.1%',
    '非対称三角波・上昇区間比 44.2%',
    '非対称三角波・上昇区間比 44.3%',
    '非対称三角波・上昇区間比 44.4%',
    '非対称三角波・上昇区間比 44.5%',
    '非対称三角波・上昇区間比 44.6%',
    '非対称三角波・上昇区間比 44.7%',
    '非対称三角波・上昇区間比 44.8%',
    '非対称三角波・上昇区間比 44.9%',
    '非対称三角波・上昇区間比 45.0%',
    '非対称三角波・上昇区間比 45.1%',
    '非対称三角波・上昇区間比 45.2%',
    '非対称三角波・上昇区間比 45.3%',
    '非対称三角波・上昇区間比 45.4%',
    '非対称三角波・上昇区間比 45.5%',
    '非対称三角波・上昇区間比 45.6%',
    '非対称三角波・上昇区間比 45.7%',
    '非対称三角波・上昇区間比 45.8%',
    '非対称三角波・上昇区間比 45.9%',
    '非対称三角波・上昇区間比 46.0%',
    '非対称三角波・上昇区間比 46.1%',
    '非対称三角波・上昇区間比 46.2%',
    '非対称三角波・上昇区間比 46.3%',
    '非対称三角波・上昇区間比 46.4%',
    '非対称三角波・上昇区間比 46.5%',
    '非対称三角波・上昇区間比 46.6%',
    '非対称三角波・上昇区間比 46.7%',
    '非対称三角波・上昇区間比 46.8%',
    '非対称三角波・上昇区間比 46.9%',
    '非対称三角波・上昇区間比 47.0%',
    '非対称三角波・上昇区間比 47.1%',
    '非対称三角波・上昇区間比 47.2%',
    '非対称三角波・上昇区間比 47.3%',
    '非対称三角波・上昇区間比 47.4%',
    '非対称三角波・上昇区間比 47.5%',
    '非対称三角波・上昇区間比 47.6%',
    '非対称三角波・上昇区間比 47.7%',
    '非対称三角波・上昇区間比 47.8%',
    '非対称三角波・上昇区間比 47.9%',
    '非対称三角波・上昇区間比 48.0%',
    '非対称三角波・上昇区間比 48.1%',
    '非対称三角波・上昇区間比 48.2%',
    '非対称三角波・上昇区間比 48.3%',
    '非対称三角波・上昇区間比 48.4%',
    '非対称三角波・上昇区間比 48.5%',
    '非対称三角波・上昇区間比 48.6%',
    '非対称三角波・上昇区間比 48.7%',
    '非対称三角波・上昇区間比 48.8%',
    '非対称三角波・上昇区間比 48.9%',
    '非対称三角波・上昇区間比 49.0%',
    '非対称台形波・平坦部比 0.1%',
    '非対称台形波・平坦部比 0.2%',
    '非対称台形波・平坦部比 0.3%',
    '非対称台形波・平坦部比 0.4%',
    '非対称台形波・平坦部比 0.5%',
    '非対称台形波・平坦部比 0.6%',
    '非対称台形波・平坦部比 0.7%',
    '非対称台形波・平坦部比 0.8%',
    '非対称台形波・平坦部比 0.9%',
    '非対称台形波・平坦部比 1.0%',
    '非対称台形波・平坦部比 1.1%',
    '非対称台形波・平坦部比 1.2%',
    '非対称台形波・平坦部比 1.3%',
    '非対称台形波・平坦部比 1.4%',
    '非対称台形波・平坦部比 1.5%',
    '非対称台形波・平坦部比 1.6%',
    '非対称台形波・平坦部比 1.7%',
    '非対称台形波・平坦部比 1.8%',
    '非対称台形波・平坦部比 1.9%',
    '非対称台形波・平坦部比 2.0%',
    '非対称台形波・平坦部比 2.1%',
    '非対称台形波・平坦部比 2.2%',
    '非対称台形波・平坦部比 2.3%',
    '非対称台形波・平坦部比 2.4%',
    '非対称台形波・平坦部比 2.5%',
    '非対称台形波・平坦部比 2.6%',
    '非対称台形波・平坦部比 2.7%',
    '非対称台形波・平坦部比 2.8%',
    '非対称台形波・平坦部比 2.9%',
    '非対称台形波・平坦部比 3.0%',
    '非対称台形波・平坦部比 3.1%',
    '非対称台形波・平坦部比 3.2%',
    '非対称台形波・平坦部比 3.3%',
    '非対称台形波・平坦部比 3.4%',
    '非対称台形波・平坦部比 3.5%',
    '非対称台形波・平坦部比 3.6%',
    '非対称台形波・平坦部比 3.7%',
    '非対称台形波・平坦部比 3.8%',
    '非対称台形波・平坦部比 3.9%',
    '非対称台形波・平坦部比 4.0%',
    '非対称台形波・平坦部比 4.1%',
    '非対称台形波・平坦部比 4.2%',
    '非対称台形波・平坦部比 4.3%',
    '非対称台形波・平坦部比 4.4%',
    '非対称台形波・平坦部比 4.5%',
    '非対称台形波・平坦部比 4.6%',
    '非対称台形波・平坦部比 4.7%',
    '非対称台形波・平坦部比 4.8%',
    '非対称台形波・平坦部比 4.9%',
    '非対称台形波・平坦部比 5.0%',
    '非対称台形波・平坦部比 5.1%',
    '非対称台形波・平坦部比 5.2%',
    '非対称台形波・平坦部比 5.3%',
    '非対称台形波・平坦部比 5.4%',
    '非対称台形波・平坦部比 5.5%',
    '非対称台形波・平坦部比 5.6%',
    '非対称台形波・平坦部比 5.7%',
    '非対称台形波・平坦部比 5.8%',
    '非対称台形波・平坦部比 5.9%',
    '非対称台形波・平坦部比 6.0%',
    '非対称台形波・平坦部比 6.1%',
    '非対称台形波・平坦部比 6.2%',
    '非対称台形波・平坦部比 6.3%',
    '非対称台形波・平坦部比 6.4%',
    '非対称台形波・平坦部比 6.5%',
    '非対称台形波・平坦部比 6.6%',
    '非対称台形波・平坦部比 6.7%',
    '非対称台形波・平坦部比 6.8%',
    '非対称台形波・平坦部比 6.9%',
    '非対称台形波・平坦部比 7.0%',
    '非対称台形波・平坦部比 7.1%',
    '非対称台形波・平坦部比 7.2%',
    '非対称台形波・平坦部比 7.3%',
    '非対称台形波・平坦部比 7.4%',
    '非対称台形波・平坦部比 7.5%',
    '非対称台形波・平坦部比 7.6%',
    '非対称台形波・平坦部比 7.7%',
    '非対称台形波・平坦部比 7.8%',
    '非対称台形波・平坦部比 7.9%',
    '非対称台形波・平坦部比 8.0%',
    '非対称台形波・平坦部比 8.1%',
    '非対称台形波・平坦部比 8.2%',
    '非対称台形波・平坦部比 8.3%',
    '非対称台形波・平坦部比 8.4%',
    '非対称台形波・平坦部比 8.5%',
    '非対称台形波・平坦部比 8.6%',
    '非対称台形波・平坦部比 8.7%',
    '非対称台形波・平坦部比 8.8%',
    '非対称台形波・平坦部比 8.9%',
    '非対称台形波・平坦部比 9.0%',
    '非対称台形波・平坦部比 9.1%',
    '非対称台形波・平坦部比 9.2%',
    '非対称台形波・平坦部比 9.3%',
    '非対称台形波・平坦部比 9.4%',
    '非対称台形波・平坦部比 9.5%',
    '非対称台形波・平坦部比 9.6%',
    '非対称台形波・平坦部比 9.7%',
    '非対称台形波・平坦部比 9.8%',
    '非対称台形波・平坦部比 9.9%',
    '非対称台形波・平坦部比 10.0%',
    '非対称台形波・平坦部比 10.1%',
    '非対称台形波・平坦部比 10.2%',
    '非対称台形波・平坦部比 10.3%',
    '非対称台形波・平坦部比 10.4%',
    '非対称台形波・平坦部比 10.5%',
    '非対称台形波・平坦部比 10.6%',
    '非対称台形波・平坦部比 10.7%',
    '非対称台形波・平坦部比 10.8%',
    '非対称台形波・平坦部比 10.9%',
    '非対称台形波・平坦部比 11.0%',
    '非対称台形波・平坦部比 11.1%',
    '非対称台形波・平坦部比 11.2%',
    '非対称台形波・平坦部比 11.3%',
    '非対称台形波・平坦部比 11.4%',
    '非対称台形波・平坦部比 11.5%',
    '非対称台形波・平坦部比 11.6%',
    '非対称台形波・平坦部比 11.7%',
    '非対称台形波・平坦部比 11.8%',
    '非対称台形波・平坦部比 11.9%',
    '非対称台形波・平坦部比 12.0%',
    '非対称台形波・平坦部比 12.1%',
    '非対称台形波・平坦部比 12.2%',
    '非対称台形波・平坦部比 12.3%',
    '非対称台形波・平坦部比 12.4%',
    '非対称台形波・平坦部比 12.5%',
    '非対称台形波・平坦部比 12.6%',
    '非対称台形波・平坦部比 12.7%',
    '非対称台形波・平坦部比 12.8%',
    '非対称台形波・平坦部比 12.9%',
    '非対称台形波・平坦部比 13.0%',
    '非対称台形波・平坦部比 13.1%',
    '非対称台形波・平坦部比 13.2%',
    '非対称台形波・平坦部比 13.3%',
    '非対称台形波・平坦部比 13.4%',
    '非対称台形波・平坦部比 13.5%',
    '非対称台形波・平坦部比 13.6%',
    '非対称台形波・平坦部比 13.7%',
    '非対称台形波・平坦部比 13.8%',
    '非対称台形波・平坦部比 13.9%',
    '非対称台形波・平坦部比 14.0%',
    '非対称台形波・平坦部比 14.1%',
    '非対称台形波・平坦部比 14.2%',
    '非対称台形波・平坦部比 14.3%',
    '非対称台形波・平坦部比 14.4%',
    '非対称台形波・平坦部比 14.5%',
    '非対称台形波・平坦部比 14.6%',
    '非対称台形波・平坦部比 14.7%',
    '非対称台形波・平坦部比 14.8%',
    '非対称台形波・平坦部比 14.9%',
    '非対称台形波・平坦部比 15.0%',
    '非対称台形波・平坦部比 15.1%',
    '非対称台形波・平坦部比 15.2%',
    '非対称台形波・平坦部比 15.3%',
    '非対称台形波・平坦部比 15.4%',
    '非対称台形波・平坦部比 15.5%',
    '非対称台形波・平坦部比 15.6%',
    '非対称台形波・平坦部比 15.7%',
    '非対称台形波・平坦部比 15.8%',
    '非対称台形波・平坦部比 15.9%',
    '非対称台形波・平坦部比 16.0%',
    '非対称台形波・平坦部比 16.1%',
    '非対称台形波・平坦部比 16.2%',
    '非対称台形波・平坦部比 16.3%',
    '非対称台形波・平坦部比 16.4%',
    '非対称台形波・平坦部比 16.5%',
    '非対称台形波・平坦部比 16.6%',
    '非対称台形波・平坦部比 16.7%',
    '非対称台形波・平坦部比 16.8%',
    '非対称台形波・平坦部比 16.9%',
    '非対称台形波・平坦部比 17.0%',
    '非対称台形波・平坦部比 17.1%',
    '非対称台形波・平坦部比 17.2%',
    '非対称台形波・平坦部比 17.3%',
    '非対称台形波・平坦部比 17.4%',
    '非対称台形波・平坦部比 17.5%',
    '非対称台形波・平坦部比 17.6%',
    '非対称台形波・平坦部比 17.7%',
    '非対称台形波・平坦部比 17.8%',
    '非対称台形波・平坦部比 17.9%',
    '非対称台形波・平坦部比 18.0%',
    '非対称台形波・平坦部比 18.1%',
    '非対称台形波・平坦部比 18.2%',
    '非対称台形波・平坦部比 18.3%',
    '非対称台形波・平坦部比 18.4%',
    '非対称台形波・平坦部比 18.5%',
    '非対称台形波・平坦部比 18.6%',
    '非対称台形波・平坦部比 18.7%',
    '非対称台形波・平坦部比 18.8%',
    '非対称台形波・平坦部比 18.9%',
    '非対称台形波・平坦部比 19.0%',
    '非対称台形波・平坦部比 19.1%',
    '非対称台形波・平坦部比 19.2%',
    '非対称台形波・平坦部比 19.3%',
    '非対称台形波・平坦部比 19.4%',
    '非対称台形波・平坦部比 19.5%',
    '非対称台形波・平坦部比 19.6%',
    '非対称台形波・平坦部比 19.7%',
    '非対称台形波・平坦部比 19.8%',
    '非対称台形波・平坦部比 19.9%',
    '非対称台形波・平坦部比 20.0%',
    '非対称台形波・平坦部比 20.1%',
    '非対称台形波・平坦部比 20.2%',
    '非対称台形波・平坦部比 20.3%',
    '非対称台形波・平坦部比 20.4%',
    '非対称台形波・平坦部比 20.5%',
    '非対称台形波・平坦部比 20.6%',
    '非対称台形波・平坦部比 20.7%',
    '非対称台形波・平坦部比 20.8%',
    '非対称台形波・平坦部比 20.9%',
    '非対称台形波・平坦部比 21.0%',
    '非対称台形波・平坦部比 21.1%',
    '非対称台形波・平坦部比 21.2%',
    '非対称台形波・平坦部比 21.3%',
    '非対称台形波・平坦部比 21.4%',
    '非対称台形波・平坦部比 21.5%',
    '非対称台形波・平坦部比 21.6%',
    '非対称台形波・平坦部比 21.7%',
    '非対称台形波・平坦部比 21.8%',
    '非対称台形波・平坦部比 21.9%',
    '非対称台形波・平坦部比 22.0%',
    '非対称台形波・平坦部比 22.1%',
    '非対称台形波・平坦部比 22.2%',
    '非対称台形波・平坦部比 22.3%',
    '非対称台形波・平坦部比 22.4%',
    '非対称台形波・平坦部比 22.5%',
    '非対称台形波・平坦部比 22.6%',
    '非対称台形波・平坦部比 22.7%',
    '非対称台形波・平坦部比 22.8%',
    '非対称台形波・平坦部比 22.9%',
    '非対称台形波・平坦部比 23.0%',
    '非対称台形波・平坦部比 23.1%',
    '非対称台形波・平坦部比 23.2%',
    '非対称台形波・平坦部比 23.3%',
    '非対称台形波・平坦部比 23.4%',
    '非対称台形波・平坦部比 23.5%',
    '非対称台形波・平坦部比 23.6%',
    '非対称台形波・平坦部比 23.7%',
    '非対称台形波・平坦部比 23.8%',
    '非対称台形波・平坦部比 23.9%',
    '非対称台形波・平坦部比 24.0%',
    '非対称台形波・平坦部比 24.1%',
    '非対称台形波・平坦部比 24.2%',
    '非対称台形波・平坦部比 24.3%',
    '非対称台形波・平坦部比 24.4%',
    '非対称台形波・平坦部比 24.5%',
    '非対称台形波・平坦部比 24.6%',
    '非対称台形波・平坦部比 24.7%',
    '非対称台形波・平坦部比 24.8%',
    '非対称台形波・平坦部比 24.9%',
    '非対称台形波・平坦部比 25.0%',
    '非対称台形波・平坦部比 25.1%',
    '非対称台形波・平坦部比 25.2%',
    '非対称台形波・平坦部比 25.3%',
    '非対称台形波・平坦部比 25.4%',
    '非対称台形波・平坦部比 25.5%',
    '非対称台形波・平坦部比 25.6%',
    '非対称台形波・平坦部比 25.7%',
    '非対称台形波・平坦部比 25.8%',
    '非対称台形波・平坦部比 25.9%',
    '非対称台形波・平坦部比 26.0%',
    '非対称台形波・平坦部比 26.1%',
    '非対称台形波・平坦部比 26.2%',
    '非対称台形波・平坦部比 26.3%',
    '非対称台形波・平坦部比 26.4%',
    '非対称台形波・平坦部比 26.5%',
    '非対称台形波・平坦部比 26.6%',
    '非対称台形波・平坦部比 26.7%',
    '非対称台形波・平坦部比 26.8%',
    '非対称台形波・平坦部比 26.9%',
    '非対称台形波・平坦部比 27.0%',
    '非対称台形波・平坦部比 27.1%',
    '非対称台形波・平坦部比 27.2%',
    '非対称台形波・平坦部比 27.3%',
    '非対称台形波・平坦部比 27.4%',
    '非対称台形波・平坦部比 27.5%',
    '非対称台形波・平坦部比 27.6%',
    '非対称台形波・平坦部比 27.7%',
    '非対称台形波・平坦部比 27.8%',
    '非対称台形波・平坦部比 27.9%',
    '非対称台形波・平坦部比 28.0%',
    '非対称台形波・平坦部比 28.1%',
    '非対称台形波・平坦部比 28.2%',
    '非対称台形波・平坦部比 28.3%',
    '非対称台形波・平坦部比 28.4%',
    '非対称台形波・平坦部比 28.5%',
    '非対称台形波・平坦部比 28.6%',
    '非対称台形波・平坦部比 28.7%',
    '非対称台形波・平坦部比 28.8%',
    '非対称台形波・平坦部比 28.9%',
    '非対称台形波・平坦部比 29.0%',
    '非対称台形波・平坦部比 29.1%',
    '非対称台形波・平坦部比 29.2%',
    '非対称台形波・平坦部比 29.3%',
    '非対称台形波・平坦部比 29.4%',
    '非対称台形波・平坦部比 29.5%',
    '非対称台形波・平坦部比 29.6%',
    '非対称台形波・平坦部比 29.7%',
    '非対称台形波・平坦部比 29.8%',
    '非対称台形波・平坦部比 29.9%',
    '非対称台形波・平坦部比 30.0%',
    '非対称台形波・平坦部比 30.1%',
    '非対称台形波・平坦部比 30.2%',
    '非対称台形波・平坦部比 30.3%',
    '非対称台形波・平坦部比 30.4%',
    '非対称台形波・平坦部比 30.5%',
    '非対称台形波・平坦部比 30.6%',
    '非対称台形波・平坦部比 30.7%',
    '非対称台形波・平坦部比 30.8%',
    '非対称台形波・平坦部比 30.9%',
    '非対称台形波・平坦部比 31.0%',
    '非対称台形波・平坦部比 31.1%',
    '非対称台形波・平坦部比 31.2%',
    '非対称台形波・平坦部比 31.3%',
    '非対称台形波・平坦部比 31.4%',
    '非対称台形波・平坦部比 31.5%',
    '非対称台形波・平坦部比 31.6%',
    '非対称台形波・平坦部比 31.7%',
    '非対称台形波・平坦部比 31.8%',
    '非対称台形波・平坦部比 31.9%',
    '非対称台形波・平坦部比 32.0%',
    '非対称台形波・平坦部比 32.1%',
    '非対称台形波・平坦部比 32.2%',
    '非対称台形波・平坦部比 32.3%',
    '非対称台形波・平坦部比 32.4%',
    '非対称台形波・平坦部比 32.5%',
    '非対称台形波・平坦部比 32.6%',
    '非対称台形波・平坦部比 32.7%',
    '非対称台形波・平坦部比 32.8%',
    '非対称台形波・平坦部比 32.9%',
    '非対称台形波・平坦部比 33.0%',
    '非対称台形波・平坦部比 33.1%',
    '非対称台形波・平坦部比 33.2%',
    '非対称台形波・平坦部比 33.3%',
    '非対称台形波・平坦部比 33.4%',
    '非対称台形波・平坦部比 33.5%',
    '非対称台形波・平坦部比 33.6%',
    '非対称台形波・平坦部比 33.7%',
    '非対称台形波・平坦部比 33.8%',
    '非対称台形波・平坦部比 33.9%',
    '非対称台形波・平坦部比 34.0%',
    '非対称台形波・平坦部比 34.1%',
    '非対称台形波・平坦部比 34.2%',
    '非対称台形波・平坦部比 34.3%',
    '非対称台形波・平坦部比 34.4%',
    '非対称台形波・平坦部比 34.5%',
    '非対称台形波・平坦部比 34.6%',
    '非対称台形波・平坦部比 34.7%',
    '非対称台形波・平坦部比 34.8%',
    '非対称台形波・平坦部比 34.9%',
    '非対称台形波・平坦部比 35.0%',
    '非対称台形波・平坦部比 35.1%',
    '非対称台形波・平坦部比 35.2%',
    '非対称台形波・平坦部比 35.3%',
    '非対称台形波・平坦部比 35.4%',
    '非対称台形波・平坦部比 35.5%',
    '非対称台形波・平坦部比 35.6%',
    '非対称台形波・平坦部比 35.7%',
    '非対称台形波・平坦部比 35.8%',
    '非対称台形波・平坦部比 35.9%',
    '非対称台形波・平坦部比 36.0%',
    '非対称台形波・平坦部比 36.1%',
    '非対称台形波・平坦部比 36.2%',
    '非対称台形波・平坦部比 36.3%',
    '非対称台形波・平坦部比 36.4%',
    '非対称台形波・平坦部比 36.5%',
    '非対称台形波・平坦部比 36.6%',
    '非対称台形波・平坦部比 36.7%',
    '非対称台形波・平坦部比 36.8%',
    '非対称台形波・平坦部比 36.9%',
    '非対称台形波・平坦部比 37.0%',
    '非対称台形波・平坦部比 37.1%',
    '非対称台形波・平坦部比 37.2%',
    '非対称台形波・平坦部比 37.3%',
    '非対称台形波・平坦部比 37.4%',
    '非対称台形波・平坦部比 37.5%',
    '非対称台形波・平坦部比 37.6%',
    '非対称台形波・平坦部比 37.7%',
    '非対称台形波・平坦部比 37.8%',
    '非対称台形波・平坦部比 37.9%',
    '非対称台形波・平坦部比 38.0%',
    '非対称台形波・平坦部比 38.1%',
    '非対称台形波・平坦部比 38.2%',
    '非対称台形波・平坦部比 38.3%',
    '非対称台形波・平坦部比 38.4%',
    '非対称台形波・平坦部比 38.5%',
    '非対称台形波・平坦部比 38.6%',
    '非対称台形波・平坦部比 38.7%',
    '非対称台形波・平坦部比 38.8%',
    '非対称台形波・平坦部比 38.9%',
    '非対称台形波・平坦部比 39.0%',
    '非対称台形波・平坦部比 39.1%',
    '非対称台形波・平坦部比 39.2%',
    '非対称台形波・平坦部比 39.3%',
    '非対称台形波・平坦部比 39.4%',
    '非対称台形波・平坦部比 39.5%',
    '非対称台形波・平坦部比 39.6%',
    '非対称台形波・平坦部比 39.7%',
    '非対称台形波・平坦部比 39.8%',
    '非対称台形波・平坦部比 39.9%',
    '非対称台形波・平坦部比 40.0%',
    '非対称台形波・平坦部比 40.1%',
    '非対称台形波・平坦部比 40.2%',
    '非対称台形波・平坦部比 40.3%',
    '非対称台形波・平坦部比 40.4%',
    '非対称台形波・平坦部比 40.5%',
    '非対称台形波・平坦部比 40.6%',
    '非対称台形波・平坦部比 40.7%',
    '非対称台形波・平坦部比 40.8%',
    '非対称台形波・平坦部比 40.9%',
    '非対称台形波・平坦部比 41.0%',
    '非対称台形波・平坦部比 41.1%',
    '非対称台形波・平坦部比 41.2%',
    '非対称台形波・平坦部比 41.3%',
    '非対称台形波・平坦部比 41.4%',
    '非対称台形波・平坦部比 41.5%',
    '非対称台形波・平坦部比 41.6%',
    '非対称台形波・平坦部比 41.7%',
    '非対称台形波・平坦部比 41.8%',
    '非対称台形波・平坦部比 41.9%',
    '非対称台形波・平坦部比 42.0%',
    '非対称台形波・平坦部比 42.1%',
    '非対称台形波・平坦部比 42.2%',
    '非対称台形波・平坦部比 42.3%',
    '非対称台形波・平坦部比 42.4%',
    '非対称台形波・平坦部比 42.5%',
    '非対称台形波・平坦部比 42.6%',
    '非対称台形波・平坦部比 42.7%',
    '非対称台形波・平坦部比 42.8%',
    '非対称台形波・平坦部比 42.9%',
    '非対称台形波・平坦部比 43.0%',
    '非対称台形波・平坦部比 43.1%',
    '非対称台形波・平坦部比 43.2%',
    '非対称台形波・平坦部比 43.3%',
    '非対称台形波・平坦部比 43.4%',
    '非対称台形波・平坦部比 43.5%',
    '非対称台形波・平坦部比 43.6%',
    '非対称台形波・平坦部比 43.7%',
    '非対称台形波・平坦部比 43.8%',
    '非対称台形波・平坦部比 43.9%',
    '非対称台形波・平坦部比 44.0%',
    '非対称台形波・平坦部比 44.1%',
    '非対称台形波・平坦部比 44.2%',
    '非対称台形波・平坦部比 44.3%',
    '非対称台形波・平坦部比 44.4%',
    '非対称台形波・平坦部比 44.5%',
    '非対称台形波・平坦部比 44.6%',
    '非対称台形波・平坦部比 44.7%',
    '非対称台形波・平坦部比 44.8%',
    '非対称台形波・平坦部比 44.9%',
    '非対称台形波・平坦部比 45.0%',
    '非対称台形波・平坦部比 45.1%',
    '非対称台形波・平坦部比 45.2%',
    '非対称台形波・平坦部比 45.3%',
    '非対称台形波・平坦部比 45.4%',
    '非対称台形波・平坦部比 45.5%',
    '非対称台形波・平坦部比 45.6%',
    '非対称台形波・平坦部比 45.7%',
    '非対称台形波・平坦部比 45.8%',
    '非対称台形波・平坦部比 45.9%',
    '非対称台形波・平坦部比 46.0%',
    '非対称台形波・平坦部比 46.1%',
    '非対称台形波・平坦部比 46.2%',
    '非対称台形波・平坦部比 46.3%',
    '非対称台形波・平坦部比 46.4%',
    '非対称台形波・平坦部比 46.5%',
    '非対称台形波・平坦部比 46.6%',
    '非対称台形波・平坦部比 46.7%',
    '非対称台形波・平坦部比 46.8%',
    '非対称台形波・平坦部比 46.9%',
    '非対称台形波・平坦部比 47.0%',
    '非対称台形波・平坦部比 47.1%',
    '非対称台形波・平坦部比 47.2%',
    '非対称台形波・平坦部比 47.3%',
    '非対称台形波・平坦部比 47.4%',
    '非対称台形波・平坦部比 47.5%',
    '非対称台形波・平坦部比 47.6%',
    '非対称台形波・平坦部比 47.7%',
    '非対称台形波・平坦部比 47.8%',
    '非対称台形波・平坦部比 47.9%',
    '非対称台形波・平坦部比 48.0%',
    '非対称台形波・平坦部比 48.1%',
    '非対称台形波・平坦部比 48.2%',
    '非対称台形波・平坦部比 48.3%',
    '非対称台形波・平坦部比 48.4%',
    '非対称台形波・平坦部比 48.5%',
    '非対称台形波・平坦部比 48.6%',
    '非対称台形波・平坦部比 48.7%',
    '非対称台形波・平坦部比 48.8%',
    '非対称台形波・平坦部比 48.9%',
    '非対称台形波・平坦部比 49.0%',
    'ガウスパルス列・標準偏差/周期 0.1%',
    'ガウスパルス列・標準偏差/周期 0.2%',
    'ガウスパルス列・標準偏差/周期 0.3%',
    'ガウスパルス列・標準偏差/周期 0.4%',
    'ガウスパルス列・標準偏差/周期 0.5%',
    'ガウスパルス列・標準偏差/周期 0.6%',
    'ガウスパルス列・標準偏差/周期 0.7%',
    'ガウスパルス列・標準偏差/周期 0.8%',
    'ガウスパルス列・標準偏差/周期 0.9%',
    'ガウスパルス列・標準偏差/周期 1.0%',
    'ガウスパルス列・標準偏差/周期 1.1%',
    'ガウスパルス列・標準偏差/周期 1.2%',
    'ガウスパルス列・標準偏差/周期 1.3%',
    'ガウスパルス列・標準偏差/周期 1.4%',
    'ガウスパルス列・標準偏差/周期 1.5%',
    'ガウスパルス列・標準偏差/周期 1.6%',
    'ガウスパルス列・標準偏差/周期 1.7%',
    'ガウスパルス列・標準偏差/周期 1.8%',
    'ガウスパルス列・標準偏差/周期 1.9%',
    'ガウスパルス列・標準偏差/周期 2.0%',
    'ガウスパルス列・標準偏差/周期 2.1%',
    'ガウスパルス列・標準偏差/周期 2.2%',
    'ガウスパルス列・標準偏差/周期 2.3%',
    'ガウスパルス列・標準偏差/周期 2.4%',
    'ガウスパルス列・標準偏差/周期 2.5%',
    'ガウスパルス列・標準偏差/周期 2.6%',
    'ガウスパルス列・標準偏差/周期 2.7%',
    'ガウスパルス列・標準偏差/周期 2.8%',
    'ガウスパルス列・標準偏差/周期 2.9%',
    'ガウスパルス列・標準偏差/周期 3.0%',
    'ガウスパルス列・標準偏差/周期 3.1%',
    'ガウスパルス列・標準偏差/周期 3.2%',
    'ガウスパルス列・標準偏差/周期 3.3%',
    'ガウスパルス列・標準偏差/周期 3.4%',
    'ガウスパルス列・標準偏差/周期 3.5%',
    'ガウスパルス列・標準偏差/周期 3.6%',
    'ガウスパルス列・標準偏差/周期 3.7%',
    'ガウスパルス列・標準偏差/周期 3.8%',
    'ガウスパルス列・標準偏差/周期 3.9%',
    'ガウスパルス列・標準偏差/周期 4.0%',
    'ガウスパルス列・標準偏差/周期 4.1%',
    'ガウスパルス列・標準偏差/周期 4.2%',
    'ガウスパルス列・標準偏差/周期 4.3%',
    'ガウスパルス列・標準偏差/周期 4.4%',
    'ガウスパルス列・標準偏差/周期 4.5%',
    'ガウスパルス列・標準偏差/周期 4.6%',
    'ガウスパルス列・標準偏差/周期 4.7%',
    'ガウスパルス列・標準偏差/周期 4.8%',
    'ガウスパルス列・標準偏差/周期 4.9%',
    'ガウスパルス列・標準偏差/周期 5.0%',
    'ガウスパルス列・標準偏差/周期 5.1%',
    'ガウスパルス列・標準偏差/周期 5.2%',
    'ガウスパルス列・標準偏差/周期 5.3%',
    'ガウスパルス列・標準偏差/周期 5.4%',
    'ガウスパルス列・標準偏差/周期 5.5%',
    'ガウスパルス列・標準偏差/周期 5.6%',
    'ガウスパルス列・標準偏差/周期 5.7%',
    'ガウスパルス列・標準偏差/周期 5.8%',
    'ガウスパルス列・標準偏差/周期 5.9%',
    'ガウスパルス列・標準偏差/周期 6.0%',
    'ガウスパルス列・標準偏差/周期 6.1%',
    'ガウスパルス列・標準偏差/周期 6.2%',
    'ガウスパルス列・標準偏差/周期 6.3%',
    'ガウスパルス列・標準偏差/周期 6.4%',
    'ガウスパルス列・標準偏差/周期 6.5%',
    'ガウスパルス列・標準偏差/周期 6.6%',
    'ガウスパルス列・標準偏差/周期 6.7%',
    'ガウスパルス列・標準偏差/周期 6.8%',
    'ガウスパルス列・標準偏差/周期 6.9%',
    'ガウスパルス列・標準偏差/周期 7.0%',
    'ガウスパルス列・標準偏差/周期 7.1%',
    'ガウスパルス列・標準偏差/周期 7.2%',
    'ガウスパルス列・標準偏差/周期 7.3%',
    'ガウスパルス列・標準偏差/周期 7.4%',
    'ガウスパルス列・標準偏差/周期 7.5%',
    'ガウスパルス列・標準偏差/周期 7.6%',
    'ガウスパルス列・標準偏差/周期 7.7%',
    'ガウスパルス列・標準偏差/周期 7.8%',
    'ガウスパルス列・標準偏差/周期 7.9%',
    'ガウスパルス列・標準偏差/周期 8.0%',
    'ガウスパルス列・標準偏差/周期 8.1%',
    'ガウスパルス列・標準偏差/周期 8.2%',
    'ガウスパルス列・標準偏差/周期 8.3%',
    'ガウスパルス列・標準偏差/周期 8.4%',
    'ガウスパルス列・標準偏差/周期 8.5%',
    'ガウスパルス列・標準偏差/周期 8.6%',
    'ガウスパルス列・標準偏差/周期 8.7%',
    'ガウスパルス列・標準偏差/周期 8.8%',
    'ガウスパルス列・標準偏差/周期 8.9%',
    'ガウスパルス列・標準偏差/周期 9.0%',
    'ガウスパルス列・標準偏差/周期 9.1%',
    'ガウスパルス列・標準偏差/周期 9.2%',
    'ガウスパルス列・標準偏差/周期 9.3%',
    'ガウスパルス列・標準偏差/周期 9.4%',
    'ガウスパルス列・標準偏差/周期 9.5%',
    'ガウスパルス列・標準偏差/周期 9.6%',
    'ガウスパルス列・標準偏差/周期 9.7%',
    'ガウスパルス列・標準偏差/周期 9.8%',
    'ガウスパルス列・標準偏差/周期 9.9%',
    'ガウスパルス列・標準偏差/周期 10.0%',
    'ガウスパルス列・標準偏差/周期 10.1%',
    'ガウスパルス列・標準偏差/周期 10.2%',
    'ガウスパルス列・標準偏差/周期 10.3%',
    'ガウスパルス列・標準偏差/周期 10.4%',
    'ガウスパルス列・標準偏差/周期 10.5%',
    'ガウスパルス列・標準偏差/周期 10.6%',
    'ガウスパルス列・標準偏差/周期 10.7%',
    'ガウスパルス列・標準偏差/周期 10.8%',
    'ガウスパルス列・標準偏差/周期 10.9%',
    'ガウスパルス列・標準偏差/周期 11.0%',
    'ガウスパルス列・標準偏差/周期 11.1%',
    'ガウスパルス列・標準偏差/周期 11.2%',
    'ガウスパルス列・標準偏差/周期 11.3%',
    'ガウスパルス列・標準偏差/周期 11.4%',
    'ガウスパルス列・標準偏差/周期 11.5%',
    'ガウスパルス列・標準偏差/周期 11.6%',
    'ガウスパルス列・標準偏差/周期 11.7%',
    'ガウスパルス列・標準偏差/周期 11.8%',
    'ガウスパルス列・標準偏差/周期 11.9%',
    'ガウスパルス列・標準偏差/周期 12.0%',
    'ガウスパルス列・標準偏差/周期 12.1%',
    'ガウスパルス列・標準偏差/周期 12.2%',
    'ガウスパルス列・標準偏差/周期 12.3%',
    'ガウスパルス列・標準偏差/周期 12.4%',
    'ガウスパルス列・標準偏差/周期 12.5%',
    'ガウスパルス列・標準偏差/周期 12.6%',
    'ガウスパルス列・標準偏差/周期 12.7%',
    'ガウスパルス列・標準偏差/周期 12.8%',
    'ガウスパルス列・標準偏差/周期 12.9%',
    'ガウスパルス列・標準偏差/周期 13.0%',
    'ガウスパルス列・標準偏差/周期 13.1%',
    'ガウスパルス列・標準偏差/周期 13.2%',
    'ガウスパルス列・標準偏差/周期 13.3%',
    'ガウスパルス列・標準偏差/周期 13.4%',
    'ガウスパルス列・標準偏差/周期 13.5%',
    'ガウスパルス列・標準偏差/周期 13.6%',
    'ガウスパルス列・標準偏差/周期 13.7%',
    'ガウスパルス列・標準偏差/周期 13.8%',
    'ガウスパルス列・標準偏差/周期 13.9%',
    'ガウスパルス列・標準偏差/周期 14.0%',
    'ガウスパルス列・標準偏差/周期 14.1%',
    'ガウスパルス列・標準偏差/周期 14.2%',
    'ガウスパルス列・標準偏差/周期 14.3%',
    'ガウスパルス列・標準偏差/周期 14.4%',
    'ガウスパルス列・標準偏差/周期 14.5%',
    'ガウスパルス列・標準偏差/周期 14.6%',
    'ガウスパルス列・標準偏差/周期 14.7%',
    'ガウスパルス列・標準偏差/周期 14.8%',
    'ガウスパルス列・標準偏差/周期 14.9%',
    'ガウスパルス列・標準偏差/周期 15.0%',
    'ガウスパルス列・標準偏差/周期 15.1%',
    'ガウスパルス列・標準偏差/周期 15.2%',
    'ガウスパルス列・標準偏差/周期 15.3%',
    'ガウスパルス列・標準偏差/周期 15.4%',
    'ガウスパルス列・標準偏差/周期 15.5%',
    'ガウスパルス列・標準偏差/周期 15.6%',
    'ガウスパルス列・標準偏差/周期 15.7%',
    'ガウスパルス列・標準偏差/周期 15.8%',
    'ガウスパルス列・標準偏差/周期 15.9%',
    'ガウスパルス列・標準偏差/周期 16.0%',
    'ガウスパルス列・標準偏差/周期 16.1%',
    'ガウスパルス列・標準偏差/周期 16.2%',
    'ガウスパルス列・標準偏差/周期 16.3%',
    'ガウスパルス列・標準偏差/周期 16.4%',
    'ガウスパルス列・標準偏差/周期 16.5%',
    'ガウスパルス列・標準偏差/周期 16.6%',
    'ガウスパルス列・標準偏差/周期 16.7%',
    'ガウスパルス列・標準偏差/周期 16.8%',
    'ガウスパルス列・標準偏差/周期 16.9%',
    'ガウスパルス列・標準偏差/周期 17.0%',
    'ガウスパルス列・標準偏差/周期 17.1%',
    'ガウスパルス列・標準偏差/周期 17.2%',
    'ガウスパルス列・標準偏差/周期 17.3%',
    'ガウスパルス列・標準偏差/周期 17.4%',
    'ガウスパルス列・標準偏差/周期 17.5%',
    'ガウスパルス列・標準偏差/周期 17.6%',
    'ガウスパルス列・標準偏差/周期 17.7%',
    'ガウスパルス列・標準偏差/周期 17.8%',
    'ガウスパルス列・標準偏差/周期 17.9%',
    'ガウスパルス列・標準偏差/周期 18.0%',
    'ガウスパルス列・標準偏差/周期 18.1%',
    'ガウスパルス列・標準偏差/周期 18.2%',
    'ガウスパルス列・標準偏差/周期 18.3%',
    'ガウスパルス列・標準偏差/周期 18.4%',
    'ガウスパルス列・標準偏差/周期 18.5%',
    'ガウスパルス列・標準偏差/周期 18.6%',
    'ガウスパルス列・標準偏差/周期 18.7%',
    'ガウスパルス列・標準偏差/周期 18.8%',
    'ガウスパルス列・標準偏差/周期 18.9%',
    'ガウスパルス列・標準偏差/周期 19.0%',
    'ガウスパルス列・標準偏差/周期 19.1%',
    'ガウスパルス列・標準偏差/周期 19.2%',
    'ガウスパルス列・標準偏差/周期 19.3%',
    'ガウスパルス列・標準偏差/周期 19.4%',
    'ガウスパルス列・標準偏差/周期 19.5%',
    'ガウスパルス列・標準偏差/周期 19.6%',
    'ガウスパルス列・標準偏差/周期 19.7%',
    'ガウスパルス列・標準偏差/周期 19.8%',
    'ガウスパルス列・標準偏差/周期 19.9%',
    'ガウスパルス列・標準偏差/周期 20.0%',
    'ガウスパルス列・標準偏差/周期 20.1%',
    'ガウスパルス列・標準偏差/周期 20.2%',
    'ガウスパルス列・標準偏差/周期 20.3%',
    'ガウスパルス列・標準偏差/周期 20.4%',
    'ガウスパルス列・標準偏差/周期 20.5%',
    'ガウスパルス列・標準偏差/周期 20.6%',
    'ガウスパルス列・標準偏差/周期 20.7%',
    'ガウスパルス列・標準偏差/周期 20.8%',
    'ガウスパルス列・標準偏差/周期 20.9%',
    'ガウスパルス列・標準偏差/周期 21.0%',
    'ガウスパルス列・標準偏差/周期 21.1%',
    'ガウスパルス列・標準偏差/周期 21.2%',
    'ガウスパルス列・標準偏差/周期 21.3%',
    'ガウスパルス列・標準偏差/周期 21.4%',
    'ガウスパルス列・標準偏差/周期 21.5%',
    'ガウスパルス列・標準偏差/周期 21.6%',
    'ガウスパルス列・標準偏差/周期 21.7%',
    'ガウスパルス列・標準偏差/周期 21.8%',
    'ガウスパルス列・標準偏差/周期 21.9%',
    'ガウスパルス列・標準偏差/周期 22.0%',
    'ガウスパルス列・標準偏差/周期 22.1%',
    'ガウスパルス列・標準偏差/周期 22.2%',
    'ガウスパルス列・標準偏差/周期 22.3%',
    'ガウスパルス列・標準偏差/周期 22.4%',
    'ガウスパルス列・標準偏差/周期 22.5%',
    'ガウスパルス列・標準偏差/周期 22.6%',
    'ガウスパルス列・標準偏差/周期 22.7%',
    'ガウスパルス列・標準偏差/周期 22.8%',
    'ガウスパルス列・標準偏差/周期 22.9%',
    'ガウスパルス列・標準偏差/周期 23.0%',
    'ガウスパルス列・標準偏差/周期 23.1%',
    'ガウスパルス列・標準偏差/周期 23.2%',
    'ガウスパルス列・標準偏差/周期 23.3%',
    'ガウスパルス列・標準偏差/周期 23.4%',
    'ガウスパルス列・標準偏差/周期 23.5%',
    'ガウスパルス列・標準偏差/周期 23.6%',
    'ガウスパルス列・標準偏差/周期 23.7%',
    'ガウスパルス列・標準偏差/周期 23.8%',
    'ガウスパルス列・標準偏差/周期 23.9%',
    'ガウスパルス列・標準偏差/周期 24.0%',
    'ガウスパルス列・標準偏差/周期 24.1%',
    'ガウスパルス列・標準偏差/周期 24.2%',
    'ガウスパルス列・標準偏差/周期 24.3%',
    'ガウスパルス列・標準偏差/周期 24.4%',
    'ガウスパルス列・標準偏差/周期 24.5%',
    'ガウスパルス列・標準偏差/周期 24.6%',
    'ガウスパルス列・標準偏差/周期 24.7%',
    'ガウスパルス列・標準偏差/周期 24.8%',
    'ガウスパルス列・標準偏差/周期 24.9%',
    'ガウスパルス列・標準偏差/周期 25.0%',
    'ガウスパルス列・標準偏差/周期 25.1%',
    'ガウスパルス列・標準偏差/周期 25.2%',
    'ガウスパルス列・標準偏差/周期 25.3%',
    'ガウスパルス列・標準偏差/周期 25.4%',
    'ガウスパルス列・標準偏差/周期 25.5%',
    'ガウスパルス列・標準偏差/周期 25.6%',
    'ガウスパルス列・標準偏差/周期 25.7%',
    'ガウスパルス列・標準偏差/周期 25.8%',
    'ガウスパルス列・標準偏差/周期 25.9%',
    'ガウスパルス列・標準偏差/周期 26.0%',
    'ガウスパルス列・標準偏差/周期 26.1%',
    'ガウスパルス列・標準偏差/周期 26.2%',
    'ガウスパルス列・標準偏差/周期 26.3%',
    'ガウスパルス列・標準偏差/周期 26.4%',
    'ガウスパルス列・標準偏差/周期 26.5%',
    'ガウスパルス列・標準偏差/周期 26.6%',
    'ガウスパルス列・標準偏差/周期 26.7%',
    'ガウスパルス列・標準偏差/周期 26.8%',
    'ガウスパルス列・標準偏差/周期 26.9%',
    'ガウスパルス列・標準偏差/周期 27.0%',
    'ガウスパルス列・標準偏差/周期 27.1%',
    'ガウスパルス列・標準偏差/周期 27.2%',
    'ガウスパルス列・標準偏差/周期 27.3%',
    'ガウスパルス列・標準偏差/周期 27.4%',
    'ガウスパルス列・標準偏差/周期 27.5%',
    'ガウスパルス列・標準偏差/周期 27.6%',
    'ガウスパルス列・標準偏差/周期 27.7%',
    'ガウスパルス列・標準偏差/周期 27.8%',
    'ガウスパルス列・標準偏差/周期 27.9%',
    'ガウスパルス列・標準偏差/周期 28.0%',
    'ガウスパルス列・標準偏差/周期 28.1%',
    'ガウスパルス列・標準偏差/周期 28.2%',
    'ガウスパルス列・標準偏差/周期 28.3%',
    'ガウスパルス列・標準偏差/周期 28.4%',
    'ガウスパルス列・標準偏差/周期 28.5%',
    'ガウスパルス列・標準偏差/周期 28.6%',
    'ガウスパルス列・標準偏差/周期 28.7%',
    'ガウスパルス列・標準偏差/周期 28.8%',
    'ガウスパルス列・標準偏差/周期 28.9%',
    'ガウスパルス列・標準偏差/周期 29.0%',
    'ガウスパルス列・標準偏差/周期 29.1%',
    'ガウスパルス列・標準偏差/周期 29.2%',
    'ガウスパルス列・標準偏差/周期 29.3%',
    'ガウスパルス列・標準偏差/周期 29.4%',
    'ガウスパルス列・標準偏差/周期 29.5%',
    'ガウスパルス列・標準偏差/周期 29.6%',
    'ガウスパルス列・標準偏差/周期 29.7%',
    'ガウスパルス列・標準偏差/周期 29.8%',
    'ガウスパルス列・標準偏差/周期 29.9%',
    'ガウスパルス列・標準偏差/周期 30.0%',
    'ガウスパルス列・標準偏差/周期 30.1%',
    'ガウスパルス列・標準偏差/周期 30.2%',
    'ガウスパルス列・標準偏差/周期 30.3%',
    'ガウスパルス列・標準偏差/周期 30.4%',
    'ガウスパルス列・標準偏差/周期 30.5%',
    'ガウスパルス列・標準偏差/周期 30.6%',
    'ガウスパルス列・標準偏差/周期 30.7%',
    'ガウスパルス列・標準偏差/周期 30.8%',
    'ガウスパルス列・標準偏差/周期 30.9%',
    'ガウスパルス列・標準偏差/周期 31.0%',
    'ガウスパルス列・標準偏差/周期 31.1%',
    'ガウスパルス列・標準偏差/周期 31.2%',
    'ガウスパルス列・標準偏差/周期 31.3%',
    'ガウスパルス列・標準偏差/周期 31.4%',
    'ガウスパルス列・標準偏差/周期 31.5%',
    'ガウスパルス列・標準偏差/周期 31.6%',
    'ガウスパルス列・標準偏差/周期 31.7%',
    'ガウスパルス列・標準偏差/周期 31.8%',
    'ガウスパルス列・標準偏差/周期 31.9%',
    'ガウスパルス列・標準偏差/周期 32.0%',
    'ガウスパルス列・標準偏差/周期 32.1%',
    'ガウスパルス列・標準偏差/周期 32.2%',
    'ガウスパルス列・標準偏差/周期 32.3%',
    'ガウスパルス列・標準偏差/周期 32.4%',
    'ガウスパルス列・標準偏差/周期 32.5%',
    'ガウスパルス列・標準偏差/周期 32.6%',
    'ガウスパルス列・標準偏差/周期 32.7%',
    'ガウスパルス列・標準偏差/周期 32.8%',
    'ガウスパルス列・標準偏差/周期 32.9%',
    'ガウスパルス列・標準偏差/周期 33.0%',
    'ガウスパルス列・標準偏差/周期 33.1%',
    'ガウスパルス列・標準偏差/周期 33.2%',
    'ガウスパルス列・標準偏差/周期 33.3%',
    'ガウスパルス列・標準偏差/周期 33.4%',
    'ガウスパルス列・標準偏差/周期 33.5%',
    'ガウスパルス列・標準偏差/周期 33.6%',
    'ガウスパルス列・標準偏差/周期 33.7%',
    'ガウスパルス列・標準偏差/周期 33.8%',
    'ガウスパルス列・標準偏差/周期 33.9%',
    'ガウスパルス列・標準偏差/周期 34.0%',
    'ガウスパルス列・標準偏差/周期 34.1%',
    'ガウスパルス列・標準偏差/周期 34.2%',
    'ガウスパルス列・標準偏差/周期 34.3%',
    'ガウスパルス列・標準偏差/周期 34.4%',
    'ガウスパルス列・標準偏差/周期 34.5%',
    'ガウスパルス列・標準偏差/周期 34.6%',
    'ガウスパルス列・標準偏差/周期 34.7%',
    'ガウスパルス列・標準偏差/周期 34.8%',
    'ガウスパルス列・標準偏差/周期 34.9%',
    'ガウスパルス列・標準偏差/周期 35.0%',
    'ガウスパルス列・標準偏差/周期 35.1%',
    'ガウスパルス列・標準偏差/周期 35.2%',
    'ガウスパルス列・標準偏差/周期 35.3%',
    'ガウスパルス列・標準偏差/周期 35.4%',
    'ガウスパルス列・標準偏差/周期 35.5%',
    'ガウスパルス列・標準偏差/周期 35.6%',
    'ガウスパルス列・標準偏差/周期 35.7%',
    'ガウスパルス列・標準偏差/周期 35.8%',
    'ガウスパルス列・標準偏差/周期 35.9%',
    'ガウスパルス列・標準偏差/周期 36.0%',
    'ガウスパルス列・標準偏差/周期 36.1%',
    'ガウスパルス列・標準偏差/周期 36.2%',
    'ガウスパルス列・標準偏差/周期 36.3%',
    'ガウスパルス列・標準偏差/周期 36.4%',
    'ガウスパルス列・標準偏差/周期 36.5%',
    'ガウスパルス列・標準偏差/周期 36.6%',
    'ガウスパルス列・標準偏差/周期 36.7%',
    'ガウスパルス列・標準偏差/周期 36.8%',
    'ガウスパルス列・標準偏差/周期 36.9%',
    'ガウスパルス列・標準偏差/周期 37.0%',
    'ガウスパルス列・標準偏差/周期 37.1%',
    'ガウスパルス列・標準偏差/周期 37.2%',
    'ガウスパルス列・標準偏差/周期 37.3%',
    'ガウスパルス列・標準偏差/周期 37.4%',
    'ガウスパルス列・標準偏差/周期 37.5%',
    'ガウスパルス列・標準偏差/周期 37.6%',
    'ガウスパルス列・標準偏差/周期 37.7%',
    'ガウスパルス列・標準偏差/周期 37.8%',
    'ガウスパルス列・標準偏差/周期 37.9%',
    'ガウスパルス列・標準偏差/周期 38.0%',
    'ガウスパルス列・標準偏差/周期 38.1%',
    'ガウスパルス列・標準偏差/周期 38.2%',
    'ガウスパルス列・標準偏差/周期 38.3%',
    'ガウスパルス列・標準偏差/周期 38.4%',
    'ガウスパルス列・標準偏差/周期 38.5%',
    'ガウスパルス列・標準偏差/周期 38.6%',
    'ガウスパルス列・標準偏差/周期 38.7%',
    'ガウスパルス列・標準偏差/周期 38.8%',
    'ガウスパルス列・標準偏差/周期 38.9%',
    'ガウスパルス列・標準偏差/周期 39.0%',
    'ガウスパルス列・標準偏差/周期 39.1%',
    'ガウスパルス列・標準偏差/周期 39.2%',
    'ガウスパルス列・標準偏差/周期 39.3%',
    'ガウスパルス列・標準偏差/周期 39.4%',
    'ガウスパルス列・標準偏差/周期 39.5%',
    'ガウスパルス列・標準偏差/周期 39.6%',
    'ガウスパルス列・標準偏差/周期 39.7%',
    'ガウスパルス列・標準偏差/周期 39.8%',
    'ガウスパルス列・標準偏差/周期 39.9%',
    'ガウスパルス列・標準偏差/周期 40.0%',
    'ガウスパルス列・標準偏差/周期 40.1%',
    'ガウスパルス列・標準偏差/周期 40.2%',
    'ガウスパルス列・標準偏差/周期 40.3%',
    'ガウスパルス列・標準偏差/周期 40.4%',
    'ガウスパルス列・標準偏差/周期 40.5%',
    'ガウスパルス列・標準偏差/周期 40.6%',
    'ガウスパルス列・標準偏差/周期 40.7%',
    'ガウスパルス列・標準偏差/周期 40.8%',
    'ガウスパルス列・標準偏差/周期 40.9%',
    'ガウスパルス列・標準偏差/周期 41.0%',
    'ガウスパルス列・標準偏差/周期 41.1%',
    'ガウスパルス列・標準偏差/周期 41.2%',
    'ガウスパルス列・標準偏差/周期 41.3%',
    'ガウスパルス列・標準偏差/周期 41.4%',
    'ガウスパルス列・標準偏差/周期 41.5%',
    'ガウスパルス列・標準偏差/周期 41.6%',
    'ガウスパルス列・標準偏差/周期 41.7%',
    'ガウスパルス列・標準偏差/周期 41.8%',
    'ガウスパルス列・標準偏差/周期 41.9%',
    'ガウスパルス列・標準偏差/周期 42.0%',
    'ガウスパルス列・標準偏差/周期 42.1%',
    'ガウスパルス列・標準偏差/周期 42.2%',
    'ガウスパルス列・標準偏差/周期 42.3%',
    'ガウスパルス列・標準偏差/周期 42.4%',
    'ガウスパルス列・標準偏差/周期 42.5%',
    'ガウスパルス列・標準偏差/周期 42.6%',
    'ガウスパルス列・標準偏差/周期 42.7%',
    'ガウスパルス列・標準偏差/周期 42.8%',
    'ガウスパルス列・標準偏差/周期 42.9%',
    'ガウスパルス列・標準偏差/周期 43.0%',
    'ガウスパルス列・標準偏差/周期 43.1%',
    'ガウスパルス列・標準偏差/周期 43.2%',
    'ガウスパルス列・標準偏差/周期 43.3%',
    'ガウスパルス列・標準偏差/周期 43.4%',
    'ガウスパルス列・標準偏差/周期 43.5%',
    'ガウスパルス列・標準偏差/周期 43.6%',
    'ガウスパルス列・標準偏差/周期 43.7%',
    'ガウスパルス列・標準偏差/周期 43.8%',
    'ガウスパルス列・標準偏差/周期 43.9%',
    'ガウスパルス列・標準偏差/周期 44.0%',
    'ガウスパルス列・標準偏差/周期 44.1%',
    'ガウスパルス列・標準偏差/周期 44.2%',
    'ガウスパルス列・標準偏差/周期 44.3%',
    'ガウスパルス列・標準偏差/周期 44.4%',
    'ガウスパルス列・標準偏差/周期 44.5%',
    'ガウスパルス列・標準偏差/周期 44.6%',
    'ガウスパルス列・標準偏差/周期 44.7%',
    'ガウスパルス列・標準偏差/周期 44.8%',
    'ガウスパルス列・標準偏差/周期 44.9%',
    'ガウスパルス列・標準偏差/周期 45.0%',
    'ガウスパルス列・標準偏差/周期 45.1%',
    'ガウスパルス列・標準偏差/周期 45.2%',
    'ガウスパルス列・標準偏差/周期 45.3%',
    'ガウスパルス列・標準偏差/周期 45.4%',
    'ガウスパルス列・標準偏差/周期 45.5%',
    'ガウスパルス列・標準偏差/周期 45.6%',
    'ガウスパルス列・標準偏差/周期 45.7%',
    'ガウスパルス列・標準偏差/周期 45.8%',
    'ガウスパルス列・標準偏差/周期 45.9%',
    'ガウスパルス列・標準偏差/周期 46.0%',
    'ガウスパルス列・標準偏差/周期 46.1%',
    'ガウスパルス列・標準偏差/周期 46.2%',
    'ガウスパルス列・標準偏差/周期 46.3%',
    'ガウスパルス列・標準偏差/周期 46.4%',
    'ガウスパルス列・標準偏差/周期 46.5%',
    'ガウスパルス列・標準偏差/周期 46.6%',
    'ガウスパルス列・標準偏差/周期 46.7%',
    'ガウスパルス列・標準偏差/周期 46.8%',
    'ガウスパルス列・標準偏差/周期 46.9%',
    'ガウスパルス列・標準偏差/周期 47.0%',
    'ガウスパルス列・標準偏差/周期 47.1%',
    'ガウスパルス列・標準偏差/周期 47.2%',
    'ガウスパルス列・標準偏差/周期 47.3%',
    'ガウスパルス列・標準偏差/周期 47.4%',
    'ガウスパルス列・標準偏差/周期 47.5%',
    'ガウスパルス列・標準偏差/周期 47.6%',
    'ガウスパルス列・標準偏差/周期 47.7%',
    'ガウスパルス列・標準偏差/周期 47.8%',
    'ガウスパルス列・標準偏差/周期 47.9%',
    'ガウスパルス列・標準偏差/周期 48.0%',
    'ガウスパルス列・標準偏差/周期 48.1%',
    'ガウスパルス列・標準偏差/周期 48.2%',
    'ガウスパルス列・標準偏差/周期 48.3%',
    'ガウスパルス列・標準偏差/周期 48.4%',
    'ガウスパルス列・標準偏差/周期 48.5%',
    'ガウスパルス列・標準偏差/周期 48.6%',
    'ガウスパルス列・標準偏差/周期 48.7%',
    'ガウスパルス列・標準偏差/周期 48.8%',
    'ガウスパルス列・標準偏差/周期 48.9%',
    'ガウスパルス列・標準偏差/周期 49.0%',
    'ローレンツパルス列・半値半幅/周期 0.1%',
    'ローレンツパルス列・半値半幅/周期 0.2%',
    'ローレンツパルス列・半値半幅/周期 0.3%',
    'ローレンツパルス列・半値半幅/周期 0.4%',
    'ローレンツパルス列・半値半幅/周期 0.5%',
    'ローレンツパルス列・半値半幅/周期 0.6%',
    'ローレンツパルス列・半値半幅/周期 0.7%',
    'ローレンツパルス列・半値半幅/周期 0.8%',
    'ローレンツパルス列・半値半幅/周期 0.9%',
    'ローレンツパルス列・半値半幅/周期 1.0%',
    'ローレンツパルス列・半値半幅/周期 1.1%',
    'ローレンツパルス列・半値半幅/周期 1.2%',
    'ローレンツパルス列・半値半幅/周期 1.3%',
    'ローレンツパルス列・半値半幅/周期 1.4%',
    'ローレンツパルス列・半値半幅/周期 1.5%',
    'ローレンツパルス列・半値半幅/周期 1.6%',
    'ローレンツパルス列・半値半幅/周期 1.7%',
    'ローレンツパルス列・半値半幅/周期 1.8%',
    'ローレンツパルス列・半値半幅/周期 1.9%',
    'ローレンツパルス列・半値半幅/周期 2.0%',
    'ローレンツパルス列・半値半幅/周期 2.1%',
    'ローレンツパルス列・半値半幅/周期 2.2%',
    'ローレンツパルス列・半値半幅/周期 2.3%',
    'ローレンツパルス列・半値半幅/周期 2.4%',
    'ローレンツパルス列・半値半幅/周期 2.5%',
    'ローレンツパルス列・半値半幅/周期 2.6%',
    'ローレンツパルス列・半値半幅/周期 2.7%',
    'ローレンツパルス列・半値半幅/周期 2.8%',
    'ローレンツパルス列・半値半幅/周期 2.9%',
    'ローレンツパルス列・半値半幅/周期 3.0%',
    'ローレンツパルス列・半値半幅/周期 3.1%',
    'ローレンツパルス列・半値半幅/周期 3.2%',
    'ローレンツパルス列・半値半幅/周期 3.3%',
    'ローレンツパルス列・半値半幅/周期 3.4%',
    'ローレンツパルス列・半値半幅/周期 3.5%',
    'ローレンツパルス列・半値半幅/周期 3.6%',
    'ローレンツパルス列・半値半幅/周期 3.7%',
    'ローレンツパルス列・半値半幅/周期 3.8%',
    'ローレンツパルス列・半値半幅/周期 3.9%',
    'ローレンツパルス列・半値半幅/周期 4.0%',
    'ローレンツパルス列・半値半幅/周期 4.1%',
    'ローレンツパルス列・半値半幅/周期 4.2%',
    'ローレンツパルス列・半値半幅/周期 4.3%',
    'ローレンツパルス列・半値半幅/周期 4.4%',
    'ローレンツパルス列・半値半幅/周期 4.5%',
    'ローレンツパルス列・半値半幅/周期 4.6%',
    'ローレンツパルス列・半値半幅/周期 4.7%',
    'ローレンツパルス列・半値半幅/周期 4.8%',
    'ローレンツパルス列・半値半幅/周期 4.9%',
    'ローレンツパルス列・半値半幅/周期 5.0%',
    'ローレンツパルス列・半値半幅/周期 5.1%',
    'ローレンツパルス列・半値半幅/周期 5.2%',
    'ローレンツパルス列・半値半幅/周期 5.3%',
    'ローレンツパルス列・半値半幅/周期 5.4%',
    'ローレンツパルス列・半値半幅/周期 5.5%',
    'ローレンツパルス列・半値半幅/周期 5.6%',
    'ローレンツパルス列・半値半幅/周期 5.7%',
    'ローレンツパルス列・半値半幅/周期 5.8%',
    'ローレンツパルス列・半値半幅/周期 5.9%',
    'ローレンツパルス列・半値半幅/周期 6.0%',
    'ローレンツパルス列・半値半幅/周期 6.1%',
    'ローレンツパルス列・半値半幅/周期 6.2%',
    'ローレンツパルス列・半値半幅/周期 6.3%',
    'ローレンツパルス列・半値半幅/周期 6.4%',
    'ローレンツパルス列・半値半幅/周期 6.5%',
    'ローレンツパルス列・半値半幅/周期 6.6%',
    'ローレンツパルス列・半値半幅/周期 6.7%',
    'ローレンツパルス列・半値半幅/周期 6.8%',
    'ローレンツパルス列・半値半幅/周期 6.9%',
    'ローレンツパルス列・半値半幅/周期 7.0%',
    'ローレンツパルス列・半値半幅/周期 7.1%',
    'ローレンツパルス列・半値半幅/周期 7.2%',
    'ローレンツパルス列・半値半幅/周期 7.3%',
    'ローレンツパルス列・半値半幅/周期 7.4%',
    'ローレンツパルス列・半値半幅/周期 7.5%',
    'ローレンツパルス列・半値半幅/周期 7.6%',
    'ローレンツパルス列・半値半幅/周期 7.7%',
    'ローレンツパルス列・半値半幅/周期 7.8%',
    'ローレンツパルス列・半値半幅/周期 7.9%',
    'ローレンツパルス列・半値半幅/周期 8.0%',
    'ローレンツパルス列・半値半幅/周期 8.1%',
    'ローレンツパルス列・半値半幅/周期 8.2%',
    'ローレンツパルス列・半値半幅/周期 8.3%',
    'ローレンツパルス列・半値半幅/周期 8.4%',
    'ローレンツパルス列・半値半幅/周期 8.5%',
    'ローレンツパルス列・半値半幅/周期 8.6%',
    'ローレンツパルス列・半値半幅/周期 8.7%',
    'ローレンツパルス列・半値半幅/周期 8.8%',
    'ローレンツパルス列・半値半幅/周期 8.9%',
    'ローレンツパルス列・半値半幅/周期 9.0%',
    'ローレンツパルス列・半値半幅/周期 9.1%',
    'ローレンツパルス列・半値半幅/周期 9.2%',
    'ローレンツパルス列・半値半幅/周期 9.3%',
    'ローレンツパルス列・半値半幅/周期 9.4%',
    'ローレンツパルス列・半値半幅/周期 9.5%',
    'ローレンツパルス列・半値半幅/周期 9.6%',
    'ローレンツパルス列・半値半幅/周期 9.7%',
    'ローレンツパルス列・半値半幅/周期 9.8%',
    'ローレンツパルス列・半値半幅/周期 9.9%',
    'ローレンツパルス列・半値半幅/周期 10.0%',
    'ローレンツパルス列・半値半幅/周期 10.1%',
    'ローレンツパルス列・半値半幅/周期 10.2%',
    'ローレンツパルス列・半値半幅/周期 10.3%',
    'ローレンツパルス列・半値半幅/周期 10.4%',
    'ローレンツパルス列・半値半幅/周期 10.5%',
    'ローレンツパルス列・半値半幅/周期 10.6%',
    'ローレンツパルス列・半値半幅/周期 10.7%',
    'ローレンツパルス列・半値半幅/周期 10.8%',
    'ローレンツパルス列・半値半幅/周期 10.9%',
    'ローレンツパルス列・半値半幅/周期 11.0%',
    'ローレンツパルス列・半値半幅/周期 11.1%',
    'ローレンツパルス列・半値半幅/周期 11.2%',
    'ローレンツパルス列・半値半幅/周期 11.3%',
    'ローレンツパルス列・半値半幅/周期 11.4%',
    'ローレンツパルス列・半値半幅/周期 11.5%',
    'ローレンツパルス列・半値半幅/周期 11.6%',
    'ローレンツパルス列・半値半幅/周期 11.7%',
    'ローレンツパルス列・半値半幅/周期 11.8%',
    'ローレンツパルス列・半値半幅/周期 11.9%',
    'ローレンツパルス列・半値半幅/周期 12.0%',
    'ローレンツパルス列・半値半幅/周期 12.1%',
    'ローレンツパルス列・半値半幅/周期 12.2%',
    'ローレンツパルス列・半値半幅/周期 12.3%',
    'ローレンツパルス列・半値半幅/周期 12.4%',
    'ローレンツパルス列・半値半幅/周期 12.5%',
    'ローレンツパルス列・半値半幅/周期 12.6%',
    'ローレンツパルス列・半値半幅/周期 12.7%',
    'ローレンツパルス列・半値半幅/周期 12.8%',
    'ローレンツパルス列・半値半幅/周期 12.9%',
    'ローレンツパルス列・半値半幅/周期 13.0%',
    'ローレンツパルス列・半値半幅/周期 13.1%',
    'ローレンツパルス列・半値半幅/周期 13.2%',
    'ローレンツパルス列・半値半幅/周期 13.3%',
    'ローレンツパルス列・半値半幅/周期 13.4%',
    'ローレンツパルス列・半値半幅/周期 13.5%',
    'ローレンツパルス列・半値半幅/周期 13.6%',
    'ローレンツパルス列・半値半幅/周期 13.7%',
    'ローレンツパルス列・半値半幅/周期 13.8%',
    'ローレンツパルス列・半値半幅/周期 13.9%',
    'ローレンツパルス列・半値半幅/周期 14.0%',
    'ローレンツパルス列・半値半幅/周期 14.1%',
    'ローレンツパルス列・半値半幅/周期 14.2%',
    'ローレンツパルス列・半値半幅/周期 14.3%',
    'ローレンツパルス列・半値半幅/周期 14.4%',
    'ローレンツパルス列・半値半幅/周期 14.5%',
    'ローレンツパルス列・半値半幅/周期 14.6%',
    'ローレンツパルス列・半値半幅/周期 14.7%',
    'ローレンツパルス列・半値半幅/周期 14.8%',
    'ローレンツパルス列・半値半幅/周期 14.9%',
    'ローレンツパルス列・半値半幅/周期 15.0%',
    'ローレンツパルス列・半値半幅/周期 15.1%',
    'ローレンツパルス列・半値半幅/周期 15.2%',
    'ローレンツパルス列・半値半幅/周期 15.3%',
    'ローレンツパルス列・半値半幅/周期 15.4%',
    'ローレンツパルス列・半値半幅/周期 15.5%',
    'ローレンツパルス列・半値半幅/周期 15.6%',
    'ローレンツパルス列・半値半幅/周期 15.7%',
    'ローレンツパルス列・半値半幅/周期 15.8%',
    'ローレンツパルス列・半値半幅/周期 15.9%',
    'ローレンツパルス列・半値半幅/周期 16.0%',
    'ローレンツパルス列・半値半幅/周期 16.1%',
    'ローレンツパルス列・半値半幅/周期 16.2%',
    'ローレンツパルス列・半値半幅/周期 16.3%',
    'ローレンツパルス列・半値半幅/周期 16.4%',
    'ローレンツパルス列・半値半幅/周期 16.5%',
    'ローレンツパルス列・半値半幅/周期 16.6%',
    'ローレンツパルス列・半値半幅/周期 16.7%',
    'ローレンツパルス列・半値半幅/周期 16.8%',
    'ローレンツパルス列・半値半幅/周期 16.9%',
    'ローレンツパルス列・半値半幅/周期 17.0%',
    'ローレンツパルス列・半値半幅/周期 17.1%',
    'ローレンツパルス列・半値半幅/周期 17.2%',
    'ローレンツパルス列・半値半幅/周期 17.3%',
    'ローレンツパルス列・半値半幅/周期 17.4%',
    'ローレンツパルス列・半値半幅/周期 17.5%',
    'ローレンツパルス列・半値半幅/周期 17.6%',
    'ローレンツパルス列・半値半幅/周期 17.7%',
    'ローレンツパルス列・半値半幅/周期 17.8%',
    'ローレンツパルス列・半値半幅/周期 17.9%',
    'ローレンツパルス列・半値半幅/周期 18.0%',
    'ローレンツパルス列・半値半幅/周期 18.1%',
    'ローレンツパルス列・半値半幅/周期 18.2%',
    'ローレンツパルス列・半値半幅/周期 18.3%',
    'ローレンツパルス列・半値半幅/周期 18.4%',
    'ローレンツパルス列・半値半幅/周期 18.5%',
    'ローレンツパルス列・半値半幅/周期 18.6%',
    'ローレンツパルス列・半値半幅/周期 18.7%',
    'ローレンツパルス列・半値半幅/周期 18.8%',
    'ローレンツパルス列・半値半幅/周期 18.9%',
    'ローレンツパルス列・半値半幅/周期 19.0%',
    'ローレンツパルス列・半値半幅/周期 19.1%',
    'ローレンツパルス列・半値半幅/周期 19.2%',
    'ローレンツパルス列・半値半幅/周期 19.3%',
    'ローレンツパルス列・半値半幅/周期 19.4%',
    'ローレンツパルス列・半値半幅/周期 19.5%',
    'ローレンツパルス列・半値半幅/周期 19.6%',
    'ローレンツパルス列・半値半幅/周期 19.7%',
    'ローレンツパルス列・半値半幅/周期 19.8%',
    'ローレンツパルス列・半値半幅/周期 19.9%',
    'ローレンツパルス列・半値半幅/周期 20.0%',
    'ローレンツパルス列・半値半幅/周期 20.1%',
    'ローレンツパルス列・半値半幅/周期 20.2%',
    'ローレンツパルス列・半値半幅/周期 20.3%',
    'ローレンツパルス列・半値半幅/周期 20.4%',
    'ローレンツパルス列・半値半幅/周期 20.5%',
    'ローレンツパルス列・半値半幅/周期 20.6%',
    'ローレンツパルス列・半値半幅/周期 20.7%',
    'ローレンツパルス列・半値半幅/周期 20.8%',
    'ローレンツパルス列・半値半幅/周期 20.9%',
    'ローレンツパルス列・半値半幅/周期 21.0%',
    'ローレンツパルス列・半値半幅/周期 21.1%',
    'ローレンツパルス列・半値半幅/周期 21.2%',
    'ローレンツパルス列・半値半幅/周期 21.3%',
    'ローレンツパルス列・半値半幅/周期 21.4%',
    'ローレンツパルス列・半値半幅/周期 21.5%',
    'ローレンツパルス列・半値半幅/周期 21.6%',
    'ローレンツパルス列・半値半幅/周期 21.7%',
    'ローレンツパルス列・半値半幅/周期 21.8%',
    'ローレンツパルス列・半値半幅/周期 21.9%',
    'ローレンツパルス列・半値半幅/周期 22.0%',
    'ローレンツパルス列・半値半幅/周期 22.1%',
    'ローレンツパルス列・半値半幅/周期 22.2%',
    'ローレンツパルス列・半値半幅/周期 22.3%',
    'ローレンツパルス列・半値半幅/周期 22.4%',
    'ローレンツパルス列・半値半幅/周期 22.5%',
    'ローレンツパルス列・半値半幅/周期 22.6%',
    'ローレンツパルス列・半値半幅/周期 22.7%',
    'ローレンツパルス列・半値半幅/周期 22.8%',
    'ローレンツパルス列・半値半幅/周期 22.9%',
    'ローレンツパルス列・半値半幅/周期 23.0%',
    'ローレンツパルス列・半値半幅/周期 23.1%',
    'ローレンツパルス列・半値半幅/周期 23.2%',
    'ローレンツパルス列・半値半幅/周期 23.3%',
    'ローレンツパルス列・半値半幅/周期 23.4%',
    'ローレンツパルス列・半値半幅/周期 23.5%',
    'ローレンツパルス列・半値半幅/周期 23.6%',
    'ローレンツパルス列・半値半幅/周期 23.7%',
    'ローレンツパルス列・半値半幅/周期 23.8%',
    'ローレンツパルス列・半値半幅/周期 23.9%',
    'ローレンツパルス列・半値半幅/周期 24.0%',
    'ローレンツパルス列・半値半幅/周期 24.1%',
    'ローレンツパルス列・半値半幅/周期 24.2%',
    'ローレンツパルス列・半値半幅/周期 24.3%',
    'ローレンツパルス列・半値半幅/周期 24.4%',
    'ローレンツパルス列・半値半幅/周期 24.5%',
    'ローレンツパルス列・半値半幅/周期 24.6%',
    'ローレンツパルス列・半値半幅/周期 24.7%',
    'ローレンツパルス列・半値半幅/周期 24.8%',
    'ローレンツパルス列・半値半幅/周期 24.9%',
    'ローレンツパルス列・半値半幅/周期 25.0%',
    'ローレンツパルス列・半値半幅/周期 25.1%',
    'ローレンツパルス列・半値半幅/周期 25.2%',
    'ローレンツパルス列・半値半幅/周期 25.3%',
    'ローレンツパルス列・半値半幅/周期 25.4%',
    'ローレンツパルス列・半値半幅/周期 25.5%',
    'ローレンツパルス列・半値半幅/周期 25.6%',
    'ローレンツパルス列・半値半幅/周期 25.7%',
    'ローレンツパルス列・半値半幅/周期 25.8%',
    'ローレンツパルス列・半値半幅/周期 25.9%',
    'ローレンツパルス列・半値半幅/周期 26.0%',
    'ローレンツパルス列・半値半幅/周期 26.1%',
    'ローレンツパルス列・半値半幅/周期 26.2%',
    'ローレンツパルス列・半値半幅/周期 26.3%',
    'ローレンツパルス列・半値半幅/周期 26.4%',
    'ローレンツパルス列・半値半幅/周期 26.5%',
    'ローレンツパルス列・半値半幅/周期 26.6%',
    'ローレンツパルス列・半値半幅/周期 26.7%',
    'ローレンツパルス列・半値半幅/周期 26.8%',
    'ローレンツパルス列・半値半幅/周期 26.9%',
    'ローレンツパルス列・半値半幅/周期 27.0%',
    'ローレンツパルス列・半値半幅/周期 27.1%',
    'ローレンツパルス列・半値半幅/周期 27.2%',
    'ローレンツパルス列・半値半幅/周期 27.3%',
    'ローレンツパルス列・半値半幅/周期 27.4%',
    'ローレンツパルス列・半値半幅/周期 27.5%',
    'ローレンツパルス列・半値半幅/周期 27.6%',
    'ローレンツパルス列・半値半幅/周期 27.7%',
    'ローレンツパルス列・半値半幅/周期 27.8%',
    'ローレンツパルス列・半値半幅/周期 27.9%',
    'ローレンツパルス列・半値半幅/周期 28.0%',
    'ローレンツパルス列・半値半幅/周期 28.1%',
    'ローレンツパルス列・半値半幅/周期 28.2%',
    'ローレンツパルス列・半値半幅/周期 28.3%',
    'ローレンツパルス列・半値半幅/周期 28.4%',
    'ローレンツパルス列・半値半幅/周期 28.5%',
    'ローレンツパルス列・半値半幅/周期 28.6%',
    'ローレンツパルス列・半値半幅/周期 28.7%',
    'ローレンツパルス列・半値半幅/周期 28.8%',
    'ローレンツパルス列・半値半幅/周期 28.9%',
    'ローレンツパルス列・半値半幅/周期 29.0%',
    'ローレンツパルス列・半値半幅/周期 29.1%',
    'ローレンツパルス列・半値半幅/周期 29.2%',
    'ローレンツパルス列・半値半幅/周期 29.3%',
    'ローレンツパルス列・半値半幅/周期 29.4%',
    'ローレンツパルス列・半値半幅/周期 29.5%',
    'ローレンツパルス列・半値半幅/周期 29.6%',
    'ローレンツパルス列・半値半幅/周期 29.7%',
    'ローレンツパルス列・半値半幅/周期 29.8%',
    'ローレンツパルス列・半値半幅/周期 29.9%',
    'ローレンツパルス列・半値半幅/周期 30.0%',
    'ローレンツパルス列・半値半幅/周期 30.1%',
    'ローレンツパルス列・半値半幅/周期 30.2%',
    'ローレンツパルス列・半値半幅/周期 30.3%',
    'ローレンツパルス列・半値半幅/周期 30.4%',
    'ローレンツパルス列・半値半幅/周期 30.5%',
    'ローレンツパルス列・半値半幅/周期 30.6%',
    'ローレンツパルス列・半値半幅/周期 30.7%',
    'ローレンツパルス列・半値半幅/周期 30.8%',
    'ローレンツパルス列・半値半幅/周期 30.9%',
    'ローレンツパルス列・半値半幅/周期 31.0%',
    'ローレンツパルス列・半値半幅/周期 31.1%',
    'ローレンツパルス列・半値半幅/周期 31.2%',
    'ローレンツパルス列・半値半幅/周期 31.3%',
    'ローレンツパルス列・半値半幅/周期 31.4%',
    'ローレンツパルス列・半値半幅/周期 31.5%',
    'ローレンツパルス列・半値半幅/周期 31.6%',
    'ローレンツパルス列・半値半幅/周期 31.7%',
    'ローレンツパルス列・半値半幅/周期 31.8%',
    'ローレンツパルス列・半値半幅/周期 31.9%',
    'ローレンツパルス列・半値半幅/周期 32.0%',
    'ローレンツパルス列・半値半幅/周期 32.1%',
    'ローレンツパルス列・半値半幅/周期 32.2%',
    'ローレンツパルス列・半値半幅/周期 32.3%',
    'ローレンツパルス列・半値半幅/周期 32.4%',
    'ローレンツパルス列・半値半幅/周期 32.5%',
    'ローレンツパルス列・半値半幅/周期 32.6%',
    'ローレンツパルス列・半値半幅/周期 32.7%',
    'ローレンツパルス列・半値半幅/周期 32.8%',
    'ローレンツパルス列・半値半幅/周期 32.9%',
    'ローレンツパルス列・半値半幅/周期 33.0%',
    'ローレンツパルス列・半値半幅/周期 33.1%',
    'ローレンツパルス列・半値半幅/周期 33.2%',
    'ローレンツパルス列・半値半幅/周期 33.3%',
    'ローレンツパルス列・半値半幅/周期 33.4%',
    'ローレンツパルス列・半値半幅/周期 33.5%',
    'ローレンツパルス列・半値半幅/周期 33.6%',
    'ローレンツパルス列・半値半幅/周期 33.7%',
    'ローレンツパルス列・半値半幅/周期 33.8%',
    'ローレンツパルス列・半値半幅/周期 33.9%',
    'ローレンツパルス列・半値半幅/周期 34.0%',
    'ローレンツパルス列・半値半幅/周期 34.1%',
    'ローレンツパルス列・半値半幅/周期 34.2%',
    'ローレンツパルス列・半値半幅/周期 34.3%',
    'ローレンツパルス列・半値半幅/周期 34.4%',
    'ローレンツパルス列・半値半幅/周期 34.5%',
    'ローレンツパルス列・半値半幅/周期 34.6%',
    'ローレンツパルス列・半値半幅/周期 34.7%',
    'ローレンツパルス列・半値半幅/周期 34.8%',
    'ローレンツパルス列・半値半幅/周期 34.9%',
    'ローレンツパルス列・半値半幅/周期 35.0%',
    'ローレンツパルス列・半値半幅/周期 35.1%',
    'ローレンツパルス列・半値半幅/周期 35.2%',
    'ローレンツパルス列・半値半幅/周期 35.3%',
    'ローレンツパルス列・半値半幅/周期 35.4%',
    'ローレンツパルス列・半値半幅/周期 35.5%',
    'ローレンツパルス列・半値半幅/周期 35.6%',
    'ローレンツパルス列・半値半幅/周期 35.7%',
    'ローレンツパルス列・半値半幅/周期 35.8%',
    'ローレンツパルス列・半値半幅/周期 35.9%',
    'ローレンツパルス列・半値半幅/周期 36.0%',
    'ローレンツパルス列・半値半幅/周期 36.1%',
    'ローレンツパルス列・半値半幅/周期 36.2%',
    'ローレンツパルス列・半値半幅/周期 36.3%',
    'ローレンツパルス列・半値半幅/周期 36.4%',
    'ローレンツパルス列・半値半幅/周期 36.5%',
    'ローレンツパルス列・半値半幅/周期 36.6%',
    'ローレンツパルス列・半値半幅/周期 36.7%',
    'ローレンツパルス列・半値半幅/周期 36.8%',
    'ローレンツパルス列・半値半幅/周期 36.9%',
    'ローレンツパルス列・半値半幅/周期 37.0%',
    'ローレンツパルス列・半値半幅/周期 37.1%',
    'ローレンツパルス列・半値半幅/周期 37.2%',
    'ローレンツパルス列・半値半幅/周期 37.3%',
    'ローレンツパルス列・半値半幅/周期 37.4%',
    'ローレンツパルス列・半値半幅/周期 37.5%',
    'ローレンツパルス列・半値半幅/周期 37.6%',
    'ローレンツパルス列・半値半幅/周期 37.7%',
    'ローレンツパルス列・半値半幅/周期 37.8%',
    'ローレンツパルス列・半値半幅/周期 37.9%',
    'ローレンツパルス列・半値半幅/周期 38.0%',
    'ローレンツパルス列・半値半幅/周期 38.1%',
    'ローレンツパルス列・半値半幅/周期 38.2%',
    'ローレンツパルス列・半値半幅/周期 38.3%',
    'ローレンツパルス列・半値半幅/周期 38.4%',
    'ローレンツパルス列・半値半幅/周期 38.5%',
    'ローレンツパルス列・半値半幅/周期 38.6%',
    'ローレンツパルス列・半値半幅/周期 38.7%',
    'ローレンツパルス列・半値半幅/周期 38.8%',
    'ローレンツパルス列・半値半幅/周期 38.9%',
    'ローレンツパルス列・半値半幅/周期 39.0%',
    'ローレンツパルス列・半値半幅/周期 39.1%',
    'ローレンツパルス列・半値半幅/周期 39.2%',
    'ローレンツパルス列・半値半幅/周期 39.3%',
    'ローレンツパルス列・半値半幅/周期 39.4%',
    'ローレンツパルス列・半値半幅/周期 39.5%',
    'ローレンツパルス列・半値半幅/周期 39.6%',
    'ローレンツパルス列・半値半幅/周期 39.7%',
    'ローレンツパルス列・半値半幅/周期 39.8%',
    'ローレンツパルス列・半値半幅/周期 39.9%',
    'ローレンツパルス列・半値半幅/周期 40.0%',
    'ローレンツパルス列・半値半幅/周期 40.1%',
    'ローレンツパルス列・半値半幅/周期 40.2%',
    'ローレンツパルス列・半値半幅/周期 40.3%',
    'ローレンツパルス列・半値半幅/周期 40.4%',
    'ローレンツパルス列・半値半幅/周期 40.5%',
    'ローレンツパルス列・半値半幅/周期 40.6%',
    'ローレンツパルス列・半値半幅/周期 40.7%',
    'ローレンツパルス列・半値半幅/周期 40.8%',
    'ローレンツパルス列・半値半幅/周期 40.9%',
    'ローレンツパルス列・半値半幅/周期 41.0%',
    'ローレンツパルス列・半値半幅/周期 41.1%',
    'ローレンツパルス列・半値半幅/周期 41.2%',
    'ローレンツパルス列・半値半幅/周期 41.3%',
    'ローレンツパルス列・半値半幅/周期 41.4%',
    'ローレンツパルス列・半値半幅/周期 41.5%',
    'ローレンツパルス列・半値半幅/周期 41.6%',
    'ローレンツパルス列・半値半幅/周期 41.7%',
    'ローレンツパルス列・半値半幅/周期 41.8%',
    'ローレンツパルス列・半値半幅/周期 41.9%',
    'ローレンツパルス列・半値半幅/周期 42.0%',
    'ローレンツパルス列・半値半幅/周期 42.1%',
    'ローレンツパルス列・半値半幅/周期 42.2%',
    'ローレンツパルス列・半値半幅/周期 42.3%',
    'ローレンツパルス列・半値半幅/周期 42.4%',
    'ローレンツパルス列・半値半幅/周期 42.5%',
    'ローレンツパルス列・半値半幅/周期 42.6%',
    'ローレンツパルス列・半値半幅/周期 42.7%',
    'ローレンツパルス列・半値半幅/周期 42.8%',
    'ローレンツパルス列・半値半幅/周期 42.9%',
    'ローレンツパルス列・半値半幅/周期 43.0%',
    'ローレンツパルス列・半値半幅/周期 43.1%',
    'ローレンツパルス列・半値半幅/周期 43.2%',
    'ローレンツパルス列・半値半幅/周期 43.3%',
    'ローレンツパルス列・半値半幅/周期 43.4%',
    'ローレンツパルス列・半値半幅/周期 43.5%',
    'ローレンツパルス列・半値半幅/周期 43.6%',
    'ローレンツパルス列・半値半幅/周期 43.7%',
    'ローレンツパルス列・半値半幅/周期 43.8%',
    'ローレンツパルス列・半値半幅/周期 43.9%',
    'ローレンツパルス列・半値半幅/周期 44.0%',
    'ローレンツパルス列・半値半幅/周期 44.1%',
    'ローレンツパルス列・半値半幅/周期 44.2%',
    'ローレンツパルス列・半値半幅/周期 44.3%',
    'ローレンツパルス列・半値半幅/周期 44.4%',
    'ローレンツパルス列・半値半幅/周期 44.5%',
    'ローレンツパルス列・半値半幅/周期 44.6%',
    'ローレンツパルス列・半値半幅/周期 44.7%',
    'ローレンツパルス列・半値半幅/周期 44.8%',
    'ローレンツパルス列・半値半幅/周期 44.9%',
    'ローレンツパルス列・半値半幅/周期 45.0%',
    'ローレンツパルス列・半値半幅/周期 45.1%',
    'ローレンツパルス列・半値半幅/周期 45.2%',
    'ローレンツパルス列・半値半幅/周期 45.3%',
    'ローレンツパルス列・半値半幅/周期 45.4%',
    'ローレンツパルス列・半値半幅/周期 45.5%',
    'ローレンツパルス列・半値半幅/周期 45.6%',
    'ローレンツパルス列・半値半幅/周期 45.7%',
    'ローレンツパルス列・半値半幅/周期 45.8%',
    'ローレンツパルス列・半値半幅/周期 45.9%',
    'ローレンツパルス列・半値半幅/周期 46.0%',
    'ローレンツパルス列・半値半幅/周期 46.1%',
    'ローレンツパルス列・半値半幅/周期 46.2%',
    'ローレンツパルス列・半値半幅/周期 46.3%',
    'ローレンツパルス列・半値半幅/周期 46.4%',
    'ローレンツパルス列・半値半幅/周期 46.5%',
    'ローレンツパルス列・半値半幅/周期 46.6%',
    'ローレンツパルス列・半値半幅/周期 46.7%',
    'ローレンツパルス列・半値半幅/周期 46.8%',
    'ローレンツパルス列・半値半幅/周期 46.9%',
    'ローレンツパルス列・半値半幅/周期 47.0%',
    'ローレンツパルス列・半値半幅/周期 47.1%',
    'ローレンツパルス列・半値半幅/周期 47.2%',
    'ローレンツパルス列・半値半幅/周期 47.3%',
    'ローレンツパルス列・半値半幅/周期 47.4%',
    'ローレンツパルス列・半値半幅/周期 47.5%',
    'ローレンツパルス列・半値半幅/周期 47.6%',
    'ローレンツパルス列・半値半幅/周期 47.7%',
    'ローレンツパルス列・半値半幅/周期 47.8%',
    'ローレンツパルス列・半値半幅/周期 47.9%',
    'ローレンツパルス列・半値半幅/周期 48.0%',
    'ローレンツパルス列・半値半幅/周期 48.1%',
    'ローレンツパルス列・半値半幅/周期 48.2%',
    'ローレンツパルス列・半値半幅/周期 48.3%',
    'ローレンツパルス列・半値半幅/周期 48.4%',
    'ローレンツパルス列・半値半幅/周期 48.5%',
    'ローレンツパルス列・半値半幅/周期 48.6%',
    'ローレンツパルス列・半値半幅/周期 48.7%',
    'ローレンツパルス列・半値半幅/周期 48.8%',
    'ローレンツパルス列・半値半幅/周期 48.9%',
    'ローレンツパルス列・半値半幅/周期 49.0%',
    '三角パルス列・幅/周期 0.1%',
    '三角パルス列・幅/周期 0.2%',
    '三角パルス列・幅/周期 0.3%',
    '三角パルス列・幅/周期 0.4%',
    '三角パルス列・幅/周期 0.5%',
    '三角パルス列・幅/周期 0.6%',
    '三角パルス列・幅/周期 0.7%',
    '三角パルス列・幅/周期 0.8%',
    '三角パルス列・幅/周期 0.9%',
    '三角パルス列・幅/周期 1.0%',
    '三角パルス列・幅/周期 1.1%',
    '三角パルス列・幅/周期 1.2%',
    '三角パルス列・幅/周期 1.3%',
    '三角パルス列・幅/周期 1.4%',
    '三角パルス列・幅/周期 1.5%',
    '三角パルス列・幅/周期 1.6%',
    '三角パルス列・幅/周期 1.7%',
    '三角パルス列・幅/周期 1.8%',
    '三角パルス列・幅/周期 1.9%',
    '三角パルス列・幅/周期 2.0%',
    '三角パルス列・幅/周期 2.1%',
    '三角パルス列・幅/周期 2.2%',
    '三角パルス列・幅/周期 2.3%',
    '三角パルス列・幅/周期 2.4%',
    '三角パルス列・幅/周期 2.5%',
    '三角パルス列・幅/周期 2.6%',
    '三角パルス列・幅/周期 2.7%',
    '三角パルス列・幅/周期 2.8%',
    '三角パルス列・幅/周期 2.9%',
    '三角パルス列・幅/周期 3.0%',
    '三角パルス列・幅/周期 3.1%',
    '三角パルス列・幅/周期 3.2%',
    '三角パルス列・幅/周期 3.3%',
    '三角パルス列・幅/周期 3.4%',
    '三角パルス列・幅/周期 3.5%',
    '三角パルス列・幅/周期 3.6%',
    '三角パルス列・幅/周期 3.7%',
    '三角パルス列・幅/周期 3.8%',
    '三角パルス列・幅/周期 3.9%',
    '三角パルス列・幅/周期 4.0%',
    '三角パルス列・幅/周期 4.1%',
    '三角パルス列・幅/周期 4.2%',
    '三角パルス列・幅/周期 4.3%',
    '三角パルス列・幅/周期 4.4%',
    '三角パルス列・幅/周期 4.5%',
    '三角パルス列・幅/周期 4.6%',
    '三角パルス列・幅/周期 4.7%',
    '三角パルス列・幅/周期 4.8%',
    '三角パルス列・幅/周期 4.9%',
    '三角パルス列・幅/周期 5.0%',
    '三角パルス列・幅/周期 5.1%',
    '三角パルス列・幅/周期 5.2%',
    '三角パルス列・幅/周期 5.3%',
    '三角パルス列・幅/周期 5.4%',
    '三角パルス列・幅/周期 5.5%',
    '三角パルス列・幅/周期 5.6%',
    '三角パルス列・幅/周期 5.7%',
    '三角パルス列・幅/周期 5.8%',
    '三角パルス列・幅/周期 5.9%',
    '三角パルス列・幅/周期 6.0%',
    '三角パルス列・幅/周期 6.1%',
    '三角パルス列・幅/周期 6.2%',
    '三角パルス列・幅/周期 6.3%',
    '三角パルス列・幅/周期 6.4%',
    '三角パルス列・幅/周期 6.5%',
    '三角パルス列・幅/周期 6.6%',
    '三角パルス列・幅/周期 6.7%',
    '三角パルス列・幅/周期 6.8%',
    '三角パルス列・幅/周期 6.9%',
    '三角パルス列・幅/周期 7.0%',
    '三角パルス列・幅/周期 7.1%',
    '三角パルス列・幅/周期 7.2%',
    '三角パルス列・幅/周期 7.3%',
    '三角パルス列・幅/周期 7.4%',
    '三角パルス列・幅/周期 7.5%',
    '三角パルス列・幅/周期 7.6%',
    '三角パルス列・幅/周期 7.7%',
    '三角パルス列・幅/周期 7.8%',
    '三角パルス列・幅/周期 7.9%',
    '三角パルス列・幅/周期 8.0%',
    '三角パルス列・幅/周期 8.1%',
    '三角パルス列・幅/周期 8.2%',
    '三角パルス列・幅/周期 8.3%',
    '三角パルス列・幅/周期 8.4%',
    '三角パルス列・幅/周期 8.5%',
    '三角パルス列・幅/周期 8.6%',
    '三角パルス列・幅/周期 8.7%',
    '三角パルス列・幅/周期 8.8%',
    '三角パルス列・幅/周期 8.9%',
    '三角パルス列・幅/周期 9.0%',
    '三角パルス列・幅/周期 9.1%',
    '三角パルス列・幅/周期 9.2%',
    '三角パルス列・幅/周期 9.3%',
    '三角パルス列・幅/周期 9.4%',
    '三角パルス列・幅/周期 9.5%',
    '三角パルス列・幅/周期 9.6%',
    '三角パルス列・幅/周期 9.7%',
    '三角パルス列・幅/周期 9.8%',
    '三角パルス列・幅/周期 9.9%',
    '三角パルス列・幅/周期 10.0%',
    '三角パルス列・幅/周期 10.1%',
    '三角パルス列・幅/周期 10.2%',
    '三角パルス列・幅/周期 10.3%',
    '三角パルス列・幅/周期 10.4%',
    '三角パルス列・幅/周期 10.5%',
    '三角パルス列・幅/周期 10.6%',
    '三角パルス列・幅/周期 10.7%',
    '三角パルス列・幅/周期 10.8%',
    '三角パルス列・幅/周期 10.9%',
    '三角パルス列・幅/周期 11.0%',
    '三角パルス列・幅/周期 11.1%',
    '三角パルス列・幅/周期 11.2%',
    '三角パルス列・幅/周期 11.3%',
    '三角パルス列・幅/周期 11.4%',
    '三角パルス列・幅/周期 11.5%',
    '三角パルス列・幅/周期 11.6%',
    '三角パルス列・幅/周期 11.7%',
    '三角パルス列・幅/周期 11.8%',
    '三角パルス列・幅/周期 11.9%',
    '三角パルス列・幅/周期 12.0%',
    '三角パルス列・幅/周期 12.1%',
    '三角パルス列・幅/周期 12.2%',
    '三角パルス列・幅/周期 12.3%',
    '三角パルス列・幅/周期 12.4%',
    '三角パルス列・幅/周期 12.5%',
    '三角パルス列・幅/周期 12.6%',
    '三角パルス列・幅/周期 12.7%',
    '三角パルス列・幅/周期 12.8%',
    '三角パルス列・幅/周期 12.9%',
    '三角パルス列・幅/周期 13.0%',
    '三角パルス列・幅/周期 13.1%',
    '三角パルス列・幅/周期 13.2%',
    '三角パルス列・幅/周期 13.3%',
    '三角パルス列・幅/周期 13.4%',
    '三角パルス列・幅/周期 13.5%',
    '三角パルス列・幅/周期 13.6%',
    '三角パルス列・幅/周期 13.7%',
    '三角パルス列・幅/周期 13.8%',
    '三角パルス列・幅/周期 13.9%',
    '三角パルス列・幅/周期 14.0%',
    '三角パルス列・幅/周期 14.1%',
    '三角パルス列・幅/周期 14.2%',
    '三角パルス列・幅/周期 14.3%',
    '三角パルス列・幅/周期 14.4%',
    '三角パルス列・幅/周期 14.5%',
    '三角パルス列・幅/周期 14.6%',
    '三角パルス列・幅/周期 14.7%',
    '三角パルス列・幅/周期 14.8%',
    '三角パルス列・幅/周期 14.9%',
    '三角パルス列・幅/周期 15.0%',
    '三角パルス列・幅/周期 15.1%',
    '三角パルス列・幅/周期 15.2%',
    '三角パルス列・幅/周期 15.3%',
    '三角パルス列・幅/周期 15.4%',
    '三角パルス列・幅/周期 15.5%',
    '三角パルス列・幅/周期 15.6%',
    '三角パルス列・幅/周期 15.7%',
    '三角パルス列・幅/周期 15.8%',
    '三角パルス列・幅/周期 15.9%',
    '三角パルス列・幅/周期 16.0%',
    '三角パルス列・幅/周期 16.1%',
    '三角パルス列・幅/周期 16.2%',
    '三角パルス列・幅/周期 16.3%',
    '三角パルス列・幅/周期 16.4%',
    '三角パルス列・幅/周期 16.5%',
    '三角パルス列・幅/周期 16.6%',
    '三角パルス列・幅/周期 16.7%',
    '三角パルス列・幅/周期 16.8%',
    '三角パルス列・幅/周期 16.9%',
    '三角パルス列・幅/周期 17.0%',
    '三角パルス列・幅/周期 17.1%',
    '三角パルス列・幅/周期 17.2%',
    '三角パルス列・幅/周期 17.3%',
    '三角パルス列・幅/周期 17.4%',
    '三角パルス列・幅/周期 17.5%',
    '三角パルス列・幅/周期 17.6%',
    '三角パルス列・幅/周期 17.7%',
    '三角パルス列・幅/周期 17.8%',
    '三角パルス列・幅/周期 17.9%',
    '三角パルス列・幅/周期 18.0%',
    '三角パルス列・幅/周期 18.1%',
    '三角パルス列・幅/周期 18.2%',
    '三角パルス列・幅/周期 18.3%',
    '三角パルス列・幅/周期 18.4%',
    '三角パルス列・幅/周期 18.5%',
    '三角パルス列・幅/周期 18.6%',
    '三角パルス列・幅/周期 18.7%',
    '三角パルス列・幅/周期 18.8%',
    '三角パルス列・幅/周期 18.9%',
    '三角パルス列・幅/周期 19.0%',
    '三角パルス列・幅/周期 19.1%',
    '三角パルス列・幅/周期 19.2%',
    '三角パルス列・幅/周期 19.3%',
    '三角パルス列・幅/周期 19.4%',
    '三角パルス列・幅/周期 19.5%',
    '三角パルス列・幅/周期 19.6%',
    '三角パルス列・幅/周期 19.7%',
    '三角パルス列・幅/周期 19.8%',
    '三角パルス列・幅/周期 19.9%',
    '三角パルス列・幅/周期 20.0%',
    '三角パルス列・幅/周期 20.1%',
    '三角パルス列・幅/周期 20.2%',
    '三角パルス列・幅/周期 20.3%',
    '三角パルス列・幅/周期 20.4%',
    '三角パルス列・幅/周期 20.5%',
    '三角パルス列・幅/周期 20.6%',
    '三角パルス列・幅/周期 20.7%',
    '三角パルス列・幅/周期 20.8%',
    '三角パルス列・幅/周期 20.9%',
    '三角パルス列・幅/周期 21.0%',
    '三角パルス列・幅/周期 21.1%',
    '三角パルス列・幅/周期 21.2%',
    '三角パルス列・幅/周期 21.3%',
    '三角パルス列・幅/周期 21.4%',
    '三角パルス列・幅/周期 21.5%',
    '三角パルス列・幅/周期 21.6%',
    '三角パルス列・幅/周期 21.7%',
    '三角パルス列・幅/周期 21.8%',
    '三角パルス列・幅/周期 21.9%',
    '三角パルス列・幅/周期 22.0%',
    '三角パルス列・幅/周期 22.1%',
    '三角パルス列・幅/周期 22.2%',
    '三角パルス列・幅/周期 22.3%',
    '三角パルス列・幅/周期 22.4%',
    '三角パルス列・幅/周期 22.5%',
    '三角パルス列・幅/周期 22.6%',
    '三角パルス列・幅/周期 22.7%',
    '三角パルス列・幅/周期 22.8%',
    '三角パルス列・幅/周期 22.9%',
    '三角パルス列・幅/周期 23.0%',
    '三角パルス列・幅/周期 23.1%',
    '三角パルス列・幅/周期 23.2%',
    '三角パルス列・幅/周期 23.3%',
    '三角パルス列・幅/周期 23.4%',
    '三角パルス列・幅/周期 23.5%',
    '三角パルス列・幅/周期 23.6%',
    '三角パルス列・幅/周期 23.7%',
    '三角パルス列・幅/周期 23.8%',
    '三角パルス列・幅/周期 23.9%',
    '三角パルス列・幅/周期 24.0%',
    '三角パルス列・幅/周期 24.1%',
    '三角パルス列・幅/周期 24.2%',
    '三角パルス列・幅/周期 24.3%',
    '三角パルス列・幅/周期 24.4%',
    '三角パルス列・幅/周期 24.5%',
    '三角パルス列・幅/周期 24.6%',
    '三角パルス列・幅/周期 24.7%',
    '三角パルス列・幅/周期 24.8%',
    '三角パルス列・幅/周期 24.9%',
    '三角パルス列・幅/周期 25.0%',
    '三角パルス列・幅/周期 25.1%',
    '三角パルス列・幅/周期 25.2%',
    '三角パルス列・幅/周期 25.3%',
    '三角パルス列・幅/周期 25.4%',
    '三角パルス列・幅/周期 25.5%',
    '三角パルス列・幅/周期 25.6%',
    '三角パルス列・幅/周期 25.7%',
    '三角パルス列・幅/周期 25.8%',
    '三角パルス列・幅/周期 25.9%',
    '三角パルス列・幅/周期 26.0%',
    '三角パルス列・幅/周期 26.1%',
    '三角パルス列・幅/周期 26.2%',
    '三角パルス列・幅/周期 26.3%',
    '三角パルス列・幅/周期 26.4%',
    '三角パルス列・幅/周期 26.5%',
    '三角パルス列・幅/周期 26.6%',
    '三角パルス列・幅/周期 26.7%',
    '三角パルス列・幅/周期 26.8%',
    '三角パルス列・幅/周期 26.9%',
    '三角パルス列・幅/周期 27.0%',
    '三角パルス列・幅/周期 27.1%',
    '三角パルス列・幅/周期 27.2%',
    '三角パルス列・幅/周期 27.3%',
    '三角パルス列・幅/周期 27.4%',
    '三角パルス列・幅/周期 27.5%',
    '三角パルス列・幅/周期 27.6%',
    '三角パルス列・幅/周期 27.7%',
    '三角パルス列・幅/周期 27.8%',
    '三角パルス列・幅/周期 27.9%',
    '三角パルス列・幅/周期 28.0%',
    '三角パルス列・幅/周期 28.1%',
    '三角パルス列・幅/周期 28.2%',
    '三角パルス列・幅/周期 28.3%',
    '三角パルス列・幅/周期 28.4%',
    '三角パルス列・幅/周期 28.5%',
    '三角パルス列・幅/周期 28.6%',
    '三角パルス列・幅/周期 28.7%',
    '三角パルス列・幅/周期 28.8%',
    '三角パルス列・幅/周期 28.9%',
    '三角パルス列・幅/周期 29.0%',
    '三角パルス列・幅/周期 29.1%',
    '三角パルス列・幅/周期 29.2%',
    '三角パルス列・幅/周期 29.3%',
    '三角パルス列・幅/周期 29.4%',
    '三角パルス列・幅/周期 29.5%',
    '三角パルス列・幅/周期 29.6%',
    '三角パルス列・幅/周期 29.7%',
    '三角パルス列・幅/周期 29.8%',
    '三角パルス列・幅/周期 29.9%',
    '三角パルス列・幅/周期 30.0%',
    '三角パルス列・幅/周期 30.1%',
    '三角パルス列・幅/周期 30.2%',
    '三角パルス列・幅/周期 30.3%',
    '三角パルス列・幅/周期 30.4%',
    '三角パルス列・幅/周期 30.5%',
    '三角パルス列・幅/周期 30.6%',
    '三角パルス列・幅/周期 30.7%',
    '三角パルス列・幅/周期 30.8%',
    '三角パルス列・幅/周期 30.9%',
    '三角パルス列・幅/周期 31.0%',
    '三角パルス列・幅/周期 31.1%',
    '三角パルス列・幅/周期 31.2%',
    '三角パルス列・幅/周期 31.3%',
    '三角パルス列・幅/周期 31.4%',
    '三角パルス列・幅/周期 31.5%',
    '三角パルス列・幅/周期 31.6%',
    '三角パルス列・幅/周期 31.7%',
    '三角パルス列・幅/周期 31.8%',
    '三角パルス列・幅/周期 31.9%',
    '三角パルス列・幅/周期 32.0%',
    '三角パルス列・幅/周期 32.1%',
    '三角パルス列・幅/周期 32.2%',
    '三角パルス列・幅/周期 32.3%',
    '三角パルス列・幅/周期 32.4%',
    '三角パルス列・幅/周期 32.5%',
    '三角パルス列・幅/周期 32.6%',
    '三角パルス列・幅/周期 32.7%',
    '三角パルス列・幅/周期 32.8%',
    '三角パルス列・幅/周期 32.9%',
    '三角パルス列・幅/周期 33.0%',
    '三角パルス列・幅/周期 33.1%',
    '三角パルス列・幅/周期 33.2%',
    '三角パルス列・幅/周期 33.3%',
    '三角パルス列・幅/周期 33.4%',
    '三角パルス列・幅/周期 33.5%',
    '三角パルス列・幅/周期 33.6%',
    '三角パルス列・幅/周期 33.7%',
    '三角パルス列・幅/周期 33.8%',
    '三角パルス列・幅/周期 33.9%',
    '三角パルス列・幅/周期 34.0%',
    '三角パルス列・幅/周期 34.1%',
    '三角パルス列・幅/周期 34.2%',
    '三角パルス列・幅/周期 34.3%',
    '三角パルス列・幅/周期 34.4%',
    '三角パルス列・幅/周期 34.5%',
    '三角パルス列・幅/周期 34.6%',
    '三角パルス列・幅/周期 34.7%',
    '三角パルス列・幅/周期 34.8%',
    '三角パルス列・幅/周期 34.9%',
    '三角パルス列・幅/周期 35.0%',
    '三角パルス列・幅/周期 35.1%',
    '三角パルス列・幅/周期 35.2%',
    '三角パルス列・幅/周期 35.3%',
    '三角パルス列・幅/周期 35.4%',
    '三角パルス列・幅/周期 35.5%',
    '三角パルス列・幅/周期 35.6%',
    '三角パルス列・幅/周期 35.7%',
    '三角パルス列・幅/周期 35.8%',
    '三角パルス列・幅/周期 35.9%',
    '三角パルス列・幅/周期 36.0%',
    '三角パルス列・幅/周期 36.1%',
    '三角パルス列・幅/周期 36.2%',
    '三角パルス列・幅/周期 36.3%',
    '三角パルス列・幅/周期 36.4%',
    '三角パルス列・幅/周期 36.5%',
    '三角パルス列・幅/周期 36.6%',
    '三角パルス列・幅/周期 36.7%',
    '三角パルス列・幅/周期 36.8%',
    '三角パルス列・幅/周期 36.9%',
    '三角パルス列・幅/周期 37.0%',
    '三角パルス列・幅/周期 37.1%',
    '三角パルス列・幅/周期 37.2%',
    '三角パルス列・幅/周期 37.3%',
    '三角パルス列・幅/周期 37.4%',
    '三角パルス列・幅/周期 37.5%',
    '三角パルス列・幅/周期 37.6%',
    '三角パルス列・幅/周期 37.7%',
    '三角パルス列・幅/周期 37.8%',
    '三角パルス列・幅/周期 37.9%',
    '三角パルス列・幅/周期 38.0%',
    '三角パルス列・幅/周期 38.1%',
    '三角パルス列・幅/周期 38.2%',
    '三角パルス列・幅/周期 38.3%',
    '三角パルス列・幅/周期 38.4%',
    '三角パルス列・幅/周期 38.5%',
    '三角パルス列・幅/周期 38.6%',
    '三角パルス列・幅/周期 38.7%',
    '三角パルス列・幅/周期 38.8%',
    '三角パルス列・幅/周期 38.9%',
    '三角パルス列・幅/周期 39.0%',
    '三角パルス列・幅/周期 39.1%',
    '三角パルス列・幅/周期 39.2%',
    '三角パルス列・幅/周期 39.3%',
    '三角パルス列・幅/周期 39.4%',
    '三角パルス列・幅/周期 39.5%',
    '三角パルス列・幅/周期 39.6%',
    '三角パルス列・幅/周期 39.7%',
    '三角パルス列・幅/周期 39.8%',
    '三角パルス列・幅/周期 39.9%',
    '三角パルス列・幅/周期 40.0%',
    '三角パルス列・幅/周期 40.1%',
    '三角パルス列・幅/周期 40.2%',
    '三角パルス列・幅/周期 40.3%',
    '三角パルス列・幅/周期 40.4%',
    '三角パルス列・幅/周期 40.5%',
    '三角パルス列・幅/周期 40.6%',
    '三角パルス列・幅/周期 40.7%',
    '三角パルス列・幅/周期 40.8%',
    '三角パルス列・幅/周期 40.9%',
    '三角パルス列・幅/周期 41.0%',
    '三角パルス列・幅/周期 41.1%',
    '三角パルス列・幅/周期 41.2%',
    '三角パルス列・幅/周期 41.3%',
    '三角パルス列・幅/周期 41.4%',
    '三角パルス列・幅/周期 41.5%',
    '三角パルス列・幅/周期 41.6%',
    '三角パルス列・幅/周期 41.7%',
    '三角パルス列・幅/周期 41.8%',
    '三角パルス列・幅/周期 41.9%',
    '三角パルス列・幅/周期 42.0%',
    '三角パルス列・幅/周期 42.1%',
    '三角パルス列・幅/周期 42.2%',
    '三角パルス列・幅/周期 42.3%',
    '三角パルス列・幅/周期 42.4%',
    '三角パルス列・幅/周期 42.5%',
    '三角パルス列・幅/周期 42.6%',
    '三角パルス列・幅/周期 42.7%',
    '三角パルス列・幅/周期 42.8%',
    '三角パルス列・幅/周期 42.9%',
    '三角パルス列・幅/周期 43.0%',
    '三角パルス列・幅/周期 43.1%',
    '三角パルス列・幅/周期 43.2%',
    '三角パルス列・幅/周期 43.3%',
    '三角パルス列・幅/周期 43.4%',
    '三角パルス列・幅/周期 43.5%',
    '三角パルス列・幅/周期 43.6%',
    '三角パルス列・幅/周期 43.7%',
    '三角パルス列・幅/周期 43.8%',
    '三角パルス列・幅/周期 43.9%',
    '三角パルス列・幅/周期 44.0%',
    '三角パルス列・幅/周期 44.1%',
    '三角パルス列・幅/周期 44.2%',
    '三角パルス列・幅/周期 44.3%',
    '三角パルス列・幅/周期 44.4%',
    '三角パルス列・幅/周期 44.5%',
    '三角パルス列・幅/周期 44.6%',
    '三角パルス列・幅/周期 44.7%',
    '三角パルス列・幅/周期 44.8%',
    '三角パルス列・幅/周期 44.9%',
    '三角パルス列・幅/周期 45.0%',
    '三角パルス列・幅/周期 45.1%',
    '三角パルス列・幅/周期 45.2%',
    '三角パルス列・幅/周期 45.3%',
    '三角パルス列・幅/周期 45.4%',
    '三角パルス列・幅/周期 45.5%',
    '三角パルス列・幅/周期 45.6%',
    '三角パルス列・幅/周期 45.7%',
    '三角パルス列・幅/周期 45.8%',
    '三角パルス列・幅/周期 45.9%',
    '三角パルス列・幅/周期 46.0%',
    '三角パルス列・幅/周期 46.1%',
    '三角パルス列・幅/周期 46.2%',
    '三角パルス列・幅/周期 46.3%',
    '三角パルス列・幅/周期 46.4%',
    '三角パルス列・幅/周期 46.5%',
    '三角パルス列・幅/周期 46.6%',
    '三角パルス列・幅/周期 46.7%',
    '三角パルス列・幅/周期 46.8%',
    '三角パルス列・幅/周期 46.9%',
    '三角パルス列・幅/周期 47.0%',
    '三角パルス列・幅/周期 47.1%',
    '三角パルス列・幅/周期 47.2%',
    '三角パルス列・幅/周期 47.3%',
    '三角パルス列・幅/周期 47.4%',
    '三角パルス列・幅/周期 47.5%',
    '三角パルス列・幅/周期 47.6%',
    '三角パルス列・幅/周期 47.7%',
    '三角パルス列・幅/周期 47.8%',
    '三角パルス列・幅/周期 47.9%',
    '三角パルス列・幅/周期 48.0%',
    '三角パルス列・幅/周期 48.1%',
    '三角パルス列・幅/周期 48.2%',
    '三角パルス列・幅/周期 48.3%',
    '三角パルス列・幅/周期 48.4%',
    '三角パルス列・幅/周期 48.5%',
    '三角パルス列・幅/周期 48.6%',
    '三角パルス列・幅/周期 48.7%',
    '三角パルス列・幅/周期 48.8%',
    '三角パルス列・幅/周期 48.9%',
    '三角パルス列・幅/周期 49.0%',
    '指数減衰波・減衰係数 0.1',
    '指数減衰波・減衰係数 0.2',
    '指数減衰波・減衰係数 0.3',
    '指数減衰波・減衰係数 0.4',
    '指数減衰波・減衰係数 0.5',
    '指数減衰波・減衰係数 0.6',
    '指数減衰波・減衰係数 0.7',
    '指数減衰波・減衰係数 0.8',
    '指数減衰波・減衰係数 0.9',
    '指数減衰波・減衰係数 1.0',
    '指数減衰波・減衰係数 1.1',
    '指数減衰波・減衰係数 1.2',
    '指数減衰波・減衰係数 1.3',
    '指数減衰波・減衰係数 1.4',
    '指数減衰波・減衰係数 1.5',
    '指数減衰波・減衰係数 1.6',
    '指数減衰波・減衰係数 1.7',
    '指数減衰波・減衰係数 1.8',
    '指数減衰波・減衰係数 1.9',
    '指数減衰波・減衰係数 2.0',
    '指数減衰波・減衰係数 2.1',
    '指数減衰波・減衰係数 2.2',
    '指数減衰波・減衰係数 2.3',
    '指数減衰波・減衰係数 2.4',
    '指数減衰波・減衰係数 2.5',
    '指数減衰波・減衰係数 2.6',
    '指数減衰波・減衰係数 2.7',
    '指数減衰波・減衰係数 2.8',
    '指数減衰波・減衰係数 2.9',
    '指数減衰波・減衰係数 3.0',
    '指数減衰波・減衰係数 3.1',
    '指数減衰波・減衰係数 3.2',
    '指数減衰波・減衰係数 3.3',
    '指数減衰波・減衰係数 3.4',
    '指数減衰波・減衰係数 3.5',
    '指数減衰波・減衰係数 3.6',
    '指数減衰波・減衰係数 3.7',
    '指数減衰波・減衰係数 3.8',
    '指数減衰波・減衰係数 3.9',
    '指数減衰波・減衰係数 4.0',
    '指数減衰波・減衰係数 4.1',
    '指数減衰波・減衰係数 4.2',
    '指数減衰波・減衰係数 4.3',
    '指数減衰波・減衰係数 4.4',
    '指数減衰波・減衰係数 4.5',
    '指数減衰波・減衰係数 4.6',
    '指数減衰波・減衰係数 4.7',
    '指数減衰波・減衰係数 4.8',
    '指数減衰波・減衰係数 4.9',
    '指数減衰波・減衰係数 5.0',
    '指数減衰波・減衰係数 5.1',
    '指数減衰波・減衰係数 5.2',
    '指数減衰波・減衰係数 5.3',
    '指数減衰波・減衰係数 5.4',
    '指数減衰波・減衰係数 5.5',
    '指数減衰波・減衰係数 5.6',
    '指数減衰波・減衰係数 5.7',
    '指数減衰波・減衰係数 5.8',
    '指数減衰波・減衰係数 5.9',
    '指数減衰波・減衰係数 6.0',
    '指数減衰波・減衰係数 6.1',
    '指数減衰波・減衰係数 6.2',
    '指数減衰波・減衰係数 6.3',
    '指数減衰波・減衰係数 6.4',
    '指数減衰波・減衰係数 6.5',
    '指数減衰波・減衰係数 6.6',
    '指数減衰波・減衰係数 6.7',
    '指数減衰波・減衰係数 6.8',
    '指数減衰波・減衰係数 6.9',
    '指数減衰波・減衰係数 7.0',
    '指数減衰波・減衰係数 7.1',
    '指数減衰波・減衰係数 7.2',
    '指数減衰波・減衰係数 7.3',
    '指数減衰波・減衰係数 7.4',
    '指数減衰波・減衰係数 7.5',
    '指数減衰波・減衰係数 7.6',
    '指数減衰波・減衰係数 7.7',
    '指数減衰波・減衰係数 7.8',
    '指数減衰波・減衰係数 7.9',
    '指数減衰波・減衰係数 8.0',
    '指数減衰波・減衰係数 8.1',
    '指数減衰波・減衰係数 8.2',
    '指数減衰波・減衰係数 8.3',
    '指数減衰波・減衰係数 8.4',
    '指数減衰波・減衰係数 8.5',
    '指数減衰波・減衰係数 8.6',
    '指数減衰波・減衰係数 8.7',
    '指数減衰波・減衰係数 8.8',
    '指数減衰波・減衰係数 8.9',
    '指数減衰波・減衰係数 9.0',
    '指数減衰波・減衰係数 9.1',
    '指数減衰波・減衰係数 9.2',
    '指数減衰波・減衰係数 9.3',
    '指数減衰波・減衰係数 9.4',
    '指数減衰波・減衰係数 9.5',
    '指数減衰波・減衰係数 9.6',
    '指数減衰波・減衰係数 9.7',
    '指数減衰波・減衰係数 9.8',
    '指数減衰波・減衰係数 9.9',
    '指数減衰波・減衰係数 10.0',
    '指数減衰波・減衰係数 10.1',
    '指数減衰波・減衰係数 10.2',
    '指数減衰波・減衰係数 10.3',
    '指数減衰波・減衰係数 10.4',
    '指数減衰波・減衰係数 10.5',
    '指数減衰波・減衰係数 10.6',
    '指数減衰波・減衰係数 10.7',
    '指数減衰波・減衰係数 10.8',
    '指数減衰波・減衰係数 10.9',
    '指数減衰波・減衰係数 11.0',
    '指数減衰波・減衰係数 11.1',
    '指数減衰波・減衰係数 11.2',
    '指数減衰波・減衰係数 11.3',
    '指数減衰波・減衰係数 11.4',
    '指数減衰波・減衰係数 11.5',
    '指数減衰波・減衰係数 11.6',
    '指数減衰波・減衰係数 11.7',
    '指数減衰波・減衰係数 11.8',
    '指数減衰波・減衰係数 11.9',
    '指数減衰波・減衰係数 12.0',
    '指数減衰波・減衰係数 12.1',
    '指数減衰波・減衰係数 12.2',
    '指数減衰波・減衰係数 12.3',
    '指数減衰波・減衰係数 12.4',
    '指数減衰波・減衰係数 12.5',
    '指数減衰波・減衰係数 12.6',
    '指数減衰波・減衰係数 12.7',
    '指数減衰波・減衰係数 12.8',
    '指数減衰波・減衰係数 12.9',
    '指数減衰波・減衰係数 13.0',
    '指数減衰波・減衰係数 13.1',
    '指数減衰波・減衰係数 13.2',
    '指数減衰波・減衰係数 13.3',
    '指数減衰波・減衰係数 13.4',
    '指数減衰波・減衰係数 13.5',
    '指数減衰波・減衰係数 13.6',
    '指数減衰波・減衰係数 13.7',
    '指数減衰波・減衰係数 13.8',
    '指数減衰波・減衰係数 13.9',
    '指数減衰波・減衰係数 14.0',
    '指数減衰波・減衰係数 14.1',
    '指数減衰波・減衰係数 14.2',
    '指数減衰波・減衰係数 14.3',
    '指数減衰波・減衰係数 14.4',
    '指数減衰波・減衰係数 14.5',
    '指数減衰波・減衰係数 14.6',
    '指数減衰波・減衰係数 14.7',
    '指数減衰波・減衰係数 14.8',
    '指数減衰波・減衰係数 14.9',
    '指数減衰波・減衰係数 15.0',
    '指数減衰波・減衰係数 15.1',
    '指数減衰波・減衰係数 15.2',
    '指数減衰波・減衰係数 15.3',
    '指数減衰波・減衰係数 15.4',
    '指数減衰波・減衰係数 15.5',
    '指数減衰波・減衰係数 15.6',
    '指数減衰波・減衰係数 15.7',
    '指数減衰波・減衰係数 15.8',
    '指数減衰波・減衰係数 15.9',
    '指数減衰波・減衰係数 16.0',
    '指数減衰波・減衰係数 16.1',
    '指数減衰波・減衰係数 16.2',
    '指数減衰波・減衰係数 16.3',
    '指数減衰波・減衰係数 16.4',
    '指数減衰波・減衰係数 16.5',
    '指数減衰波・減衰係数 16.6',
    '指数減衰波・減衰係数 16.7',
    '指数減衰波・減衰係数 16.8',
    '指数減衰波・減衰係数 16.9',
    '指数減衰波・減衰係数 17.0',
    '指数減衰波・減衰係数 17.1',
    '指数減衰波・減衰係数 17.2',
    '指数減衰波・減衰係数 17.3',
    '指数減衰波・減衰係数 17.4',
    '指数減衰波・減衰係数 17.5',
    '指数減衰波・減衰係数 17.6',
    '指数減衰波・減衰係数 17.7',
    '指数減衰波・減衰係数 17.8',
    '指数減衰波・減衰係数 17.9',
    '指数減衰波・減衰係数 18.0',
    '指数減衰波・減衰係数 18.1',
    '指数減衰波・減衰係数 18.2',
    '指数減衰波・減衰係数 18.3',
    '指数減衰波・減衰係数 18.4',
    '指数減衰波・減衰係数 18.5',
    '指数減衰波・減衰係数 18.6',
    '指数減衰波・減衰係数 18.7',
    '指数減衰波・減衰係数 18.8',
    '指数減衰波・減衰係数 18.9',
    '指数減衰波・減衰係数 19.0',
    '指数減衰波・減衰係数 19.1',
    '指数減衰波・減衰係数 19.2',
    '指数減衰波・減衰係数 19.3',
    '指数減衰波・減衰係数 19.4',
    '指数減衰波・減衰係数 19.5',
    '指数減衰波・減衰係数 19.6',
    '指数減衰波・減衰係数 19.7',
    '指数減衰波・減衰係数 19.8',
    '指数減衰波・減衰係数 19.9',
    '指数減衰波・減衰係数 20.0',
    '指数減衰波・減衰係数 20.1',
    '指数減衰波・減衰係数 20.2',
    '指数減衰波・減衰係数 20.3',
    '指数減衰波・減衰係数 20.4',
    '指数減衰波・減衰係数 20.5',
    '指数減衰波・減衰係数 20.6',
    '指数減衰波・減衰係数 20.7',
    '指数減衰波・減衰係数 20.8',
    '指数減衰波・減衰係数 20.9',
    '指数減衰波・減衰係数 21.0',
    '指数減衰波・減衰係数 21.1',
    '指数減衰波・減衰係数 21.2',
    '指数減衰波・減衰係数 21.3',
    '指数減衰波・減衰係数 21.4',
    '指数減衰波・減衰係数 21.5',
    '指数減衰波・減衰係数 21.6',
    '指数減衰波・減衰係数 21.7',
    '指数減衰波・減衰係数 21.8',
    '指数減衰波・減衰係数 21.9',
    '指数減衰波・減衰係数 22.0',
    '指数減衰波・減衰係数 22.1',
    '指数減衰波・減衰係数 22.2',
    '指数減衰波・減衰係数 22.3',
    '指数減衰波・減衰係数 22.4',
    '指数減衰波・減衰係数 22.5',
    '指数減衰波・減衰係数 22.6',
    '指数減衰波・減衰係数 22.7',
    '指数減衰波・減衰係数 22.8',
    '指数減衰波・減衰係数 22.9',
    '指数減衰波・減衰係数 23.0',
    '指数減衰波・減衰係数 23.1',
    '指数減衰波・減衰係数 23.2',
    '指数減衰波・減衰係数 23.3',
    '指数減衰波・減衰係数 23.4',
    '指数減衰波・減衰係数 23.5',
    '指数減衰波・減衰係数 23.6',
    '指数減衰波・減衰係数 23.7',
    '指数減衰波・減衰係数 23.8',
    '指数減衰波・減衰係数 23.9',
    '指数減衰波・減衰係数 24.0',
    '指数減衰波・減衰係数 24.1',
    '指数減衰波・減衰係数 24.2',
    '指数減衰波・減衰係数 24.3',
    '指数減衰波・減衰係数 24.4',
    '指数減衰波・減衰係数 24.5',
    '指数減衰波・減衰係数 24.6',
    '指数減衰波・減衰係数 24.7',
    '指数減衰波・減衰係数 24.8',
    '指数減衰波・減衰係数 24.9',
    '指数減衰波・減衰係数 25.0',
    '指数減衰波・減衰係数 25.1',
    '指数減衰波・減衰係数 25.2',
    '指数減衰波・減衰係数 25.3',
    '指数減衰波・減衰係数 25.4',
    '指数減衰波・減衰係数 25.5',
    '指数減衰波・減衰係数 25.6',
    '指数減衰波・減衰係数 25.7',
    '指数減衰波・減衰係数 25.8',
    '指数減衰波・減衰係数 25.9',
    '指数減衰波・減衰係数 26.0',
    '指数減衰波・減衰係数 26.1',
    '指数減衰波・減衰係数 26.2',
    '指数減衰波・減衰係数 26.3',
    '指数減衰波・減衰係数 26.4',
    '指数減衰波・減衰係数 26.5',
    '指数減衰波・減衰係数 26.6',
    '指数減衰波・減衰係数 26.7',
    '指数減衰波・減衰係数 26.8',
    '指数減衰波・減衰係数 26.9',
    '指数減衰波・減衰係数 27.0',
    '指数減衰波・減衰係数 27.1',
    '指数減衰波・減衰係数 27.2',
    '指数減衰波・減衰係数 27.3',
    '指数減衰波・減衰係数 27.4',
    '指数減衰波・減衰係数 27.5',
    '指数減衰波・減衰係数 27.6',
    '指数減衰波・減衰係数 27.7',
    '指数減衰波・減衰係数 27.8',
    '指数減衰波・減衰係数 27.9',
    '指数減衰波・減衰係数 28.0',
    '指数減衰波・減衰係数 28.1',
    '指数減衰波・減衰係数 28.2',
    '指数減衰波・減衰係数 28.3',
    '指数減衰波・減衰係数 28.4',
    '指数減衰波・減衰係数 28.5',
    '指数減衰波・減衰係数 28.6',
    '指数減衰波・減衰係数 28.7',
    '指数減衰波・減衰係数 28.8',
    '指数減衰波・減衰係数 28.9',
    '指数減衰波・減衰係数 29.0',
    '指数減衰波・減衰係数 29.1',
    '指数減衰波・減衰係数 29.2',
    '指数減衰波・減衰係数 29.3',
    '指数減衰波・減衰係数 29.4',
    '指数減衰波・減衰係数 29.5',
    '指数減衰波・減衰係数 29.6',
    '指数減衰波・減衰係数 29.7',
    '指数減衰波・減衰係数 29.8',
    '指数減衰波・減衰係数 29.9',
    '指数減衰波・減衰係数 30.0',
    '指数減衰波・減衰係数 30.1',
    '指数減衰波・減衰係数 30.2',
    '指数減衰波・減衰係数 30.3',
    '指数減衰波・減衰係数 30.4',
    '指数減衰波・減衰係数 30.5',
    '指数減衰波・減衰係数 30.6',
    '指数減衰波・減衰係数 30.7',
    '指数減衰波・減衰係数 30.8',
    '指数減衰波・減衰係数 30.9',
    '指数減衰波・減衰係数 31.0',
    '指数減衰波・減衰係数 31.1',
    '指数減衰波・減衰係数 31.2',
    '指数減衰波・減衰係数 31.3',
    '指数減衰波・減衰係数 31.4',
    '指数減衰波・減衰係数 31.5',
    '指数減衰波・減衰係数 31.6',
    '指数減衰波・減衰係数 31.7',
    '指数減衰波・減衰係数 31.8',
    '指数減衰波・減衰係数 31.9',
    '指数減衰波・減衰係数 32.0',
    '指数減衰波・減衰係数 32.1',
    '指数減衰波・減衰係数 32.2',
    '指数減衰波・減衰係数 32.3',
    '指数減衰波・減衰係数 32.4',
    '指数減衰波・減衰係数 32.5',
    '指数減衰波・減衰係数 32.6',
    '指数減衰波・減衰係数 32.7',
    '指数減衰波・減衰係数 32.8',
    '指数減衰波・減衰係数 32.9',
    '指数減衰波・減衰係数 33.0',
    '指数減衰波・減衰係数 33.1',
    '指数減衰波・減衰係数 33.2',
    '指数減衰波・減衰係数 33.3',
    '指数減衰波・減衰係数 33.4',
    '指数減衰波・減衰係数 33.5',
    '指数減衰波・減衰係数 33.6',
    '指数減衰波・減衰係数 33.7',
    '指数減衰波・減衰係数 33.8',
    '指数減衰波・減衰係数 33.9',
    '指数減衰波・減衰係数 34.0',
    '指数減衰波・減衰係数 34.1',
    '指数減衰波・減衰係数 34.2',
    '指数減衰波・減衰係数 34.3',
    '指数減衰波・減衰係数 34.4',
    '指数減衰波・減衰係数 34.5',
    '指数減衰波・減衰係数 34.6',
    '指数減衰波・減衰係数 34.7',
    '指数減衰波・減衰係数 34.8',
    '指数減衰波・減衰係数 34.9',
    '指数減衰波・減衰係数 35.0',
    '指数減衰波・減衰係数 35.1',
    '指数減衰波・減衰係数 35.2',
    '指数減衰波・減衰係数 35.3',
    '指数減衰波・減衰係数 35.4',
    '指数減衰波・減衰係数 35.5',
    '指数減衰波・減衰係数 35.6',
    '指数減衰波・減衰係数 35.7',
    '指数減衰波・減衰係数 35.8',
    '指数減衰波・減衰係数 35.9',
    '指数減衰波・減衰係数 36.0',
    '指数減衰波・減衰係数 36.1',
    '指数減衰波・減衰係数 36.2',
    '指数減衰波・減衰係数 36.3',
    '指数減衰波・減衰係数 36.4',
    '指数減衰波・減衰係数 36.5',
    '指数減衰波・減衰係数 36.6',
    '指数減衰波・減衰係数 36.7',
    '指数減衰波・減衰係数 36.8',
    '指数減衰波・減衰係数 36.9',
    '指数減衰波・減衰係数 37.0',
    '指数減衰波・減衰係数 37.1',
    '指数減衰波・減衰係数 37.2',
    '指数減衰波・減衰係数 37.3',
    '指数減衰波・減衰係数 37.4',
    '指数減衰波・減衰係数 37.5',
    '指数減衰波・減衰係数 37.6',
    '指数減衰波・減衰係数 37.7',
    '指数減衰波・減衰係数 37.8',
    '指数減衰波・減衰係数 37.9',
    '指数減衰波・減衰係数 38.0',
    '指数減衰波・減衰係数 38.1',
    '指数減衰波・減衰係数 38.2',
    '指数減衰波・減衰係数 38.3',
    '指数減衰波・減衰係数 38.4',
    '指数減衰波・減衰係数 38.5',
    '指数減衰波・減衰係数 38.6',
    '指数減衰波・減衰係数 38.7',
    '指数減衰波・減衰係数 38.8',
    '指数減衰波・減衰係数 38.9',
    '指数減衰波・減衰係数 39.0',
    '指数減衰波・減衰係数 39.1',
    '指数減衰波・減衰係数 39.2',
    '指数減衰波・減衰係数 39.3',
    '指数減衰波・減衰係数 39.4',
    '指数減衰波・減衰係数 39.5',
    '指数減衰波・減衰係数 39.6',
    '指数減衰波・減衰係数 39.7',
    '指数減衰波・減衰係数 39.8',
    '指数減衰波・減衰係数 39.9',
    '指数減衰波・減衰係数 40.0',
    '指数減衰波・減衰係数 40.1',
    '指数減衰波・減衰係数 40.2',
    '指数減衰波・減衰係数 40.3',
    '指数減衰波・減衰係数 40.4',
    '指数減衰波・減衰係数 40.5',
    '指数減衰波・減衰係数 40.6',
    '指数減衰波・減衰係数 40.7',
    '指数減衰波・減衰係数 40.8',
    '指数減衰波・減衰係数 40.9',
    '指数減衰波・減衰係数 41.0',
    '指数減衰波・減衰係数 41.1',
    '指数減衰波・減衰係数 41.2',
    '指数減衰波・減衰係数 41.3',
    '指数減衰波・減衰係数 41.4',
    '指数減衰波・減衰係数 41.5',
    '指数減衰波・減衰係数 41.6',
    '指数減衰波・減衰係数 41.7',
    '指数減衰波・減衰係数 41.8',
    '指数減衰波・減衰係数 41.9',
    '指数減衰波・減衰係数 42.0',
    '指数減衰波・減衰係数 42.1',
    '指数減衰波・減衰係数 42.2',
    '指数減衰波・減衰係数 42.3',
    '指数減衰波・減衰係数 42.4',
    '指数減衰波・減衰係数 42.5',
    '指数減衰波・減衰係数 42.6',
    '指数減衰波・減衰係数 42.7',
    '指数減衰波・減衰係数 42.8',
    '指数減衰波・減衰係数 42.9',
    '指数減衰波・減衰係数 43.0',
    '指数減衰波・減衰係数 43.1',
    '指数減衰波・減衰係数 43.2',
    '指数減衰波・減衰係数 43.3',
    '指数減衰波・減衰係数 43.4',
    '指数減衰波・減衰係数 43.5',
    '指数減衰波・減衰係数 43.6',
    '指数減衰波・減衰係数 43.7',
    '指数減衰波・減衰係数 43.8',
    '指数減衰波・減衰係数 43.9',
    '指数減衰波・減衰係数 44.0',
    '指数減衰波・減衰係数 44.1',
    '指数減衰波・減衰係数 44.2',
    '指数減衰波・減衰係数 44.3',
    '指数減衰波・減衰係数 44.4',
    '指数減衰波・減衰係数 44.5',
    '指数減衰波・減衰係数 44.6',
    '指数減衰波・減衰係数 44.7',
    '指数減衰波・減衰係数 44.8',
    '指数減衰波・減衰係数 44.9',
    '指数減衰波・減衰係数 45.0',
    '指数減衰波・減衰係数 45.1',
    '指数減衰波・減衰係数 45.2',
    '指数減衰波・減衰係数 45.3',
    '指数減衰波・減衰係数 45.4',
    '指数減衰波・減衰係数 45.5',
    '指数減衰波・減衰係数 45.6',
    '指数減衰波・減衰係数 45.7',
    '指数減衰波・減衰係数 45.8',
    '指数減衰波・減衰係数 45.9',
    '指数減衰波・減衰係数 46.0',
    '指数減衰波・減衰係数 46.1',
    '指数減衰波・減衰係数 46.2',
    '指数減衰波・減衰係数 46.3',
    '指数減衰波・減衰係数 46.4',
    '指数減衰波・減衰係数 46.5',
    '指数減衰波・減衰係数 46.6',
    '指数減衰波・減衰係数 46.7',
    '指数減衰波・減衰係数 46.8',
    '指数減衰波・減衰係数 46.9',
    '指数減衰波・減衰係数 47.0',
    '指数減衰波・減衰係数 47.1',
    '指数減衰波・減衰係数 47.2',
    '指数減衰波・減衰係数 47.3',
    '指数減衰波・減衰係数 47.4',
    '指数減衰波・減衰係数 47.5',
    '指数減衰波・減衰係数 47.6',
    '指数減衰波・減衰係数 47.7',
    '指数減衰波・減衰係数 47.8',
    '指数減衰波・減衰係数 47.9',
    '指数減衰波・減衰係数 48.0',
    '指数減衰波・減衰係数 48.1',
    '指数減衰波・減衰係数 48.2',
    '指数減衰波・減衰係数 48.3',
    '指数減衰波・減衰係数 48.4',
    '指数減衰波・減衰係数 48.5',
    '指数減衰波・減衰係数 48.6',
    '指数減衰波・減衰係数 48.7',
    '指数減衰波・減衰係数 48.8',
    '指数減衰波・減衰係数 48.9',
    '指数減衰波・減衰係数 49.0',
    '指数上昇波・上昇係数 0.1',
    '指数上昇波・上昇係数 0.2',
    '指数上昇波・上昇係数 0.3',
    '指数上昇波・上昇係数 0.4',
    '指数上昇波・上昇係数 0.5',
    '指数上昇波・上昇係数 0.6',
    '指数上昇波・上昇係数 0.7',
    '指数上昇波・上昇係数 0.8',
    '指数上昇波・上昇係数 0.9',
    '指数上昇波・上昇係数 1.0',
    '指数上昇波・上昇係数 1.1',
    '指数上昇波・上昇係数 1.2',
    '指数上昇波・上昇係数 1.3',
    '指数上昇波・上昇係数 1.4',
    '指数上昇波・上昇係数 1.5',
    '指数上昇波・上昇係数 1.6',
    '指数上昇波・上昇係数 1.7',
    '指数上昇波・上昇係数 1.8',
    '指数上昇波・上昇係数 1.9',
    '指数上昇波・上昇係数 2.0',
    '指数上昇波・上昇係数 2.1',
    '指数上昇波・上昇係数 2.2',
    '指数上昇波・上昇係数 2.3',
    '指数上昇波・上昇係数 2.4',
    '指数上昇波・上昇係数 2.5',
    '指数上昇波・上昇係数 2.6',
    '指数上昇波・上昇係数 2.7',
    '指数上昇波・上昇係数 2.8',
    '指数上昇波・上昇係数 2.9',
    '指数上昇波・上昇係数 3.0',
    '指数上昇波・上昇係数 3.1',
    '指数上昇波・上昇係数 3.2',
    '指数上昇波・上昇係数 3.3',
    '指数上昇波・上昇係数 3.4',
    '指数上昇波・上昇係数 3.5',
    '指数上昇波・上昇係数 3.6',
    '指数上昇波・上昇係数 3.7',
    '指数上昇波・上昇係数 3.8',
    '指数上昇波・上昇係数 3.9',
    '指数上昇波・上昇係数 4.0',
    '指数上昇波・上昇係数 4.1',
    '指数上昇波・上昇係数 4.2',
    '指数上昇波・上昇係数 4.3',
    '指数上昇波・上昇係数 4.4',
    '指数上昇波・上昇係数 4.5',
    '指数上昇波・上昇係数 4.6',
    '指数上昇波・上昇係数 4.7',
    '指数上昇波・上昇係数 4.8',
    '指数上昇波・上昇係数 4.9',
    '指数上昇波・上昇係数 5.0',
    '指数上昇波・上昇係数 5.1',
    '指数上昇波・上昇係数 5.2',
    '指数上昇波・上昇係数 5.3',
    '指数上昇波・上昇係数 5.4',
    '指数上昇波・上昇係数 5.5',
    '指数上昇波・上昇係数 5.6',
    '指数上昇波・上昇係数 5.7',
    '指数上昇波・上昇係数 5.8',
    '指数上昇波・上昇係数 5.9',
    '指数上昇波・上昇係数 6.0',
    '指数上昇波・上昇係数 6.1',
    '指数上昇波・上昇係数 6.2',
    '指数上昇波・上昇係数 6.3',
    '指数上昇波・上昇係数 6.4',
    '指数上昇波・上昇係数 6.5',
    '指数上昇波・上昇係数 6.6',
    '指数上昇波・上昇係数 6.7',
    '指数上昇波・上昇係数 6.8',
    '指数上昇波・上昇係数 6.9',
    '指数上昇波・上昇係数 7.0',
    '指数上昇波・上昇係数 7.1',
    '指数上昇波・上昇係数 7.2',
    '指数上昇波・上昇係数 7.3',
    '指数上昇波・上昇係数 7.4',
    '指数上昇波・上昇係数 7.5',
    '指数上昇波・上昇係数 7.6',
    '指数上昇波・上昇係数 7.7',
    '指数上昇波・上昇係数 7.8',
    '指数上昇波・上昇係数 7.9',
    '指数上昇波・上昇係数 8.0',
    '指数上昇波・上昇係数 8.1',
    '指数上昇波・上昇係数 8.2',
    '指数上昇波・上昇係数 8.3',
    '指数上昇波・上昇係数 8.4',
    '指数上昇波・上昇係数 8.5',
    '指数上昇波・上昇係数 8.6',
    '指数上昇波・上昇係数 8.7',
    '指数上昇波・上昇係数 8.8',
    '指数上昇波・上昇係数 8.9',
    '指数上昇波・上昇係数 9.0',
    '指数上昇波・上昇係数 9.1',
    '指数上昇波・上昇係数 9.2',
    '指数上昇波・上昇係数 9.3',
    '指数上昇波・上昇係数 9.4',
    '指数上昇波・上昇係数 9.5',
    '指数上昇波・上昇係数 9.6',
    '指数上昇波・上昇係数 9.7',
    '指数上昇波・上昇係数 9.8',
    '指数上昇波・上昇係数 9.9',
    '指数上昇波・上昇係数 10.0',
    '指数上昇波・上昇係数 10.1',
    '指数上昇波・上昇係数 10.2',
    '指数上昇波・上昇係数 10.3',
    '指数上昇波・上昇係数 10.4',
    '指数上昇波・上昇係数 10.5',
    '指数上昇波・上昇係数 10.6',
    '指数上昇波・上昇係数 10.7',
    '指数上昇波・上昇係数 10.8',
    '指数上昇波・上昇係数 10.9',
    '指数上昇波・上昇係数 11.0',
    '指数上昇波・上昇係数 11.1',
    '指数上昇波・上昇係数 11.2',
    '指数上昇波・上昇係数 11.3',
    '指数上昇波・上昇係数 11.4',
    '指数上昇波・上昇係数 11.5',
    '指数上昇波・上昇係数 11.6',
    '指数上昇波・上昇係数 11.7',
    '指数上昇波・上昇係数 11.8',
    '指数上昇波・上昇係数 11.9',
    '指数上昇波・上昇係数 12.0',
    '指数上昇波・上昇係数 12.1',
    '指数上昇波・上昇係数 12.2',
    '指数上昇波・上昇係数 12.3',
    '指数上昇波・上昇係数 12.4',
    '指数上昇波・上昇係数 12.5',
    '指数上昇波・上昇係数 12.6',
    '指数上昇波・上昇係数 12.7',
    '指数上昇波・上昇係数 12.8',
    '指数上昇波・上昇係数 12.9',
    '指数上昇波・上昇係数 13.0',
    '指数上昇波・上昇係数 13.1',
    '指数上昇波・上昇係数 13.2',
    '指数上昇波・上昇係数 13.3',
    '指数上昇波・上昇係数 13.4',
    '指数上昇波・上昇係数 13.5',
    '指数上昇波・上昇係数 13.6',
    '指数上昇波・上昇係数 13.7',
    '指数上昇波・上昇係数 13.8',
    '指数上昇波・上昇係数 13.9',
    '指数上昇波・上昇係数 14.0',
    '指数上昇波・上昇係数 14.1',
    '指数上昇波・上昇係数 14.2',
    '指数上昇波・上昇係数 14.3',
    '指数上昇波・上昇係数 14.4',
    '指数上昇波・上昇係数 14.5',
    '指数上昇波・上昇係数 14.6',
    '指数上昇波・上昇係数 14.7',
    '指数上昇波・上昇係数 14.8',
    '指数上昇波・上昇係数 14.9',
    '指数上昇波・上昇係数 15.0',
    '指数上昇波・上昇係数 15.1',
    '指数上昇波・上昇係数 15.2',
    '指数上昇波・上昇係数 15.3',
    '指数上昇波・上昇係数 15.4',
    '指数上昇波・上昇係数 15.5',
    '指数上昇波・上昇係数 15.6',
    '指数上昇波・上昇係数 15.7',
    '指数上昇波・上昇係数 15.8',
    '指数上昇波・上昇係数 15.9',
    '指数上昇波・上昇係数 16.0',
    '指数上昇波・上昇係数 16.1',
    '指数上昇波・上昇係数 16.2',
    '指数上昇波・上昇係数 16.3',
    '指数上昇波・上昇係数 16.4',
    '指数上昇波・上昇係数 16.5',
    '指数上昇波・上昇係数 16.6',
    '指数上昇波・上昇係数 16.7',
    '指数上昇波・上昇係数 16.8',
    '指数上昇波・上昇係数 16.9',
    '指数上昇波・上昇係数 17.0',
    '指数上昇波・上昇係数 17.1',
    '指数上昇波・上昇係数 17.2',
    '指数上昇波・上昇係数 17.3',
    '指数上昇波・上昇係数 17.4',
    '指数上昇波・上昇係数 17.5',
    '指数上昇波・上昇係数 17.6',
    '指数上昇波・上昇係数 17.7',
    '指数上昇波・上昇係数 17.8',
    '指数上昇波・上昇係数 17.9',
    '指数上昇波・上昇係数 18.0',
    '指数上昇波・上昇係数 18.1',
    '指数上昇波・上昇係数 18.2',
    '指数上昇波・上昇係数 18.3',
    '指数上昇波・上昇係数 18.4',
    '指数上昇波・上昇係数 18.5',
    '指数上昇波・上昇係数 18.6',
    '指数上昇波・上昇係数 18.7',
    '指数上昇波・上昇係数 18.8',
    '指数上昇波・上昇係数 18.9',
    '指数上昇波・上昇係数 19.0',
    '指数上昇波・上昇係数 19.1',
    '指数上昇波・上昇係数 19.2',
    '指数上昇波・上昇係数 19.3',
    '指数上昇波・上昇係数 19.4',
    '指数上昇波・上昇係数 19.5',
    '指数上昇波・上昇係数 19.6',
    '指数上昇波・上昇係数 19.7',
    '指数上昇波・上昇係数 19.8',
    '指数上昇波・上昇係数 19.9',
    '指数上昇波・上昇係数 20.0',
    '指数上昇波・上昇係数 20.1',
    '指数上昇波・上昇係数 20.2',
    '指数上昇波・上昇係数 20.3',
    '指数上昇波・上昇係数 20.4',
    '指数上昇波・上昇係数 20.5',
    '指数上昇波・上昇係数 20.6',
    '指数上昇波・上昇係数 20.7',
    '指数上昇波・上昇係数 20.8',
    '指数上昇波・上昇係数 20.9',
    '指数上昇波・上昇係数 21.0',
    '指数上昇波・上昇係数 21.1',
    '指数上昇波・上昇係数 21.2',
    '指数上昇波・上昇係数 21.3',
    '指数上昇波・上昇係数 21.4',
    '指数上昇波・上昇係数 21.5',
    '指数上昇波・上昇係数 21.6',
    '指数上昇波・上昇係数 21.7',
    '指数上昇波・上昇係数 21.8',
    '指数上昇波・上昇係数 21.9',
    '指数上昇波・上昇係数 22.0',
    '指数上昇波・上昇係数 22.1',
    '指数上昇波・上昇係数 22.2',
    '指数上昇波・上昇係数 22.3',
    '指数上昇波・上昇係数 22.4',
    '指数上昇波・上昇係数 22.5',
    '指数上昇波・上昇係数 22.6',
    '指数上昇波・上昇係数 22.7',
    '指数上昇波・上昇係数 22.8',
    '指数上昇波・上昇係数 22.9',
    '指数上昇波・上昇係数 23.0',
    '指数上昇波・上昇係数 23.1',
    '指数上昇波・上昇係数 23.2',
    '指数上昇波・上昇係数 23.3',
    '指数上昇波・上昇係数 23.4',
    '指数上昇波・上昇係数 23.5',
    '指数上昇波・上昇係数 23.6',
    '指数上昇波・上昇係数 23.7',
    '指数上昇波・上昇係数 23.8',
    '指数上昇波・上昇係数 23.9',
    '指数上昇波・上昇係数 24.0',
    '指数上昇波・上昇係数 24.1',
    '指数上昇波・上昇係数 24.2',
    '指数上昇波・上昇係数 24.3',
    '指数上昇波・上昇係数 24.4',
    '指数上昇波・上昇係数 24.5',
    '指数上昇波・上昇係数 24.6',
    '指数上昇波・上昇係数 24.7',
    '指数上昇波・上昇係数 24.8',
    '指数上昇波・上昇係数 24.9',
    '指数上昇波・上昇係数 25.0',
    '指数上昇波・上昇係数 25.1',
    '指数上昇波・上昇係数 25.2',
    '指数上昇波・上昇係数 25.3',
    '指数上昇波・上昇係数 25.4',
    '指数上昇波・上昇係数 25.5',
    '指数上昇波・上昇係数 25.6',
    '指数上昇波・上昇係数 25.7',
    '指数上昇波・上昇係数 25.8',
    '指数上昇波・上昇係数 25.9',
    '指数上昇波・上昇係数 26.0',
    '指数上昇波・上昇係数 26.1',
    '指数上昇波・上昇係数 26.2',
    '指数上昇波・上昇係数 26.3',
    '指数上昇波・上昇係数 26.4',
    '指数上昇波・上昇係数 26.5',
    '指数上昇波・上昇係数 26.6',
    '指数上昇波・上昇係数 26.7',
    '指数上昇波・上昇係数 26.8',
    '指数上昇波・上昇係数 26.9',
    '指数上昇波・上昇係数 27.0',
    '指数上昇波・上昇係数 27.1',
    '指数上昇波・上昇係数 27.2',
    '指数上昇波・上昇係数 27.3',
    '指数上昇波・上昇係数 27.4',
    '指数上昇波・上昇係数 27.5',
    '指数上昇波・上昇係数 27.6',
    '指数上昇波・上昇係数 27.7',
    '指数上昇波・上昇係数 27.8',
    '指数上昇波・上昇係数 27.9',
    '指数上昇波・上昇係数 28.0',
    '指数上昇波・上昇係数 28.1',
    '指数上昇波・上昇係数 28.2',
    '指数上昇波・上昇係数 28.3',
    '指数上昇波・上昇係数 28.4',
    '指数上昇波・上昇係数 28.5',
    '指数上昇波・上昇係数 28.6',
    '指数上昇波・上昇係数 28.7',
    '指数上昇波・上昇係数 28.8',
    '指数上昇波・上昇係数 28.9',
    '指数上昇波・上昇係数 29.0',
    '指数上昇波・上昇係数 29.1',
    '指数上昇波・上昇係数 29.2',
    '指数上昇波・上昇係数 29.3',
    '指数上昇波・上昇係数 29.4',
    '指数上昇波・上昇係数 29.5',
    '指数上昇波・上昇係数 29.6',
    '指数上昇波・上昇係数 29.7',
    '指数上昇波・上昇係数 29.8',
    '指数上昇波・上昇係数 29.9',
    '指数上昇波・上昇係数 30.0',
    '指数上昇波・上昇係数 30.1',
    '指数上昇波・上昇係数 30.2',
    '指数上昇波・上昇係数 30.3',
    '指数上昇波・上昇係数 30.4',
    '指数上昇波・上昇係数 30.5',
    '指数上昇波・上昇係数 30.6',
    '指数上昇波・上昇係数 30.7',
    '指数上昇波・上昇係数 30.8',
    '指数上昇波・上昇係数 30.9',
    '指数上昇波・上昇係数 31.0',
    '指数上昇波・上昇係数 31.1',
    '指数上昇波・上昇係数 31.2',
    '指数上昇波・上昇係数 31.3',
    '指数上昇波・上昇係数 31.4',
    '指数上昇波・上昇係数 31.5',
    '指数上昇波・上昇係数 31.6',
    '指数上昇波・上昇係数 31.7',
    '指数上昇波・上昇係数 31.8',
    '指数上昇波・上昇係数 31.9',
    '指数上昇波・上昇係数 32.0',
    '指数上昇波・上昇係数 32.1',
    '指数上昇波・上昇係数 32.2',
    '指数上昇波・上昇係数 32.3',
    '指数上昇波・上昇係数 32.4',
    '指数上昇波・上昇係数 32.5',
    '指数上昇波・上昇係数 32.6',
    '指数上昇波・上昇係数 32.7',
    '指数上昇波・上昇係数 32.8',
    '指数上昇波・上昇係数 32.9',
    '指数上昇波・上昇係数 33.0',
    '指数上昇波・上昇係数 33.1',
    '指数上昇波・上昇係数 33.2',
    '指数上昇波・上昇係数 33.3',
    '指数上昇波・上昇係数 33.4',
    '指数上昇波・上昇係数 33.5',
    '指数上昇波・上昇係数 33.6',
    '指数上昇波・上昇係数 33.7',
    '指数上昇波・上昇係数 33.8',
    '指数上昇波・上昇係数 33.9',
    '指数上昇波・上昇係数 34.0',
    '指数上昇波・上昇係数 34.1',
    '指数上昇波・上昇係数 34.2',
    '指数上昇波・上昇係数 34.3',
    '指数上昇波・上昇係数 34.4',
    '指数上昇波・上昇係数 34.5',
    '指数上昇波・上昇係数 34.6',
    '指数上昇波・上昇係数 34.7',
    '指数上昇波・上昇係数 34.8',
    '指数上昇波・上昇係数 34.9',
    '指数上昇波・上昇係数 35.0',
    '指数上昇波・上昇係数 35.1',
    '指数上昇波・上昇係数 35.2',
    '指数上昇波・上昇係数 35.3',
    '指数上昇波・上昇係数 35.4',
    '指数上昇波・上昇係数 35.5',
    '指数上昇波・上昇係数 35.6',
    '指数上昇波・上昇係数 35.7',
    '指数上昇波・上昇係数 35.8',
    '指数上昇波・上昇係数 35.9',
    '指数上昇波・上昇係数 36.0',
    '指数上昇波・上昇係数 36.1',
    '指数上昇波・上昇係数 36.2',
    '指数上昇波・上昇係数 36.3',
    '指数上昇波・上昇係数 36.4',
    '指数上昇波・上昇係数 36.5',
    '指数上昇波・上昇係数 36.6',
    '指数上昇波・上昇係数 36.7',
    '指数上昇波・上昇係数 36.8',
    '指数上昇波・上昇係数 36.9',
    '指数上昇波・上昇係数 37.0',
    '指数上昇波・上昇係数 37.1',
    '指数上昇波・上昇係数 37.2',
    '指数上昇波・上昇係数 37.3',
    '指数上昇波・上昇係数 37.4',
    '指数上昇波・上昇係数 37.5',
    '指数上昇波・上昇係数 37.6',
    '指数上昇波・上昇係数 37.7',
    '指数上昇波・上昇係数 37.8',
    '指数上昇波・上昇係数 37.9',
    '指数上昇波・上昇係数 38.0',
    '指数上昇波・上昇係数 38.1',
    '指数上昇波・上昇係数 38.2',
    '指数上昇波・上昇係数 38.3',
    '指数上昇波・上昇係数 38.4',
    '指数上昇波・上昇係数 38.5',
    '指数上昇波・上昇係数 38.6',
    '指数上昇波・上昇係数 38.7',
    '指数上昇波・上昇係数 38.8',
    '指数上昇波・上昇係数 38.9',
    '指数上昇波・上昇係数 39.0',
    '指数上昇波・上昇係数 39.1',
    '指数上昇波・上昇係数 39.2',
    '指数上昇波・上昇係数 39.3',
    '指数上昇波・上昇係数 39.4',
    '指数上昇波・上昇係数 39.5',
    '指数上昇波・上昇係数 39.6',
    '指数上昇波・上昇係数 39.7',
    '指数上昇波・上昇係数 39.8',
    '指数上昇波・上昇係数 39.9',
    '指数上昇波・上昇係数 40.0',
    '指数上昇波・上昇係数 40.1',
    '指数上昇波・上昇係数 40.2',
    '指数上昇波・上昇係数 40.3',
    '指数上昇波・上昇係数 40.4',
    '指数上昇波・上昇係数 40.5',
    '指数上昇波・上昇係数 40.6',
    '指数上昇波・上昇係数 40.7',
    '指数上昇波・上昇係数 40.8',
    '指数上昇波・上昇係数 40.9',
    '指数上昇波・上昇係数 41.0',
    '指数上昇波・上昇係数 41.1',
    '指数上昇波・上昇係数 41.2',
    '指数上昇波・上昇係数 41.3',
    '指数上昇波・上昇係数 41.4',
    '指数上昇波・上昇係数 41.5',
    '指数上昇波・上昇係数 41.6',
    '指数上昇波・上昇係数 41.7',
    '指数上昇波・上昇係数 41.8',
    '指数上昇波・上昇係数 41.9',
    '指数上昇波・上昇係数 42.0',
    '指数上昇波・上昇係数 42.1',
    '指数上昇波・上昇係数 42.2',
    '指数上昇波・上昇係数 42.3',
    '指数上昇波・上昇係数 42.4',
    '指数上昇波・上昇係数 42.5',
    '指数上昇波・上昇係数 42.6',
    '指数上昇波・上昇係数 42.7',
    '指数上昇波・上昇係数 42.8',
    '指数上昇波・上昇係数 42.9',
    '指数上昇波・上昇係数 43.0',
    '指数上昇波・上昇係数 43.1',
    '指数上昇波・上昇係数 43.2',
    '指数上昇波・上昇係数 43.3',
    '指数上昇波・上昇係数 43.4',
    '指数上昇波・上昇係数 43.5',
    '指数上昇波・上昇係数 43.6',
    '指数上昇波・上昇係数 43.7',
    '指数上昇波・上昇係数 43.8',
    '指数上昇波・上昇係数 43.9',
    '指数上昇波・上昇係数 44.0',
    '指数上昇波・上昇係数 44.1',
    '指数上昇波・上昇係数 44.2',
    '指数上昇波・上昇係数 44.3',
    '指数上昇波・上昇係数 44.4',
    '指数上昇波・上昇係数 44.5',
    '指数上昇波・上昇係数 44.6',
    '指数上昇波・上昇係数 44.7',
    '指数上昇波・上昇係数 44.8',
    '指数上昇波・上昇係数 44.9',
    '指数上昇波・上昇係数 45.0',
    '指数上昇波・上昇係数 45.1',
    '指数上昇波・上昇係数 45.2',
    '指数上昇波・上昇係数 45.3',
    '指数上昇波・上昇係数 45.4',
    '指数上昇波・上昇係数 45.5',
    '指数上昇波・上昇係数 45.6',
    '指数上昇波・上昇係数 45.7',
    '指数上昇波・上昇係数 45.8',
    '指数上昇波・上昇係数 45.9',
    '指数上昇波・上昇係数 46.0',
    '指数上昇波・上昇係数 46.1',
    '指数上昇波・上昇係数 46.2',
    '指数上昇波・上昇係数 46.3',
    '指数上昇波・上昇係数 46.4',
    '指数上昇波・上昇係数 46.5',
    '指数上昇波・上昇係数 46.6',
    '指数上昇波・上昇係数 46.7',
    '指数上昇波・上昇係数 46.8',
    '指数上昇波・上昇係数 46.9',
    '指数上昇波・上昇係数 47.0',
    '指数上昇波・上昇係数 47.1',
    '指数上昇波・上昇係数 47.2',
    '指数上昇波・上昇係数 47.3',
    '指数上昇波・上昇係数 47.4',
    '指数上昇波・上昇係数 47.5',
    '指数上昇波・上昇係数 47.6',
    '指数上昇波・上昇係数 47.7',
    '指数上昇波・上昇係数 47.8',
    '指数上昇波・上昇係数 47.9',
    '指数上昇波・上昇係数 48.0',
    '指数上昇波・上昇係数 48.1',
    '指数上昇波・上昇係数 48.2',
    '指数上昇波・上昇係数 48.3',
    '指数上昇波・上昇係数 48.4',
    '指数上昇波・上昇係数 48.5',
    '指数上昇波・上昇係数 48.6',
    '指数上昇波・上昇係数 48.7',
    '指数上昇波・上昇係数 48.8',
    '指数上昇波・上昇係数 48.9',
    '指数上昇波・上昇係数 49.0',
    'AM波・変調度 0.1%',
    'AM波・変調度 0.2%',
    'AM波・変調度 0.3%',
    'AM波・変調度 0.4%',
    'AM波・変調度 0.5%',
    'AM波・変調度 0.6%',
    'AM波・変調度 0.7%',
    'AM波・変調度 0.8%',
    'AM波・変調度 0.9%',
    'AM波・変調度 1.0%',
    'AM波・変調度 1.1%',
    'AM波・変調度 1.2%',
    'AM波・変調度 1.3%',
    'AM波・変調度 1.4%',
    'AM波・変調度 1.5%',
    'AM波・変調度 1.6%',
    'AM波・変調度 1.7%',
    'AM波・変調度 1.8%',
    'AM波・変調度 1.9%',
    'AM波・変調度 2.0%',
    'AM波・変調度 2.1%',
    'AM波・変調度 2.2%',
    'AM波・変調度 2.3%',
    'AM波・変調度 2.4%',
    'AM波・変調度 2.5%',
    'AM波・変調度 2.6%',
    'AM波・変調度 2.7%',
    'AM波・変調度 2.8%',
    'AM波・変調度 2.9%',
    'AM波・変調度 3.0%',
    'AM波・変調度 3.1%',
    'AM波・変調度 3.2%',
    'AM波・変調度 3.3%',
    'AM波・変調度 3.4%',
    'AM波・変調度 3.5%',
    'AM波・変調度 3.6%',
    'AM波・変調度 3.7%',
    'AM波・変調度 3.8%',
    'AM波・変調度 3.9%',
    'AM波・変調度 4.0%',
    'AM波・変調度 4.1%',
    'AM波・変調度 4.2%',
    'AM波・変調度 4.3%',
    'AM波・変調度 4.4%',
    'AM波・変調度 4.5%',
    'AM波・変調度 4.6%',
    'AM波・変調度 4.7%',
    'AM波・変調度 4.8%',
    'AM波・変調度 4.9%',
    'AM波・変調度 5.0%',
    'AM波・変調度 5.1%',
    'AM波・変調度 5.2%',
    'AM波・変調度 5.3%',
    'AM波・変調度 5.4%',
    'AM波・変調度 5.5%',
    'AM波・変調度 5.6%',
    'AM波・変調度 5.7%',
    'AM波・変調度 5.8%',
    'AM波・変調度 5.9%',
    'AM波・変調度 6.0%',
    'AM波・変調度 6.1%',
    'AM波・変調度 6.2%',
    'AM波・変調度 6.3%',
    'AM波・変調度 6.4%',
    'AM波・変調度 6.5%',
    'AM波・変調度 6.6%',
    'AM波・変調度 6.7%',
    'AM波・変調度 6.8%',
    'AM波・変調度 6.9%',
    'AM波・変調度 7.0%',
    'AM波・変調度 7.1%',
    'AM波・変調度 7.2%',
    'AM波・変調度 7.3%',
    'AM波・変調度 7.4%',
    'AM波・変調度 7.5%',
    'AM波・変調度 7.6%',
    'AM波・変調度 7.7%',
    'AM波・変調度 7.8%',
    'AM波・変調度 7.9%',
    'AM波・変調度 8.0%',
    'AM波・変調度 8.1%',
    'AM波・変調度 8.2%',
    'AM波・変調度 8.3%',
    'AM波・変調度 8.4%',
    'AM波・変調度 8.5%',
    'AM波・変調度 8.6%',
    'AM波・変調度 8.7%',
    'AM波・変調度 8.8%',
    'AM波・変調度 8.9%',
    'AM波・変調度 9.0%',
    'AM波・変調度 9.1%',
    'AM波・変調度 9.2%',
    'AM波・変調度 9.3%',
    'AM波・変調度 9.4%',
    'AM波・変調度 9.5%',
    'AM波・変調度 9.6%',
    'AM波・変調度 9.7%',
    'AM波・変調度 9.8%',
    'AM波・変調度 9.9%',
    'AM波・変調度 10.0%',
    'AM波・変調度 10.1%',
    'AM波・変調度 10.2%',
    'AM波・変調度 10.3%',
    'AM波・変調度 10.4%',
    'AM波・変調度 10.5%',
    'AM波・変調度 10.6%',
    'AM波・変調度 10.7%',
    'AM波・変調度 10.8%',
    'AM波・変調度 10.9%',
    'AM波・変調度 11.0%',
    'AM波・変調度 11.1%',
    'AM波・変調度 11.2%',
    'AM波・変調度 11.3%',
    'AM波・変調度 11.4%',
    'AM波・変調度 11.5%',
    'AM波・変調度 11.6%',
    'AM波・変調度 11.7%',
    'AM波・変調度 11.8%',
    'AM波・変調度 11.9%',
    'AM波・変調度 12.0%',
    'AM波・変調度 12.1%',
    'AM波・変調度 12.2%',
    'AM波・変調度 12.3%',
    'AM波・変調度 12.4%',
    'AM波・変調度 12.5%',
    'AM波・変調度 12.6%',
    'AM波・変調度 12.7%',
    'AM波・変調度 12.8%',
    'AM波・変調度 12.9%',
    'AM波・変調度 13.0%',
    'AM波・変調度 13.1%',
    'AM波・変調度 13.2%',
    'AM波・変調度 13.3%',
    'AM波・変調度 13.4%',
    'AM波・変調度 13.5%',
    'AM波・変調度 13.6%',
    'AM波・変調度 13.7%',
    'AM波・変調度 13.8%',
    'AM波・変調度 13.9%',
    'AM波・変調度 14.0%',
    'AM波・変調度 14.1%',
    'AM波・変調度 14.2%',
    'AM波・変調度 14.3%',
    'AM波・変調度 14.4%',
    'AM波・変調度 14.5%',
    'AM波・変調度 14.6%',
    'AM波・変調度 14.7%',
    'AM波・変調度 14.8%',
    'AM波・変調度 14.9%',
    'AM波・変調度 15.0%',
    'AM波・変調度 15.1%',
    'AM波・変調度 15.2%',
    'AM波・変調度 15.3%',
    'AM波・変調度 15.4%',
    'AM波・変調度 15.5%',
    'AM波・変調度 15.6%',
    'AM波・変調度 15.7%',
    'AM波・変調度 15.8%',
    'AM波・変調度 15.9%',
    'AM波・変調度 16.0%',
    'AM波・変調度 16.1%',
    'AM波・変調度 16.2%',
    'AM波・変調度 16.3%',
    'AM波・変調度 16.4%',
    'AM波・変調度 16.5%',
    'AM波・変調度 16.6%',
    'AM波・変調度 16.7%',
    'AM波・変調度 16.8%',
    'AM波・変調度 16.9%',
    'AM波・変調度 17.0%',
    'AM波・変調度 17.1%',
    'AM波・変調度 17.2%',
    'AM波・変調度 17.3%',
    'AM波・変調度 17.4%',
    'AM波・変調度 17.5%',
    'AM波・変調度 17.6%',
    'AM波・変調度 17.7%',
    'AM波・変調度 17.8%',
    'AM波・変調度 17.9%',
    'AM波・変調度 18.0%',
    'AM波・変調度 18.1%',
    'AM波・変調度 18.2%',
    'AM波・変調度 18.3%',
    'AM波・変調度 18.4%',
    'AM波・変調度 18.5%',
    'AM波・変調度 18.6%',
    'AM波・変調度 18.7%',
    'AM波・変調度 18.8%',
    'AM波・変調度 18.9%',
    'AM波・変調度 19.0%',
    'AM波・変調度 19.1%',
    'AM波・変調度 19.2%',
    'AM波・変調度 19.3%',
    'AM波・変調度 19.4%',
    'AM波・変調度 19.5%',
    'AM波・変調度 19.6%',
    'AM波・変調度 19.7%',
    'AM波・変調度 19.8%',
    'AM波・変調度 19.9%',
    'AM波・変調度 20.0%',
    'AM波・変調度 20.1%',
    'AM波・変調度 20.2%',
    'AM波・変調度 20.3%',
    'AM波・変調度 20.4%',
    'AM波・変調度 20.5%',
    'AM波・変調度 20.6%',
    'AM波・変調度 20.7%',
    'AM波・変調度 20.8%',
    'AM波・変調度 20.9%',
    'AM波・変調度 21.0%',
    'AM波・変調度 21.1%',
    'AM波・変調度 21.2%',
    'AM波・変調度 21.3%',
    'AM波・変調度 21.4%',
    'AM波・変調度 21.5%',
    'AM波・変調度 21.6%',
    'AM波・変調度 21.7%',
    'AM波・変調度 21.8%',
    'AM波・変調度 21.9%',
    'AM波・変調度 22.0%',
    'AM波・変調度 22.1%',
    'AM波・変調度 22.2%',
    'AM波・変調度 22.3%',
    'AM波・変調度 22.4%',
    'AM波・変調度 22.5%',
    'AM波・変調度 22.6%',
    'AM波・変調度 22.7%',
    'AM波・変調度 22.8%',
    'AM波・変調度 22.9%',
    'AM波・変調度 23.0%',
    'AM波・変調度 23.1%',
    'AM波・変調度 23.2%',
    'AM波・変調度 23.3%',
    'AM波・変調度 23.4%',
    'AM波・変調度 23.5%',
    'AM波・変調度 23.6%',
    'AM波・変調度 23.7%',
    'AM波・変調度 23.8%',
    'AM波・変調度 23.9%',
    'AM波・変調度 24.0%',
    'AM波・変調度 24.1%',
    'AM波・変調度 24.2%',
    'AM波・変調度 24.3%',
    'AM波・変調度 24.4%',
    'AM波・変調度 24.5%',
    'AM波・変調度 24.6%',
    'AM波・変調度 24.7%',
    'AM波・変調度 24.8%',
    'AM波・変調度 24.9%',
    'AM波・変調度 25.0%',
    'AM波・変調度 25.1%',
    'AM波・変調度 25.2%',
    'AM波・変調度 25.3%',
    'AM波・変調度 25.4%',
    'AM波・変調度 25.5%',
    'AM波・変調度 25.6%',
    'AM波・変調度 25.7%',
    'AM波・変調度 25.8%',
    'AM波・変調度 25.9%',
    'AM波・変調度 26.0%',
    'AM波・変調度 26.1%',
    'AM波・変調度 26.2%',
    'AM波・変調度 26.3%',
    'AM波・変調度 26.4%',
    'AM波・変調度 26.5%',
    'AM波・変調度 26.6%',
    'AM波・変調度 26.7%',
    'AM波・変調度 26.8%',
    'AM波・変調度 26.9%',
    'AM波・変調度 27.0%',
    'AM波・変調度 27.1%',
    'AM波・変調度 27.2%',
    'AM波・変調度 27.3%',
    'AM波・変調度 27.4%',
    'AM波・変調度 27.5%',
    'AM波・変調度 27.6%',
    'AM波・変調度 27.7%',
    'AM波・変調度 27.8%',
    'AM波・変調度 27.9%',
    'AM波・変調度 28.0%',
    'AM波・変調度 28.1%',
    'AM波・変調度 28.2%',
    'AM波・変調度 28.3%',
    'AM波・変調度 28.4%',
    'AM波・変調度 28.5%',
    'AM波・変調度 28.6%',
    'AM波・変調度 28.7%',
    'AM波・変調度 28.8%',
    'AM波・変調度 28.9%',
    'AM波・変調度 29.0%',
    'AM波・変調度 29.1%',
    'AM波・変調度 29.2%',
    'AM波・変調度 29.3%',
    'AM波・変調度 29.4%',
    'AM波・変調度 29.5%',
    'AM波・変調度 29.6%',
    'AM波・変調度 29.7%',
    'AM波・変調度 29.8%',
    'AM波・変調度 29.9%',
    'AM波・変調度 30.0%',
    'AM波・変調度 30.1%',
    'AM波・変調度 30.2%',
    'AM波・変調度 30.3%',
    'AM波・変調度 30.4%',
    'AM波・変調度 30.5%',
    'AM波・変調度 30.6%',
    'AM波・変調度 30.7%',
    'AM波・変調度 30.8%',
    'AM波・変調度 30.9%',
    'AM波・変調度 31.0%',
    'AM波・変調度 31.1%',
    'AM波・変調度 31.2%',
    'AM波・変調度 31.3%',
    'AM波・変調度 31.4%',
    'AM波・変調度 31.5%',
    'AM波・変調度 31.6%',
    'AM波・変調度 31.7%',
    'AM波・変調度 31.8%',
    'AM波・変調度 31.9%',
    'AM波・変調度 32.0%',
    'AM波・変調度 32.1%',
    'AM波・変調度 32.2%',
    'AM波・変調度 32.3%',
    'AM波・変調度 32.4%',
    'AM波・変調度 32.5%',
    'AM波・変調度 32.6%',
    'AM波・変調度 32.7%',
    'AM波・変調度 32.8%',
    'AM波・変調度 32.9%',
    'AM波・変調度 33.0%',
    'AM波・変調度 33.1%',
    'AM波・変調度 33.2%',
    'AM波・変調度 33.3%',
    'AM波・変調度 33.4%',
    'AM波・変調度 33.5%',
    'AM波・変調度 33.6%',
    'AM波・変調度 33.7%',
    'AM波・変調度 33.8%',
    'AM波・変調度 33.9%',
    'AM波・変調度 34.0%',
    'AM波・変調度 34.1%',
    'AM波・変調度 34.2%',
    'AM波・変調度 34.3%',
    'AM波・変調度 34.4%',
    'AM波・変調度 34.5%',
    'AM波・変調度 34.6%',
    'AM波・変調度 34.7%',
    'AM波・変調度 34.8%',
    'AM波・変調度 34.9%',
    'AM波・変調度 35.0%',
    'AM波・変調度 35.1%',
    'AM波・変調度 35.2%',
    'AM波・変調度 35.3%',
    'AM波・変調度 35.4%',
    'AM波・変調度 35.5%',
    'AM波・変調度 35.6%',
    'AM波・変調度 35.7%',
    'AM波・変調度 35.8%',
    'AM波・変調度 35.9%',
    'AM波・変調度 36.0%',
    'AM波・変調度 36.1%',
    'AM波・変調度 36.2%',
    'AM波・変調度 36.3%',
    'AM波・変調度 36.4%',
    'AM波・変調度 36.5%',
    'AM波・変調度 36.6%',
    'AM波・変調度 36.7%',
    'AM波・変調度 36.8%',
    'AM波・変調度 36.9%',
    'AM波・変調度 37.0%',
    'AM波・変調度 37.1%',
    'AM波・変調度 37.2%',
    'AM波・変調度 37.3%',
    'AM波・変調度 37.4%',
    'AM波・変調度 37.5%',
    'AM波・変調度 37.6%',
    'AM波・変調度 37.7%',
    'AM波・変調度 37.8%',
    'AM波・変調度 37.9%',
    'AM波・変調度 38.0%',
    'AM波・変調度 38.1%',
    'AM波・変調度 38.2%',
    'AM波・変調度 38.3%',
    'AM波・変調度 38.4%',
    'AM波・変調度 38.5%',
    'AM波・変調度 38.6%',
    'AM波・変調度 38.7%',
    'AM波・変調度 38.8%',
    'AM波・変調度 38.9%',
    'AM波・変調度 39.0%',
    'AM波・変調度 39.1%',
    'AM波・変調度 39.2%',
    'AM波・変調度 39.3%',
    'AM波・変調度 39.4%',
    'AM波・変調度 39.5%',
    'AM波・変調度 39.6%',
    'AM波・変調度 39.7%',
    'AM波・変調度 39.8%',
    'AM波・変調度 39.9%',
    'AM波・変調度 40.0%',
    'AM波・変調度 40.1%',
    'AM波・変調度 40.2%',
    'AM波・変調度 40.3%',
    'AM波・変調度 40.4%',
    'AM波・変調度 40.5%',
    'AM波・変調度 40.6%',
    'AM波・変調度 40.7%',
    'AM波・変調度 40.8%',
    'AM波・変調度 40.9%',
    'AM波・変調度 41.0%',
    'AM波・変調度 41.1%',
    'AM波・変調度 41.2%',
    'AM波・変調度 41.3%',
    'AM波・変調度 41.4%',
    'AM波・変調度 41.5%',
    'AM波・変調度 41.6%',
    'AM波・変調度 41.7%',
    'AM波・変調度 41.8%',
    'AM波・変調度 41.9%',
    'AM波・変調度 42.0%',
    'AM波・変調度 42.1%',
    'AM波・変調度 42.2%',
    'AM波・変調度 42.3%',
    'AM波・変調度 42.4%',
    'AM波・変調度 42.5%',
    'AM波・変調度 42.6%',
    'AM波・変調度 42.7%',
    'AM波・変調度 42.8%',
    'AM波・変調度 42.9%',
    'AM波・変調度 43.0%',
    'AM波・変調度 43.1%',
    'AM波・変調度 43.2%',
    'AM波・変調度 43.3%',
    'AM波・変調度 43.4%',
    'AM波・変調度 43.5%',
    'AM波・変調度 43.6%',
    'AM波・変調度 43.7%',
    'AM波・変調度 43.8%',
    'AM波・変調度 43.9%',
    'AM波・変調度 44.0%',
    'AM波・変調度 44.1%',
    'AM波・変調度 44.2%',
    'AM波・変調度 44.3%',
    'AM波・変調度 44.4%',
    'AM波・変調度 44.5%',
    'AM波・変調度 44.6%',
    'AM波・変調度 44.7%',
    'AM波・変調度 44.8%',
    'AM波・変調度 44.9%',
    'AM波・変調度 45.0%',
    'AM波・変調度 45.1%',
    'AM波・変調度 45.2%',
    'AM波・変調度 45.3%',
    'AM波・変調度 45.4%',
    'AM波・変調度 45.5%',
    'AM波・変調度 45.6%',
    'AM波・変調度 45.7%',
    'AM波・変調度 45.8%',
    'AM波・変調度 45.9%',
    'AM波・変調度 46.0%',
    'AM波・変調度 46.1%',
    'AM波・変調度 46.2%',
    'AM波・変調度 46.3%',
    'AM波・変調度 46.4%',
    'AM波・変調度 46.5%',
    'AM波・変調度 46.6%',
    'AM波・変調度 46.7%',
    'AM波・変調度 46.8%',
    'AM波・変調度 46.9%',
    'AM波・変調度 47.0%',
    'AM波・変調度 47.1%',
    'AM波・変調度 47.2%',
    'AM波・変調度 47.3%',
    'AM波・変調度 47.4%',
    'AM波・変調度 47.5%',
    'AM波・変調度 47.6%',
    'AM波・変調度 47.7%',
    'AM波・変調度 47.8%',
    'AM波・変調度 47.9%',
    'AM波・変調度 48.0%',
    'AM波・変調度 48.1%',
    'AM波・変調度 48.2%',
    'AM波・変調度 48.3%',
    'AM波・変調度 48.4%',
    'AM波・変調度 48.5%',
    'AM波・変調度 48.6%',
    'AM波・変調度 48.7%',
    'AM波・変調度 48.8%',
    'AM波・変調度 48.9%',
    'AM波・変調度 49.0%',
    'FM波・変調指数 0.1',
    'FM波・変調指数 0.2',
    'FM波・変調指数 0.3',
    'FM波・変調指数 0.4',
    'FM波・変調指数 0.5',
    'FM波・変調指数 0.6',
    'FM波・変調指数 0.7',
    'FM波・変調指数 0.8',
    'FM波・変調指数 0.9',
    'FM波・変調指数 1.0',
    'FM波・変調指数 1.1',
    'FM波・変調指数 1.2',
    'FM波・変調指数 1.3',
    'FM波・変調指数 1.4',
    'FM波・変調指数 1.5',
    'FM波・変調指数 1.6',
    'FM波・変調指数 1.7',
    'FM波・変調指数 1.8',
    'FM波・変調指数 1.9',
    'FM波・変調指数 2.0',
    'FM波・変調指数 2.1',
    'FM波・変調指数 2.2',
    'FM波・変調指数 2.3',
    'FM波・変調指数 2.4',
    'FM波・変調指数 2.5',
    'FM波・変調指数 2.6',
    'FM波・変調指数 2.7',
    'FM波・変調指数 2.8',
    'FM波・変調指数 2.9',
    'FM波・変調指数 3.0',
    'FM波・変調指数 3.1',
    'FM波・変調指数 3.2',
    'FM波・変調指数 3.3',
    'FM波・変調指数 3.4',
    'FM波・変調指数 3.5',
    'FM波・変調指数 3.6',
    'FM波・変調指数 3.7',
    'FM波・変調指数 3.8',
    'FM波・変調指数 3.9',
    'FM波・変調指数 4.0',
    'FM波・変調指数 4.1',
    'FM波・変調指数 4.2',
    'FM波・変調指数 4.3',
    'FM波・変調指数 4.4',
    'FM波・変調指数 4.5',
    'FM波・変調指数 4.6',
    'FM波・変調指数 4.7',
    'FM波・変調指数 4.8',
    'FM波・変調指数 4.9',
    'FM波・変調指数 5.0',
    'FM波・変調指数 5.1',
    'FM波・変調指数 5.2',
    'FM波・変調指数 5.3',
    'FM波・変調指数 5.4',
    'FM波・変調指数 5.5',
    'FM波・変調指数 5.6',
    'FM波・変調指数 5.7',
    'FM波・変調指数 5.8',
    'FM波・変調指数 5.9',
    'FM波・変調指数 6.0',
    'FM波・変調指数 6.1',
    'FM波・変調指数 6.2',
    'FM波・変調指数 6.3',
    'FM波・変調指数 6.4',
    'FM波・変調指数 6.5',
    'FM波・変調指数 6.6',
    'FM波・変調指数 6.7',
    'FM波・変調指数 6.8',
    'FM波・変調指数 6.9',
    'FM波・変調指数 7.0',
    'FM波・変調指数 7.1',
    'FM波・変調指数 7.2',
    'FM波・変調指数 7.3',
    'FM波・変調指数 7.4',
    'FM波・変調指数 7.5',
    'FM波・変調指数 7.6',
    'FM波・変調指数 7.7',
    'FM波・変調指数 7.8',
    'FM波・変調指数 7.9',
    'FM波・変調指数 8.0',
    'FM波・変調指数 8.1',
    'FM波・変調指数 8.2',
    'FM波・変調指数 8.3',
    'FM波・変調指数 8.4',
    'FM波・変調指数 8.5',
    'FM波・変調指数 8.6',
    'FM波・変調指数 8.7',
    'FM波・変調指数 8.8',
    'FM波・変調指数 8.9',
    'FM波・変調指数 9.0',
    'FM波・変調指数 9.1',
    'FM波・変調指数 9.2',
    'FM波・変調指数 9.3',
    'FM波・変調指数 9.4',
    'FM波・変調指数 9.5',
    'FM波・変調指数 9.6',
    'FM波・変調指数 9.7',
    'FM波・変調指数 9.8',
    'FM波・変調指数 9.9',
    'FM波・変調指数 10.0',
    'FM波・変調指数 10.1',
    'FM波・変調指数 10.2',
    'FM波・変調指数 10.3',
    'FM波・変調指数 10.4',
    'FM波・変調指数 10.5',
    'FM波・変調指数 10.6',
    'FM波・変調指数 10.7',
    'FM波・変調指数 10.8',
    'FM波・変調指数 10.9',
    'FM波・変調指数 11.0',
    'FM波・変調指数 11.1',
    'FM波・変調指数 11.2',
    'FM波・変調指数 11.3',
    'FM波・変調指数 11.4',
    'FM波・変調指数 11.5',
    'FM波・変調指数 11.6',
    'FM波・変調指数 11.7',
    'FM波・変調指数 11.8',
    'FM波・変調指数 11.9',
    'FM波・変調指数 12.0',
    'FM波・変調指数 12.1',
    'FM波・変調指数 12.2',
    'FM波・変調指数 12.3',
    'FM波・変調指数 12.4',
    'FM波・変調指数 12.5',
    'FM波・変調指数 12.6',
    'FM波・変調指数 12.7',
    'FM波・変調指数 12.8',
    'FM波・変調指数 12.9',
    'FM波・変調指数 13.0',
    'FM波・変調指数 13.1',
    'FM波・変調指数 13.2',
    'FM波・変調指数 13.3',
    'FM波・変調指数 13.4',
    'FM波・変調指数 13.5',
    'FM波・変調指数 13.6',
    'FM波・変調指数 13.7',
    'FM波・変調指数 13.8',
    'FM波・変調指数 13.9',
    'FM波・変調指数 14.0',
    'FM波・変調指数 14.1',
    'FM波・変調指数 14.2',
    'FM波・変調指数 14.3',
    'FM波・変調指数 14.4',
    'FM波・変調指数 14.5',
    'FM波・変調指数 14.6',
    'FM波・変調指数 14.7',
    'FM波・変調指数 14.8',
    'FM波・変調指数 14.9',
    'FM波・変調指数 15.0',
    'FM波・変調指数 15.1',
    'FM波・変調指数 15.2',
    'FM波・変調指数 15.3',
    'FM波・変調指数 15.4',
    'FM波・変調指数 15.5',
    'FM波・変調指数 15.6',
    'FM波・変調指数 15.7',
    'FM波・変調指数 15.8',
    'FM波・変調指数 15.9',
    'FM波・変調指数 16.0',
    'FM波・変調指数 16.1',
    'FM波・変調指数 16.2',
    'FM波・変調指数 16.3',
    'FM波・変調指数 16.4',
    'FM波・変調指数 16.5',
    'FM波・変調指数 16.6',
    'FM波・変調指数 16.7',
    'FM波・変調指数 16.8',
    'FM波・変調指数 16.9',
    'FM波・変調指数 17.0',
    'FM波・変調指数 17.1',
    'FM波・変調指数 17.2',
    'FM波・変調指数 17.3',
    'FM波・変調指数 17.4',
    'FM波・変調指数 17.5',
    'FM波・変調指数 17.6',
    'FM波・変調指数 17.7',
    'FM波・変調指数 17.8',
    'FM波・変調指数 17.9',
    'FM波・変調指数 18.0',
    'FM波・変調指数 18.1',
    'FM波・変調指数 18.2',
    'FM波・変調指数 18.3',
    'FM波・変調指数 18.4',
    'FM波・変調指数 18.5',
    'FM波・変調指数 18.6',
    'FM波・変調指数 18.7',
    'FM波・変調指数 18.8',
    'FM波・変調指数 18.9',
    'FM波・変調指数 19.0',
    'FM波・変調指数 19.1',
    'FM波・変調指数 19.2',
    'FM波・変調指数 19.3',
    'FM波・変調指数 19.4',
    'FM波・変調指数 19.5',
    'FM波・変調指数 19.6',
    'FM波・変調指数 19.7',
    'FM波・変調指数 19.8',
    'FM波・変調指数 19.9',
    'FM波・変調指数 20.0',
    'FM波・変調指数 20.1',
    'FM波・変調指数 20.2',
    'FM波・変調指数 20.3',
    'FM波・変調指数 20.4',
    'FM波・変調指数 20.5',
    'FM波・変調指数 20.6',
    'FM波・変調指数 20.7',
    'FM波・変調指数 20.8',
    'FM波・変調指数 20.9',
    'FM波・変調指数 21.0',
    'FM波・変調指数 21.1',
    'FM波・変調指数 21.2',
    'FM波・変調指数 21.3',
    'FM波・変調指数 21.4',
    'FM波・変調指数 21.5',
    'FM波・変調指数 21.6',
    'FM波・変調指数 21.7',
    'FM波・変調指数 21.8',
    'FM波・変調指数 21.9',
    'FM波・変調指数 22.0',
    'FM波・変調指数 22.1',
    'FM波・変調指数 22.2',
    'FM波・変調指数 22.3',
    'FM波・変調指数 22.4',
    'FM波・変調指数 22.5',
    'FM波・変調指数 22.6',
    'FM波・変調指数 22.7',
    'FM波・変調指数 22.8',
    'FM波・変調指数 22.9',
    'FM波・変調指数 23.0',
    'FM波・変調指数 23.1',
    'FM波・変調指数 23.2',
    'FM波・変調指数 23.3',
    'FM波・変調指数 23.4',
    'FM波・変調指数 23.5',
    'FM波・変調指数 23.6',
    'FM波・変調指数 23.7',
    'FM波・変調指数 23.8',
    'FM波・変調指数 23.9',
    'FM波・変調指数 24.0',
    'FM波・変調指数 24.1',
    'FM波・変調指数 24.2',
    'FM波・変調指数 24.3',
    'FM波・変調指数 24.4',
    'FM波・変調指数 24.5',
    'FM波・変調指数 24.6',
    'FM波・変調指数 24.7',
    'FM波・変調指数 24.8',
    'FM波・変調指数 24.9',
    'FM波・変調指数 25.0',
    'FM波・変調指数 25.1',
    'FM波・変調指数 25.2',
    'FM波・変調指数 25.3',
    'FM波・変調指数 25.4',
    'FM波・変調指数 25.5',
    'FM波・変調指数 25.6',
    'FM波・変調指数 25.7',
    'FM波・変調指数 25.8',
    'FM波・変調指数 25.9',
    'FM波・変調指数 26.0',
    'FM波・変調指数 26.1',
    'FM波・変調指数 26.2',
    'FM波・変調指数 26.3',
    'FM波・変調指数 26.4',
    'FM波・変調指数 26.5',
    'FM波・変調指数 26.6',
    'FM波・変調指数 26.7',
    'FM波・変調指数 26.8',
    'FM波・変調指数 26.9',
    'FM波・変調指数 27.0',
    'FM波・変調指数 27.1',
    'FM波・変調指数 27.2',
    'FM波・変調指数 27.3',
    'FM波・変調指数 27.4',
    'FM波・変調指数 27.5',
    'FM波・変調指数 27.6',
    'FM波・変調指数 27.7',
    'FM波・変調指数 27.8',
    'FM波・変調指数 27.9',
    'FM波・変調指数 28.0',
    'FM波・変調指数 28.1',
    'FM波・変調指数 28.2',
    'FM波・変調指数 28.3',
    'FM波・変調指数 28.4',
    'FM波・変調指数 28.5',
    'FM波・変調指数 28.6',
    'FM波・変調指数 28.7',
    'FM波・変調指数 28.8',
    'FM波・変調指数 28.9',
    'FM波・変調指数 29.0',
    'FM波・変調指数 29.1',
    'FM波・変調指数 29.2',
    'FM波・変調指数 29.3',
    'FM波・変調指数 29.4',
    'FM波・変調指数 29.5',
    'FM波・変調指数 29.6',
    'FM波・変調指数 29.7',
    'FM波・変調指数 29.8',
    'FM波・変調指数 29.9',
    'FM波・変調指数 30.0',
    'FM波・変調指数 30.1',
    'FM波・変調指数 30.2',
    'FM波・変調指数 30.3',
    'FM波・変調指数 30.4',
    'FM波・変調指数 30.5',
    'FM波・変調指数 30.6',
    'FM波・変調指数 30.7',
    'FM波・変調指数 30.8',
    'FM波・変調指数 30.9',
    'FM波・変調指数 31.0',
    'FM波・変調指数 31.1',
    'FM波・変調指数 31.2',
    'FM波・変調指数 31.3',
    'FM波・変調指数 31.4',
    'FM波・変調指数 31.5',
    'FM波・変調指数 31.6',
    'FM波・変調指数 31.7',
    'FM波・変調指数 31.8',
    'FM波・変調指数 31.9',
    'FM波・変調指数 32.0',
    'FM波・変調指数 32.1',
    'FM波・変調指数 32.2',
    'FM波・変調指数 32.3',
    'FM波・変調指数 32.4',
    'FM波・変調指数 32.5',
    'FM波・変調指数 32.6',
    'FM波・変調指数 32.7',
    'FM波・変調指数 32.8',
    'FM波・変調指数 32.9',
    'FM波・変調指数 33.0',
    'FM波・変調指数 33.1',
    'FM波・変調指数 33.2',
    'FM波・変調指数 33.3',
    'FM波・変調指数 33.4',
    'FM波・変調指数 33.5',
    'FM波・変調指数 33.6',
    'FM波・変調指数 33.7',
    'FM波・変調指数 33.8',
    'FM波・変調指数 33.9',
    'FM波・変調指数 34.0',
    'FM波・変調指数 34.1',
    'FM波・変調指数 34.2',
    'FM波・変調指数 34.3',
    'FM波・変調指数 34.4',
    'FM波・変調指数 34.5',
    'FM波・変調指数 34.6',
    'FM波・変調指数 34.7',
    'FM波・変調指数 34.8',
    'FM波・変調指数 34.9',
    'FM波・変調指数 35.0',
    'FM波・変調指数 35.1',
    'FM波・変調指数 35.2',
    'FM波・変調指数 35.3',
    'FM波・変調指数 35.4',
    'FM波・変調指数 35.5',
    'FM波・変調指数 35.6',
    'FM波・変調指数 35.7',
    'FM波・変調指数 35.8',
    'FM波・変調指数 35.9',
    'FM波・変調指数 36.0',
    'FM波・変調指数 36.1',
    'FM波・変調指数 36.2',
    'FM波・変調指数 36.3',
    'FM波・変調指数 36.4',
    'FM波・変調指数 36.5',
    'FM波・変調指数 36.6',
    'FM波・変調指数 36.7',
    'FM波・変調指数 36.8',
    'FM波・変調指数 36.9',
    'FM波・変調指数 37.0',
    'FM波・変調指数 37.1',
    'FM波・変調指数 37.2',
    'FM波・変調指数 37.3',
    'FM波・変調指数 37.4',
    'FM波・変調指数 37.5',
    'FM波・変調指数 37.6',
    'FM波・変調指数 37.7',
    'FM波・変調指数 37.8',
    'FM波・変調指数 37.9',
    'FM波・変調指数 38.0',
    'FM波・変調指数 38.1',
    'FM波・変調指数 38.2',
    'FM波・変調指数 38.3',
    'FM波・変調指数 38.4',
    'FM波・変調指数 38.5',
    'FM波・変調指数 38.6',
    'FM波・変調指数 38.7',
    'FM波・変調指数 38.8',
    'FM波・変調指数 38.9',
    'FM波・変調指数 39.0',
    'FM波・変調指数 39.1',
    'FM波・変調指数 39.2',
    'FM波・変調指数 39.3',
    'FM波・変調指数 39.4',
    'FM波・変調指数 39.5',
    'FM波・変調指数 39.6',
    'FM波・変調指数 39.7',
    'FM波・変調指数 39.8',
    'FM波・変調指数 39.9',
    'FM波・変調指数 40.0',
    'FM波・変調指数 40.1',
    'FM波・変調指数 40.2',
    'FM波・変調指数 40.3',
    'FM波・変調指数 40.4',
    'FM波・変調指数 40.5',
    'FM波・変調指数 40.6',
    'FM波・変調指数 40.7',
    'FM波・変調指数 40.8',
    'FM波・変調指数 40.9',
    'FM波・変調指数 41.0',
    'FM波・変調指数 41.1',
    'FM波・変調指数 41.2',
    'FM波・変調指数 41.3',
    'FM波・変調指数 41.4',
    'FM波・変調指数 41.5',
    'FM波・変調指数 41.6',
    'FM波・変調指数 41.7',
    'FM波・変調指数 41.8',
    'FM波・変調指数 41.9',
    'FM波・変調指数 42.0',
    'FM波・変調指数 42.1',
    'FM波・変調指数 42.2',
    'FM波・変調指数 42.3',
    'FM波・変調指数 42.4',
    'FM波・変調指数 42.5',
    'FM波・変調指数 42.6',
    'FM波・変調指数 42.7',
    'FM波・変調指数 42.8',
    'FM波・変調指数 42.9',
    'FM波・変調指数 43.0',
    'FM波・変調指数 43.1',
    'FM波・変調指数 43.2',
    'FM波・変調指数 43.3',
    'FM波・変調指数 43.4',
    'FM波・変調指数 43.5',
    'FM波・変調指数 43.6',
    'FM波・変調指数 43.7',
    'FM波・変調指数 43.8',
    'FM波・変調指数 43.9',
    'FM波・変調指数 44.0',
    'FM波・変調指数 44.1',
    'FM波・変調指数 44.2',
    'FM波・変調指数 44.3',
    'FM波・変調指数 44.4',
    'FM波・変調指数 44.5',
    'FM波・変調指数 44.6',
    'FM波・変調指数 44.7',
    'FM波・変調指数 44.8',
    'FM波・変調指数 44.9',
    'FM波・変調指数 45.0',
    'FM波・変調指数 45.1',
    'FM波・変調指数 45.2',
    'FM波・変調指数 45.3',
    'FM波・変調指数 45.4',
    'FM波・変調指数 45.5',
    'FM波・変調指数 45.6',
    'FM波・変調指数 45.7',
    'FM波・変調指数 45.8',
    'FM波・変調指数 45.9',
    'FM波・変調指数 46.0',
    'FM波・変調指数 46.1',
    'FM波・変調指数 46.2',
    'FM波・変調指数 46.3',
    'FM波・変調指数 46.4',
    'FM波・変調指数 46.5',
    'FM波・変調指数 46.6',
    'FM波・変調指数 46.7',
    'FM波・変調指数 46.8',
    'FM波・変調指数 46.9',
    'FM波・変調指数 47.0',
    'FM波・変調指数 47.1',
    'FM波・変調指数 47.2',
    'FM波・変調指数 47.3',
    'FM波・変調指数 47.4',
    'FM波・変調指数 47.5',
    'FM波・変調指数 47.6',
    'FM波・変調指数 47.7',
    'FM波・変調指数 47.8',
    'FM波・変調指数 47.9',
    'FM波・変調指数 48.0',
    'FM波・変調指数 48.1',
    'FM波・変調指数 48.2',
    'FM波・変調指数 48.3',
    'FM波・変調指数 48.4',
    'FM波・変調指数 48.5',
    'FM波・変調指数 48.6',
    'FM波・変調指数 48.7',
    'FM波・変調指数 48.8',
    'FM波・変調指数 48.9',
    'FM波・変調指数 49.0',
    'PM波・変調指数 rad 0.1',
    'PM波・変調指数 rad 0.2',
    'PM波・変調指数 rad 0.3',
    'PM波・変調指数 rad 0.4',
    'PM波・変調指数 rad 0.5',
    'PM波・変調指数 rad 0.6',
    'PM波・変調指数 rad 0.7',
    'PM波・変調指数 rad 0.8',
    'PM波・変調指数 rad 0.9',
    'PM波・変調指数 rad 1.0',
    'PM波・変調指数 rad 1.1',
    'PM波・変調指数 rad 1.2',
    'PM波・変調指数 rad 1.3',
    'PM波・変調指数 rad 1.4',
    'PM波・変調指数 rad 1.5',
    'PM波・変調指数 rad 1.6',
    'PM波・変調指数 rad 1.7',
    'PM波・変調指数 rad 1.8',
    'PM波・変調指数 rad 1.9',
    'PM波・変調指数 rad 2.0',
    'PM波・変調指数 rad 2.1',
    'PM波・変調指数 rad 2.2',
    'PM波・変調指数 rad 2.3',
    'PM波・変調指数 rad 2.4',
    'PM波・変調指数 rad 2.5',
    'PM波・変調指数 rad 2.6',
    'PM波・変調指数 rad 2.7',
    'PM波・変調指数 rad 2.8',
    'PM波・変調指数 rad 2.9',
    'PM波・変調指数 rad 3.0',
    'PM波・変調指数 rad 3.1',
    'PM波・変調指数 rad 3.2',
    'PM波・変調指数 rad 3.3',
    'PM波・変調指数 rad 3.4',
    'PM波・変調指数 rad 3.5',
    'PM波・変調指数 rad 3.6',
    'PM波・変調指数 rad 3.7',
    'PM波・変調指数 rad 3.8',
    'PM波・変調指数 rad 3.9',
    'PM波・変調指数 rad 4.0',
    'PM波・変調指数 rad 4.1',
    'PM波・変調指数 rad 4.2',
    'PM波・変調指数 rad 4.3',
    'PM波・変調指数 rad 4.4',
    'PM波・変調指数 rad 4.5',
    'PM波・変調指数 rad 4.6',
    'PM波・変調指数 rad 4.7',
    'PM波・変調指数 rad 4.8',
    'PM波・変調指数 rad 4.9',
    'PM波・変調指数 rad 5.0',
    'PM波・変調指数 rad 5.1',
    'PM波・変調指数 rad 5.2',
    'PM波・変調指数 rad 5.3',
    'PM波・変調指数 rad 5.4',
    'PM波・変調指数 rad 5.5',
    'PM波・変調指数 rad 5.6',
    'PM波・変調指数 rad 5.7',
    'PM波・変調指数 rad 5.8',
    'PM波・変調指数 rad 5.9',
    'PM波・変調指数 rad 6.0',
    'PM波・変調指数 rad 6.1',
    'PM波・変調指数 rad 6.2',
    'PM波・変調指数 rad 6.3',
    'PM波・変調指数 rad 6.4',
    'PM波・変調指数 rad 6.5',
    'PM波・変調指数 rad 6.6',
    'PM波・変調指数 rad 6.7',
    'PM波・変調指数 rad 6.8',
    'PM波・変調指数 rad 6.9',
    'PM波・変調指数 rad 7.0',
    'PM波・変調指数 rad 7.1',
    'PM波・変調指数 rad 7.2',
    'PM波・変調指数 rad 7.3',
    'PM波・変調指数 rad 7.4',
    'PM波・変調指数 rad 7.5',
    'PM波・変調指数 rad 7.6',
    'PM波・変調指数 rad 7.7',
    'PM波・変調指数 rad 7.8',
    'PM波・変調指数 rad 7.9',
    'PM波・変調指数 rad 8.0',
    'PM波・変調指数 rad 8.1',
    'PM波・変調指数 rad 8.2',
    'PM波・変調指数 rad 8.3',
    'PM波・変調指数 rad 8.4',
    'PM波・変調指数 rad 8.5',
    'PM波・変調指数 rad 8.6',
    'PM波・変調指数 rad 8.7',
    'PM波・変調指数 rad 8.8',
    'PM波・変調指数 rad 8.9',
    'PM波・変調指数 rad 9.0',
    'PM波・変調指数 rad 9.1',
    'PM波・変調指数 rad 9.2',
    'PM波・変調指数 rad 9.3',
    'PM波・変調指数 rad 9.4',
    'PM波・変調指数 rad 9.5',
    'PM波・変調指数 rad 9.6',
    'PM波・変調指数 rad 9.7',
    'PM波・変調指数 rad 9.8',
    'PM波・変調指数 rad 9.9',
    'PM波・変調指数 rad 10.0',
    'PM波・変調指数 rad 10.1',
    'PM波・変調指数 rad 10.2',
    'PM波・変調指数 rad 10.3',
    'PM波・変調指数 rad 10.4',
    'PM波・変調指数 rad 10.5',
    'PM波・変調指数 rad 10.6',
    'PM波・変調指数 rad 10.7',
    'PM波・変調指数 rad 10.8',
    'PM波・変調指数 rad 10.9',
    'PM波・変調指数 rad 11.0',
    'PM波・変調指数 rad 11.1',
    'PM波・変調指数 rad 11.2',
    'PM波・変調指数 rad 11.3',
    'PM波・変調指数 rad 11.4',
    'PM波・変調指数 rad 11.5',
    'PM波・変調指数 rad 11.6',
    'PM波・変調指数 rad 11.7',
    'PM波・変調指数 rad 11.8',
    'PM波・変調指数 rad 11.9',
    'PM波・変調指数 rad 12.0',
    'PM波・変調指数 rad 12.1',
    'PM波・変調指数 rad 12.2',
    'PM波・変調指数 rad 12.3',
    'PM波・変調指数 rad 12.4',
    'PM波・変調指数 rad 12.5',
    'PM波・変調指数 rad 12.6',
    'PM波・変調指数 rad 12.7',
    'PM波・変調指数 rad 12.8',
    'PM波・変調指数 rad 12.9',
    'PM波・変調指数 rad 13.0',
    'PM波・変調指数 rad 13.1',
    'PM波・変調指数 rad 13.2',
    'PM波・変調指数 rad 13.3',
    'PM波・変調指数 rad 13.4',
    'PM波・変調指数 rad 13.5',
    'PM波・変調指数 rad 13.6',
    'PM波・変調指数 rad 13.7',
    'PM波・変調指数 rad 13.8',
    'PM波・変調指数 rad 13.9',
    'PM波・変調指数 rad 14.0',
    'PM波・変調指数 rad 14.1',
    'PM波・変調指数 rad 14.2',
    'PM波・変調指数 rad 14.3',
    'PM波・変調指数 rad 14.4',
    'PM波・変調指数 rad 14.5',
    'PM波・変調指数 rad 14.6',
    'PM波・変調指数 rad 14.7',
    'PM波・変調指数 rad 14.8',
    'PM波・変調指数 rad 14.9',
    'PM波・変調指数 rad 15.0',
    'PM波・変調指数 rad 15.1',
    'PM波・変調指数 rad 15.2',
    'PM波・変調指数 rad 15.3',
    'PM波・変調指数 rad 15.4',
    'PM波・変調指数 rad 15.5',
    'PM波・変調指数 rad 15.6',
    'PM波・変調指数 rad 15.7',
    'PM波・変調指数 rad 15.8',
    'PM波・変調指数 rad 15.9',
    'PM波・変調指数 rad 16.0',
    'PM波・変調指数 rad 16.1',
    'PM波・変調指数 rad 16.2',
    'PM波・変調指数 rad 16.3',
    'PM波・変調指数 rad 16.4',
    'PM波・変調指数 rad 16.5',
    'PM波・変調指数 rad 16.6',
    'PM波・変調指数 rad 16.7',
    'PM波・変調指数 rad 16.8',
    'PM波・変調指数 rad 16.9',
    'PM波・変調指数 rad 17.0',
    'PM波・変調指数 rad 17.1',
    'PM波・変調指数 rad 17.2',
    'PM波・変調指数 rad 17.3',
    'PM波・変調指数 rad 17.4',
    'PM波・変調指数 rad 17.5',
    'PM波・変調指数 rad 17.6',
    'PM波・変調指数 rad 17.7',
    'PM波・変調指数 rad 17.8',
    'PM波・変調指数 rad 17.9',
    'PM波・変調指数 rad 18.0',
    'PM波・変調指数 rad 18.1',
    'PM波・変調指数 rad 18.2',
    'PM波・変調指数 rad 18.3',
    'PM波・変調指数 rad 18.4',
    'PM波・変調指数 rad 18.5',
    'PM波・変調指数 rad 18.6',
    'PM波・変調指数 rad 18.7',
    'PM波・変調指数 rad 18.8',
    'PM波・変調指数 rad 18.9',
    'PM波・変調指数 rad 19.0',
    'PM波・変調指数 rad 19.1',
    'PM波・変調指数 rad 19.2',
    'PM波・変調指数 rad 19.3',
    'PM波・変調指数 rad 19.4',
    'PM波・変調指数 rad 19.5',
    'PM波・変調指数 rad 19.6',
    'PM波・変調指数 rad 19.7',
    'PM波・変調指数 rad 19.8',
    'PM波・変調指数 rad 19.9',
    'PM波・変調指数 rad 20.0',
    'PM波・変調指数 rad 20.1',
    'PM波・変調指数 rad 20.2',
    'PM波・変調指数 rad 20.3',
    'PM波・変調指数 rad 20.4',
    'PM波・変調指数 rad 20.5',
    'PM波・変調指数 rad 20.6',
    'PM波・変調指数 rad 20.7',
    'PM波・変調指数 rad 20.8',
    'PM波・変調指数 rad 20.9',
    'PM波・変調指数 rad 21.0',
    'PM波・変調指数 rad 21.1',
    'PM波・変調指数 rad 21.2',
    'PM波・変調指数 rad 21.3',
    'PM波・変調指数 rad 21.4',
    'PM波・変調指数 rad 21.5',
    'PM波・変調指数 rad 21.6',
    'PM波・変調指数 rad 21.7',
    'PM波・変調指数 rad 21.8',
    'PM波・変調指数 rad 21.9',
    'PM波・変調指数 rad 22.0',
    'PM波・変調指数 rad 22.1',
    'PM波・変調指数 rad 22.2',
    'PM波・変調指数 rad 22.3',
    'PM波・変調指数 rad 22.4',
    'PM波・変調指数 rad 22.5',
    'PM波・変調指数 rad 22.6',
    'PM波・変調指数 rad 22.7',
    'PM波・変調指数 rad 22.8',
    'PM波・変調指数 rad 22.9',
    'PM波・変調指数 rad 23.0',
    'PM波・変調指数 rad 23.1',
    'PM波・変調指数 rad 23.2',
    'PM波・変調指数 rad 23.3',
    'PM波・変調指数 rad 23.4',
    'PM波・変調指数 rad 23.5',
    'PM波・変調指数 rad 23.6',
    'PM波・変調指数 rad 23.7',
    'PM波・変調指数 rad 23.8',
    'PM波・変調指数 rad 23.9',
    'PM波・変調指数 rad 24.0',
    'PM波・変調指数 rad 24.1',
    'PM波・変調指数 rad 24.2',
    'PM波・変調指数 rad 24.3',
    'PM波・変調指数 rad 24.4',
    'PM波・変調指数 rad 24.5',
    'PM波・変調指数 rad 24.6',
    'PM波・変調指数 rad 24.7',
    'PM波・変調指数 rad 24.8',
    'PM波・変調指数 rad 24.9',
    'PM波・変調指数 rad 25.0',
    'PM波・変調指数 rad 25.1',
    'PM波・変調指数 rad 25.2',
    'PM波・変調指数 rad 25.3',
    'PM波・変調指数 rad 25.4',
    'PM波・変調指数 rad 25.5',
    'PM波・変調指数 rad 25.6',
    'PM波・変調指数 rad 25.7',
    'PM波・変調指数 rad 25.8',
    'PM波・変調指数 rad 25.9',
    'PM波・変調指数 rad 26.0',
    'PM波・変調指数 rad 26.1',
    'PM波・変調指数 rad 26.2',
    'PM波・変調指数 rad 26.3',
    'PM波・変調指数 rad 26.4',
    'PM波・変調指数 rad 26.5',
    'PM波・変調指数 rad 26.6',
    'PM波・変調指数 rad 26.7',
    'PM波・変調指数 rad 26.8',
    'PM波・変調指数 rad 26.9',
    'PM波・変調指数 rad 27.0',
    'PM波・変調指数 rad 27.1',
    'PM波・変調指数 rad 27.2',
    'PM波・変調指数 rad 27.3',
    'PM波・変調指数 rad 27.4',
    'PM波・変調指数 rad 27.5',
    'PM波・変調指数 rad 27.6',
    'PM波・変調指数 rad 27.7',
    'PM波・変調指数 rad 27.8',
    'PM波・変調指数 rad 27.9',
    'PM波・変調指数 rad 28.0',
    'PM波・変調指数 rad 28.1',
    'PM波・変調指数 rad 28.2',
    'PM波・変調指数 rad 28.3',
    'PM波・変調指数 rad 28.4',
    'PM波・変調指数 rad 28.5',
    'PM波・変調指数 rad 28.6',
    'PM波・変調指数 rad 28.7',
    'PM波・変調指数 rad 28.8',
    'PM波・変調指数 rad 28.9',
    'PM波・変調指数 rad 29.0',
    'PM波・変調指数 rad 29.1',
    'PM波・変調指数 rad 29.2',
    'PM波・変調指数 rad 29.3',
    'PM波・変調指数 rad 29.4',
    'PM波・変調指数 rad 29.5',
    'PM波・変調指数 rad 29.6',
    'PM波・変調指数 rad 29.7',
    'PM波・変調指数 rad 29.8',
    'PM波・変調指数 rad 29.9',
    'PM波・変調指数 rad 30.0',
    'PM波・変調指数 rad 30.1',
    'PM波・変調指数 rad 30.2',
    'PM波・変調指数 rad 30.3',
    'PM波・変調指数 rad 30.4',
    'PM波・変調指数 rad 30.5',
    'PM波・変調指数 rad 30.6',
    'PM波・変調指数 rad 30.7',
    'PM波・変調指数 rad 30.8',
    'PM波・変調指数 rad 30.9',
    'PM波・変調指数 rad 31.0',
    'PM波・変調指数 rad 31.1',
    'PM波・変調指数 rad 31.2',
    'PM波・変調指数 rad 31.3',
    'PM波・変調指数 rad 31.4',
    'PM波・変調指数 rad 31.5',
    'PM波・変調指数 rad 31.6',
    'PM波・変調指数 rad 31.7',
    'PM波・変調指数 rad 31.8',
    'PM波・変調指数 rad 31.9',
    'PM波・変調指数 rad 32.0',
    'PM波・変調指数 rad 32.1',
    'PM波・変調指数 rad 32.2',
    'PM波・変調指数 rad 32.3',
    'PM波・変調指数 rad 32.4',
    'PM波・変調指数 rad 32.5',
    'PM波・変調指数 rad 32.6',
    'PM波・変調指数 rad 32.7',
    'PM波・変調指数 rad 32.8',
    'PM波・変調指数 rad 32.9',
    'PM波・変調指数 rad 33.0',
    'PM波・変調指数 rad 33.1',
    'PM波・変調指数 rad 33.2',
    'PM波・変調指数 rad 33.3',
    'PM波・変調指数 rad 33.4',
    'PM波・変調指数 rad 33.5',
    'PM波・変調指数 rad 33.6',
    'PM波・変調指数 rad 33.7',
    'PM波・変調指数 rad 33.8',
    'PM波・変調指数 rad 33.9',
    'PM波・変調指数 rad 34.0',
    'PM波・変調指数 rad 34.1',
    'PM波・変調指数 rad 34.2',
    'PM波・変調指数 rad 34.3',
    'PM波・変調指数 rad 34.4',
    'PM波・変調指数 rad 34.5',
    'PM波・変調指数 rad 34.6',
    'PM波・変調指数 rad 34.7',
    'PM波・変調指数 rad 34.8',
    'PM波・変調指数 rad 34.9',
    'PM波・変調指数 rad 35.0',
    'PM波・変調指数 rad 35.1',
    'PM波・変調指数 rad 35.2',
    'PM波・変調指数 rad 35.3',
    'PM波・変調指数 rad 35.4',
    'PM波・変調指数 rad 35.5',
    'PM波・変調指数 rad 35.6',
    'PM波・変調指数 rad 35.7',
    'PM波・変調指数 rad 35.8',
    'PM波・変調指数 rad 35.9',
    'PM波・変調指数 rad 36.0',
    'PM波・変調指数 rad 36.1',
    'PM波・変調指数 rad 36.2',
    'PM波・変調指数 rad 36.3',
    'PM波・変調指数 rad 36.4',
    'PM波・変調指数 rad 36.5',
    'PM波・変調指数 rad 36.6',
    'PM波・変調指数 rad 36.7',
    'PM波・変調指数 rad 36.8',
    'PM波・変調指数 rad 36.9',
    'PM波・変調指数 rad 37.0',
    'PM波・変調指数 rad 37.1',
    'PM波・変調指数 rad 37.2',
    'PM波・変調指数 rad 37.3',
    'PM波・変調指数 rad 37.4',
    'PM波・変調指数 rad 37.5',
    'PM波・変調指数 rad 37.6',
    'PM波・変調指数 rad 37.7',
    'PM波・変調指数 rad 37.8',
    'PM波・変調指数 rad 37.9',
    'PM波・変調指数 rad 38.0',
    'PM波・変調指数 rad 38.1',
    'PM波・変調指数 rad 38.2',
    'PM波・変調指数 rad 38.3',
    'PM波・変調指数 rad 38.4',
    'PM波・変調指数 rad 38.5',
    'PM波・変調指数 rad 38.6',
    'PM波・変調指数 rad 38.7',
    'PM波・変調指数 rad 38.8',
    'PM波・変調指数 rad 38.9',
    'PM波・変調指数 rad 39.0',
    'PM波・変調指数 rad 39.1',
    'PM波・変調指数 rad 39.2',
    'PM波・変調指数 rad 39.3',
    'PM波・変調指数 rad 39.4',
    'PM波・変調指数 rad 39.5',
    'PM波・変調指数 rad 39.6',
    'PM波・変調指数 rad 39.7',
    'PM波・変調指数 rad 39.8',
    'PM波・変調指数 rad 39.9',
    'PM波・変調指数 rad 40.0',
    'PM波・変調指数 rad 40.1',
    'PM波・変調指数 rad 40.2',
    'PM波・変調指数 rad 40.3',
    'PM波・変調指数 rad 40.4',
    'PM波・変調指数 rad 40.5',
    'PM波・変調指数 rad 40.6',
    'PM波・変調指数 rad 40.7',
    'PM波・変調指数 rad 40.8',
    'PM波・変調指数 rad 40.9',
    'PM波・変調指数 rad 41.0',
    'PM波・変調指数 rad 41.1',
    'PM波・変調指数 rad 41.2',
    'PM波・変調指数 rad 41.3',
    'PM波・変調指数 rad 41.4',
    'PM波・変調指数 rad 41.5',
    'PM波・変調指数 rad 41.6',
    'PM波・変調指数 rad 41.7',
    'PM波・変調指数 rad 41.8',
    'PM波・変調指数 rad 41.9',
    'PM波・変調指数 rad 42.0',
    'PM波・変調指数 rad 42.1',
    'PM波・変調指数 rad 42.2',
    'PM波・変調指数 rad 42.3',
    'PM波・変調指数 rad 42.4',
    'PM波・変調指数 rad 42.5',
    'PM波・変調指数 rad 42.6',
    'PM波・変調指数 rad 42.7',
    'PM波・変調指数 rad 42.8',
    'PM波・変調指数 rad 42.9',
    'PM波・変調指数 rad 43.0',
    'PM波・変調指数 rad 43.1',
    'PM波・変調指数 rad 43.2',
    'PM波・変調指数 rad 43.3',
    'PM波・変調指数 rad 43.4',
    'PM波・変調指数 rad 43.5',
    'PM波・変調指数 rad 43.6',
    'PM波・変調指数 rad 43.7',
    'PM波・変調指数 rad 43.8',
    'PM波・変調指数 rad 43.9',
    'PM波・変調指数 rad 44.0',
    'PM波・変調指数 rad 44.1',
    'PM波・変調指数 rad 44.2',
    'PM波・変調指数 rad 44.3',
    'PM波・変調指数 rad 44.4',
    'PM波・変調指数 rad 44.5',
    'PM波・変調指数 rad 44.6',
    'PM波・変調指数 rad 44.7',
    'PM波・変調指数 rad 44.8',
    'PM波・変調指数 rad 44.9',
    'PM波・変調指数 rad 45.0',
    'PM波・変調指数 rad 45.1',
    'PM波・変調指数 rad 45.2',
    'PM波・変調指数 rad 45.3',
    'PM波・変調指数 rad 45.4',
    'PM波・変調指数 rad 45.5',
    'PM波・変調指数 rad 45.6',
    'PM波・変調指数 rad 45.7',
    'PM波・変調指数 rad 45.8',
    'PM波・変調指数 rad 45.9',
    'PM波・変調指数 rad 46.0',
    'PM波・変調指数 rad 46.1',
    'PM波・変調指数 rad 46.2',
    'PM波・変調指数 rad 46.3',
    'PM波・変調指数 rad 46.4',
    'PM波・変調指数 rad 46.5',
    'PM波・変調指数 rad 46.6',
    'PM波・変調指数 rad 46.7',
    'PM波・変調指数 rad 46.8',
    'PM波・変調指数 rad 46.9',
    'PM波・変調指数 rad 47.0',
    'PM波・変調指数 rad 47.1',
    'PM波・変調指数 rad 47.2',
    'PM波・変調指数 rad 47.3',
    'PM波・変調指数 rad 47.4',
    'PM波・変調指数 rad 47.5',
    'PM波・変調指数 rad 47.6',
    'PM波・変調指数 rad 47.7',
    'PM波・変調指数 rad 47.8',
    'PM波・変調指数 rad 47.9',
    'PM波・変調指数 rad 48.0',
    'PM波・変調指数 rad 48.1',
    'PM波・変調指数 rad 48.2',
    'PM波・変調指数 rad 48.3',
    'PM波・変調指数 rad 48.4',
    'PM波・変調指数 rad 48.5',
    'PM波・変調指数 rad 48.6',
    'PM波・変調指数 rad 48.7',
    'PM波・変調指数 rad 48.8',
    'PM波・変調指数 rad 48.9',
    'PM波・変調指数 rad 49.0',
    '線形チャープ波・終端/開始周波数比 0.1',
    '線形チャープ波・終端/開始周波数比 0.2',
    '線形チャープ波・終端/開始周波数比 0.3',
    '線形チャープ波・終端/開始周波数比 0.4',
    '線形チャープ波・終端/開始周波数比 0.5',
    '線形チャープ波・終端/開始周波数比 0.6',
    '線形チャープ波・終端/開始周波数比 0.7',
    '線形チャープ波・終端/開始周波数比 0.8',
    '線形チャープ波・終端/開始周波数比 0.9',
    '線形チャープ波・終端/開始周波数比 1.0',
    '線形チャープ波・終端/開始周波数比 1.1',
    '線形チャープ波・終端/開始周波数比 1.2',
    '線形チャープ波・終端/開始周波数比 1.3',
    '線形チャープ波・終端/開始周波数比 1.4',
    '線形チャープ波・終端/開始周波数比 1.5',
    '線形チャープ波・終端/開始周波数比 1.6',
    '線形チャープ波・終端/開始周波数比 1.7',
    '線形チャープ波・終端/開始周波数比 1.8',
    '線形チャープ波・終端/開始周波数比 1.9',
    '線形チャープ波・終端/開始周波数比 2.0',
    '線形チャープ波・終端/開始周波数比 2.1',
    '線形チャープ波・終端/開始周波数比 2.2',
    '線形チャープ波・終端/開始周波数比 2.3',
    '線形チャープ波・終端/開始周波数比 2.4',
    '線形チャープ波・終端/開始周波数比 2.5',
    '線形チャープ波・終端/開始周波数比 2.6',
    '線形チャープ波・終端/開始周波数比 2.7',
    '線形チャープ波・終端/開始周波数比 2.8',
    '線形チャープ波・終端/開始周波数比 2.9',
    '線形チャープ波・終端/開始周波数比 3.0',
    '線形チャープ波・終端/開始周波数比 3.1',
    '線形チャープ波・終端/開始周波数比 3.2',
    '線形チャープ波・終端/開始周波数比 3.3',
    '線形チャープ波・終端/開始周波数比 3.4',
    '線形チャープ波・終端/開始周波数比 3.5',
    '線形チャープ波・終端/開始周波数比 3.6',
    '線形チャープ波・終端/開始周波数比 3.7',
    '線形チャープ波・終端/開始周波数比 3.8',
    '線形チャープ波・終端/開始周波数比 3.9',
    '線形チャープ波・終端/開始周波数比 4.0',
    '線形チャープ波・終端/開始周波数比 4.1',
    '線形チャープ波・終端/開始周波数比 4.2',
    '線形チャープ波・終端/開始周波数比 4.3',
    '線形チャープ波・終端/開始周波数比 4.4',
    '線形チャープ波・終端/開始周波数比 4.5',
    '線形チャープ波・終端/開始周波数比 4.6',
    '線形チャープ波・終端/開始周波数比 4.7',
    '線形チャープ波・終端/開始周波数比 4.8',
    '線形チャープ波・終端/開始周波数比 4.9',
    '線形チャープ波・終端/開始周波数比 5.0',
    '線形チャープ波・終端/開始周波数比 5.1',
    '線形チャープ波・終端/開始周波数比 5.2',
    '線形チャープ波・終端/開始周波数比 5.3',
    '線形チャープ波・終端/開始周波数比 5.4',
    '線形チャープ波・終端/開始周波数比 5.5',
    '線形チャープ波・終端/開始周波数比 5.6',
    '線形チャープ波・終端/開始周波数比 5.7',
    '線形チャープ波・終端/開始周波数比 5.8',
    '線形チャープ波・終端/開始周波数比 5.9',
    '線形チャープ波・終端/開始周波数比 6.0',
    '線形チャープ波・終端/開始周波数比 6.1',
    '線形チャープ波・終端/開始周波数比 6.2',
    '線形チャープ波・終端/開始周波数比 6.3',
    '線形チャープ波・終端/開始周波数比 6.4',
    '線形チャープ波・終端/開始周波数比 6.5',
    '線形チャープ波・終端/開始周波数比 6.6',
    '線形チャープ波・終端/開始周波数比 6.7',
    '線形チャープ波・終端/開始周波数比 6.8',
    '線形チャープ波・終端/開始周波数比 6.9',
    '線形チャープ波・終端/開始周波数比 7.0',
    '線形チャープ波・終端/開始周波数比 7.1',
    '線形チャープ波・終端/開始周波数比 7.2',
    '線形チャープ波・終端/開始周波数比 7.3',
    '線形チャープ波・終端/開始周波数比 7.4',
    '線形チャープ波・終端/開始周波数比 7.5',
    '線形チャープ波・終端/開始周波数比 7.6',
    '線形チャープ波・終端/開始周波数比 7.7',
    '線形チャープ波・終端/開始周波数比 7.8',
    '線形チャープ波・終端/開始周波数比 7.9',
    '線形チャープ波・終端/開始周波数比 8.0',
    '線形チャープ波・終端/開始周波数比 8.1',
    '線形チャープ波・終端/開始周波数比 8.2',
    '線形チャープ波・終端/開始周波数比 8.3',
    '線形チャープ波・終端/開始周波数比 8.4',
    '線形チャープ波・終端/開始周波数比 8.5',
    '線形チャープ波・終端/開始周波数比 8.6',
    '線形チャープ波・終端/開始周波数比 8.7',
    '線形チャープ波・終端/開始周波数比 8.8',
    '線形チャープ波・終端/開始周波数比 8.9',
    '線形チャープ波・終端/開始周波数比 9.0',
    '線形チャープ波・終端/開始周波数比 9.1',
    '線形チャープ波・終端/開始周波数比 9.2',
    '線形チャープ波・終端/開始周波数比 9.3',
    '線形チャープ波・終端/開始周波数比 9.4',
    '線形チャープ波・終端/開始周波数比 9.5',
    '線形チャープ波・終端/開始周波数比 9.6',
    '線形チャープ波・終端/開始周波数比 9.7',
    '線形チャープ波・終端/開始周波数比 9.8',
    '線形チャープ波・終端/開始周波数比 9.9',
    '線形チャープ波・終端/開始周波数比 10.0',
    '線形チャープ波・終端/開始周波数比 10.1',
    '線形チャープ波・終端/開始周波数比 10.2',
    '線形チャープ波・終端/開始周波数比 10.3',
    '線形チャープ波・終端/開始周波数比 10.4',
    '線形チャープ波・終端/開始周波数比 10.5',
    '線形チャープ波・終端/開始周波数比 10.6',
    '線形チャープ波・終端/開始周波数比 10.7',
    '線形チャープ波・終端/開始周波数比 10.8',
    '線形チャープ波・終端/開始周波数比 10.9',
    '線形チャープ波・終端/開始周波数比 11.0',
    '線形チャープ波・終端/開始周波数比 11.1',
    '線形チャープ波・終端/開始周波数比 11.2',
    '線形チャープ波・終端/開始周波数比 11.3',
    '線形チャープ波・終端/開始周波数比 11.4',
    '線形チャープ波・終端/開始周波数比 11.5',
    '線形チャープ波・終端/開始周波数比 11.6',
    '線形チャープ波・終端/開始周波数比 11.7',
    '線形チャープ波・終端/開始周波数比 11.8',
    '線形チャープ波・終端/開始周波数比 11.9',
    '線形チャープ波・終端/開始周波数比 12.0',
    '線形チャープ波・終端/開始周波数比 12.1',
    '線形チャープ波・終端/開始周波数比 12.2',
    '線形チャープ波・終端/開始周波数比 12.3',
    '線形チャープ波・終端/開始周波数比 12.4',
    '線形チャープ波・終端/開始周波数比 12.5',
    '線形チャープ波・終端/開始周波数比 12.6',
    '線形チャープ波・終端/開始周波数比 12.7',
    '線形チャープ波・終端/開始周波数比 12.8',
    '線形チャープ波・終端/開始周波数比 12.9',
    '線形チャープ波・終端/開始周波数比 13.0',
    '線形チャープ波・終端/開始周波数比 13.1',
    '線形チャープ波・終端/開始周波数比 13.2',
    '線形チャープ波・終端/開始周波数比 13.3',
    '線形チャープ波・終端/開始周波数比 13.4',
    '線形チャープ波・終端/開始周波数比 13.5',
    '線形チャープ波・終端/開始周波数比 13.6',
    '線形チャープ波・終端/開始周波数比 13.7',
    '線形チャープ波・終端/開始周波数比 13.8',
    '線形チャープ波・終端/開始周波数比 13.9',
    '線形チャープ波・終端/開始周波数比 14.0',
    '線形チャープ波・終端/開始周波数比 14.1',
    '線形チャープ波・終端/開始周波数比 14.2',
    '線形チャープ波・終端/開始周波数比 14.3',
    '線形チャープ波・終端/開始周波数比 14.4',
    '線形チャープ波・終端/開始周波数比 14.5',
    '線形チャープ波・終端/開始周波数比 14.6',
    '線形チャープ波・終端/開始周波数比 14.7',
    '線形チャープ波・終端/開始周波数比 14.8',
    '線形チャープ波・終端/開始周波数比 14.9',
    '線形チャープ波・終端/開始周波数比 15.0',
    '線形チャープ波・終端/開始周波数比 15.1',
    '線形チャープ波・終端/開始周波数比 15.2',
    '線形チャープ波・終端/開始周波数比 15.3',
    '線形チャープ波・終端/開始周波数比 15.4',
    '線形チャープ波・終端/開始周波数比 15.5',
    '線形チャープ波・終端/開始周波数比 15.6',
    '線形チャープ波・終端/開始周波数比 15.7',
    '線形チャープ波・終端/開始周波数比 15.8',
    '線形チャープ波・終端/開始周波数比 15.9',
    '線形チャープ波・終端/開始周波数比 16.0',
    '線形チャープ波・終端/開始周波数比 16.1',
    '線形チャープ波・終端/開始周波数比 16.2',
    '線形チャープ波・終端/開始周波数比 16.3',
    '線形チャープ波・終端/開始周波数比 16.4',
    '線形チャープ波・終端/開始周波数比 16.5',
    '線形チャープ波・終端/開始周波数比 16.6',
    '線形チャープ波・終端/開始周波数比 16.7',
    '線形チャープ波・終端/開始周波数比 16.8',
    '線形チャープ波・終端/開始周波数比 16.9',
    '線形チャープ波・終端/開始周波数比 17.0',
    '線形チャープ波・終端/開始周波数比 17.1',
    '線形チャープ波・終端/開始周波数比 17.2',
    '線形チャープ波・終端/開始周波数比 17.3',
    '線形チャープ波・終端/開始周波数比 17.4',
    '線形チャープ波・終端/開始周波数比 17.5',
    '線形チャープ波・終端/開始周波数比 17.6',
    '線形チャープ波・終端/開始周波数比 17.7',
    '線形チャープ波・終端/開始周波数比 17.8',
    '線形チャープ波・終端/開始周波数比 17.9',
    '線形チャープ波・終端/開始周波数比 18.0',
    '線形チャープ波・終端/開始周波数比 18.1',
    '線形チャープ波・終端/開始周波数比 18.2',
    '線形チャープ波・終端/開始周波数比 18.3',
    '線形チャープ波・終端/開始周波数比 18.4',
    '線形チャープ波・終端/開始周波数比 18.5',
    '線形チャープ波・終端/開始周波数比 18.6',
    '線形チャープ波・終端/開始周波数比 18.7',
    '線形チャープ波・終端/開始周波数比 18.8',
    '線形チャープ波・終端/開始周波数比 18.9',
    '線形チャープ波・終端/開始周波数比 19.0',
    '線形チャープ波・終端/開始周波数比 19.1',
    '線形チャープ波・終端/開始周波数比 19.2',
    '線形チャープ波・終端/開始周波数比 19.3',
    '線形チャープ波・終端/開始周波数比 19.4',
    '線形チャープ波・終端/開始周波数比 19.5',
    '線形チャープ波・終端/開始周波数比 19.6',
    '線形チャープ波・終端/開始周波数比 19.7',
    '線形チャープ波・終端/開始周波数比 19.8',
    '線形チャープ波・終端/開始周波数比 19.9',
    '線形チャープ波・終端/開始周波数比 20.0',
    '線形チャープ波・終端/開始周波数比 20.1',
    '線形チャープ波・終端/開始周波数比 20.2',
    '線形チャープ波・終端/開始周波数比 20.3',
    '線形チャープ波・終端/開始周波数比 20.4',
    '線形チャープ波・終端/開始周波数比 20.5',
    '線形チャープ波・終端/開始周波数比 20.6',
    '線形チャープ波・終端/開始周波数比 20.7',
    '線形チャープ波・終端/開始周波数比 20.8',
    '線形チャープ波・終端/開始周波数比 20.9',
    '線形チャープ波・終端/開始周波数比 21.0',
    '線形チャープ波・終端/開始周波数比 21.1',
    '線形チャープ波・終端/開始周波数比 21.2',
    '線形チャープ波・終端/開始周波数比 21.3',
    '線形チャープ波・終端/開始周波数比 21.4',
    '線形チャープ波・終端/開始周波数比 21.5',
    '線形チャープ波・終端/開始周波数比 21.6',
    '線形チャープ波・終端/開始周波数比 21.7',
    '線形チャープ波・終端/開始周波数比 21.8',
    '線形チャープ波・終端/開始周波数比 21.9',
    '線形チャープ波・終端/開始周波数比 22.0',
    '線形チャープ波・終端/開始周波数比 22.1',
    '線形チャープ波・終端/開始周波数比 22.2',
    '線形チャープ波・終端/開始周波数比 22.3',
    '線形チャープ波・終端/開始周波数比 22.4',
    '線形チャープ波・終端/開始周波数比 22.5',
    '線形チャープ波・終端/開始周波数比 22.6',
    '線形チャープ波・終端/開始周波数比 22.7',
    '線形チャープ波・終端/開始周波数比 22.8',
    '線形チャープ波・終端/開始周波数比 22.9',
    '線形チャープ波・終端/開始周波数比 23.0',
    '線形チャープ波・終端/開始周波数比 23.1',
    '線形チャープ波・終端/開始周波数比 23.2',
    '線形チャープ波・終端/開始周波数比 23.3',
    '線形チャープ波・終端/開始周波数比 23.4',
    '線形チャープ波・終端/開始周波数比 23.5',
    '線形チャープ波・終端/開始周波数比 23.6',
    '線形チャープ波・終端/開始周波数比 23.7',
    '線形チャープ波・終端/開始周波数比 23.8',
    '線形チャープ波・終端/開始周波数比 23.9',
    '線形チャープ波・終端/開始周波数比 24.0',
    '線形チャープ波・終端/開始周波数比 24.1',
    '線形チャープ波・終端/開始周波数比 24.2',
    '線形チャープ波・終端/開始周波数比 24.3',
    '線形チャープ波・終端/開始周波数比 24.4',
    '線形チャープ波・終端/開始周波数比 24.5',
    '線形チャープ波・終端/開始周波数比 24.6',
    '線形チャープ波・終端/開始周波数比 24.7',
    '線形チャープ波・終端/開始周波数比 24.8',
    '線形チャープ波・終端/開始周波数比 24.9',
    '線形チャープ波・終端/開始周波数比 25.0',
    '線形チャープ波・終端/開始周波数比 25.1',
    '線形チャープ波・終端/開始周波数比 25.2',
    '線形チャープ波・終端/開始周波数比 25.3',
    '線形チャープ波・終端/開始周波数比 25.4',
    '線形チャープ波・終端/開始周波数比 25.5',
    '線形チャープ波・終端/開始周波数比 25.6',
    '線形チャープ波・終端/開始周波数比 25.7',
    '線形チャープ波・終端/開始周波数比 25.8',
    '線形チャープ波・終端/開始周波数比 25.9',
    '線形チャープ波・終端/開始周波数比 26.0',
    '線形チャープ波・終端/開始周波数比 26.1',
    '線形チャープ波・終端/開始周波数比 26.2',
    '線形チャープ波・終端/開始周波数比 26.3',
    '線形チャープ波・終端/開始周波数比 26.4',
    '線形チャープ波・終端/開始周波数比 26.5',
    '線形チャープ波・終端/開始周波数比 26.6',
    '線形チャープ波・終端/開始周波数比 26.7',
    '線形チャープ波・終端/開始周波数比 26.8',
    '線形チャープ波・終端/開始周波数比 26.9',
    '線形チャープ波・終端/開始周波数比 27.0',
    '線形チャープ波・終端/開始周波数比 27.1',
    '線形チャープ波・終端/開始周波数比 27.2',
    '線形チャープ波・終端/開始周波数比 27.3',
    '線形チャープ波・終端/開始周波数比 27.4',
    '線形チャープ波・終端/開始周波数比 27.5',
    '線形チャープ波・終端/開始周波数比 27.6',
    '線形チャープ波・終端/開始周波数比 27.7',
    '線形チャープ波・終端/開始周波数比 27.8',
    '線形チャープ波・終端/開始周波数比 27.9',
    '線形チャープ波・終端/開始周波数比 28.0',
    '線形チャープ波・終端/開始周波数比 28.1',
    '線形チャープ波・終端/開始周波数比 28.2',
    '線形チャープ波・終端/開始周波数比 28.3',
    '線形チャープ波・終端/開始周波数比 28.4',
    '線形チャープ波・終端/開始周波数比 28.5',
    '線形チャープ波・終端/開始周波数比 28.6',
    '線形チャープ波・終端/開始周波数比 28.7',
    '線形チャープ波・終端/開始周波数比 28.8',
    '線形チャープ波・終端/開始周波数比 28.9',
    '線形チャープ波・終端/開始周波数比 29.0',
    '線形チャープ波・終端/開始周波数比 29.1',
    '線形チャープ波・終端/開始周波数比 29.2',
    '線形チャープ波・終端/開始周波数比 29.3',
    '線形チャープ波・終端/開始周波数比 29.4',
    '線形チャープ波・終端/開始周波数比 29.5',
    '線形チャープ波・終端/開始周波数比 29.6',
    '線形チャープ波・終端/開始周波数比 29.7',
    '線形チャープ波・終端/開始周波数比 29.8',
    '線形チャープ波・終端/開始周波数比 29.9',
    '線形チャープ波・終端/開始周波数比 30.0',
    '線形チャープ波・終端/開始周波数比 30.1',
    '線形チャープ波・終端/開始周波数比 30.2',
    '線形チャープ波・終端/開始周波数比 30.3',
    '線形チャープ波・終端/開始周波数比 30.4',
    '線形チャープ波・終端/開始周波数比 30.5',
    '線形チャープ波・終端/開始周波数比 30.6',
    '線形チャープ波・終端/開始周波数比 30.7',
    '線形チャープ波・終端/開始周波数比 30.8',
    '線形チャープ波・終端/開始周波数比 30.9',
    '線形チャープ波・終端/開始周波数比 31.0',
    '線形チャープ波・終端/開始周波数比 31.1',
    '線形チャープ波・終端/開始周波数比 31.2',
    '線形チャープ波・終端/開始周波数比 31.3',
    '線形チャープ波・終端/開始周波数比 31.4',
    '線形チャープ波・終端/開始周波数比 31.5',
    '線形チャープ波・終端/開始周波数比 31.6',
    '線形チャープ波・終端/開始周波数比 31.7',
    '線形チャープ波・終端/開始周波数比 31.8',
    '線形チャープ波・終端/開始周波数比 31.9',
    '線形チャープ波・終端/開始周波数比 32.0',
    '線形チャープ波・終端/開始周波数比 32.1',
    '線形チャープ波・終端/開始周波数比 32.2',
    '線形チャープ波・終端/開始周波数比 32.3',
    '線形チャープ波・終端/開始周波数比 32.4',
    '線形チャープ波・終端/開始周波数比 32.5',
    '線形チャープ波・終端/開始周波数比 32.6',
    '線形チャープ波・終端/開始周波数比 32.7',
    '線形チャープ波・終端/開始周波数比 32.8',
    '線形チャープ波・終端/開始周波数比 32.9',
    '線形チャープ波・終端/開始周波数比 33.0',
    '線形チャープ波・終端/開始周波数比 33.1',
    '線形チャープ波・終端/開始周波数比 33.2',
    '線形チャープ波・終端/開始周波数比 33.3',
    '線形チャープ波・終端/開始周波数比 33.4',
    '線形チャープ波・終端/開始周波数比 33.5',
    '線形チャープ波・終端/開始周波数比 33.6',
    '線形チャープ波・終端/開始周波数比 33.7',
    '線形チャープ波・終端/開始周波数比 33.8',
    '線形チャープ波・終端/開始周波数比 33.9',
    '線形チャープ波・終端/開始周波数比 34.0',
    '線形チャープ波・終端/開始周波数比 34.1',
    '線形チャープ波・終端/開始周波数比 34.2',
    '線形チャープ波・終端/開始周波数比 34.3',
    '線形チャープ波・終端/開始周波数比 34.4',
    '線形チャープ波・終端/開始周波数比 34.5',
    '線形チャープ波・終端/開始周波数比 34.6',
    '線形チャープ波・終端/開始周波数比 34.7',
    '線形チャープ波・終端/開始周波数比 34.8',
    '線形チャープ波・終端/開始周波数比 34.9',
    '線形チャープ波・終端/開始周波数比 35.0',
    '線形チャープ波・終端/開始周波数比 35.1',
    '線形チャープ波・終端/開始周波数比 35.2',
    '線形チャープ波・終端/開始周波数比 35.3',
    '線形チャープ波・終端/開始周波数比 35.4',
    '線形チャープ波・終端/開始周波数比 35.5',
    '線形チャープ波・終端/開始周波数比 35.6',
    '線形チャープ波・終端/開始周波数比 35.7',
    '線形チャープ波・終端/開始周波数比 35.8',
    '線形チャープ波・終端/開始周波数比 35.9',
    '線形チャープ波・終端/開始周波数比 36.0',
    '線形チャープ波・終端/開始周波数比 36.1',
    '線形チャープ波・終端/開始周波数比 36.2',
    '線形チャープ波・終端/開始周波数比 36.3',
    '線形チャープ波・終端/開始周波数比 36.4',
    '線形チャープ波・終端/開始周波数比 36.5',
    '線形チャープ波・終端/開始周波数比 36.6',
    '線形チャープ波・終端/開始周波数比 36.7',
    '線形チャープ波・終端/開始周波数比 36.8',
    '線形チャープ波・終端/開始周波数比 36.9',
    '線形チャープ波・終端/開始周波数比 37.0',
    '線形チャープ波・終端/開始周波数比 37.1',
    '線形チャープ波・終端/開始周波数比 37.2',
    '線形チャープ波・終端/開始周波数比 37.3',
    '線形チャープ波・終端/開始周波数比 37.4',
    '線形チャープ波・終端/開始周波数比 37.5',
    '線形チャープ波・終端/開始周波数比 37.6',
    '線形チャープ波・終端/開始周波数比 37.7',
    '線形チャープ波・終端/開始周波数比 37.8',
    '線形チャープ波・終端/開始周波数比 37.9',
    '線形チャープ波・終端/開始周波数比 38.0',
    '線形チャープ波・終端/開始周波数比 38.1',
    '線形チャープ波・終端/開始周波数比 38.2',
    '線形チャープ波・終端/開始周波数比 38.3',
    '線形チャープ波・終端/開始周波数比 38.4',
    '線形チャープ波・終端/開始周波数比 38.5',
    '線形チャープ波・終端/開始周波数比 38.6',
    '線形チャープ波・終端/開始周波数比 38.7',
    '線形チャープ波・終端/開始周波数比 38.8',
    '線形チャープ波・終端/開始周波数比 38.9',
    '線形チャープ波・終端/開始周波数比 39.0',
    '線形チャープ波・終端/開始周波数比 39.1',
    '線形チャープ波・終端/開始周波数比 39.2',
    '線形チャープ波・終端/開始周波数比 39.3',
    '線形チャープ波・終端/開始周波数比 39.4',
    '線形チャープ波・終端/開始周波数比 39.5',
    '線形チャープ波・終端/開始周波数比 39.6',
    '線形チャープ波・終端/開始周波数比 39.7',
    '線形チャープ波・終端/開始周波数比 39.8',
    '線形チャープ波・終端/開始周波数比 39.9',
    '線形チャープ波・終端/開始周波数比 40.0',
    '線形チャープ波・終端/開始周波数比 40.1',
    '線形チャープ波・終端/開始周波数比 40.2',
    '線形チャープ波・終端/開始周波数比 40.3',
    '線形チャープ波・終端/開始周波数比 40.4',
    '線形チャープ波・終端/開始周波数比 40.5',
    '線形チャープ波・終端/開始周波数比 40.6',
    '線形チャープ波・終端/開始周波数比 40.7',
    '線形チャープ波・終端/開始周波数比 40.8',
    '線形チャープ波・終端/開始周波数比 40.9',
    '線形チャープ波・終端/開始周波数比 41.0',
    '線形チャープ波・終端/開始周波数比 41.1',
    '線形チャープ波・終端/開始周波数比 41.2',
    '線形チャープ波・終端/開始周波数比 41.3',
    '線形チャープ波・終端/開始周波数比 41.4',
    '線形チャープ波・終端/開始周波数比 41.5',
    '線形チャープ波・終端/開始周波数比 41.6',
    '線形チャープ波・終端/開始周波数比 41.7',
    '線形チャープ波・終端/開始周波数比 41.8',
    '線形チャープ波・終端/開始周波数比 41.9',
    '線形チャープ波・終端/開始周波数比 42.0',
    '線形チャープ波・終端/開始周波数比 42.1',
    '線形チャープ波・終端/開始周波数比 42.2',
    '線形チャープ波・終端/開始周波数比 42.3',
    '線形チャープ波・終端/開始周波数比 42.4',
    '線形チャープ波・終端/開始周波数比 42.5',
    '線形チャープ波・終端/開始周波数比 42.6',
    '線形チャープ波・終端/開始周波数比 42.7',
    '線形チャープ波・終端/開始周波数比 42.8',
    '線形チャープ波・終端/開始周波数比 42.9',
    '線形チャープ波・終端/開始周波数比 43.0',
    '線形チャープ波・終端/開始周波数比 43.1',
    '線形チャープ波・終端/開始周波数比 43.2',
    '線形チャープ波・終端/開始周波数比 43.3',
    '線形チャープ波・終端/開始周波数比 43.4',
    '線形チャープ波・終端/開始周波数比 43.5',
    '線形チャープ波・終端/開始周波数比 43.6',
    '線形チャープ波・終端/開始周波数比 43.7',
    '線形チャープ波・終端/開始周波数比 43.8',
    '線形チャープ波・終端/開始周波数比 43.9',
    '線形チャープ波・終端/開始周波数比 44.0',
    '線形チャープ波・終端/開始周波数比 44.1',
    '線形チャープ波・終端/開始周波数比 44.2',
    '線形チャープ波・終端/開始周波数比 44.3',
    '線形チャープ波・終端/開始周波数比 44.4',
    '線形チャープ波・終端/開始周波数比 44.5',
    '線形チャープ波・終端/開始周波数比 44.6',
    '線形チャープ波・終端/開始周波数比 44.7',
    '線形チャープ波・終端/開始周波数比 44.8',
    '線形チャープ波・終端/開始周波数比 44.9',
    '線形チャープ波・終端/開始周波数比 45.0',
    '線形チャープ波・終端/開始周波数比 45.1',
    '線形チャープ波・終端/開始周波数比 45.2',
    '線形チャープ波・終端/開始周波数比 45.3',
    '線形チャープ波・終端/開始周波数比 45.4',
    '線形チャープ波・終端/開始周波数比 45.5',
    '線形チャープ波・終端/開始周波数比 45.6',
    '線形チャープ波・終端/開始周波数比 45.7',
    '線形チャープ波・終端/開始周波数比 45.8',
    '線形チャープ波・終端/開始周波数比 45.9',
    '線形チャープ波・終端/開始周波数比 46.0',
    '線形チャープ波・終端/開始周波数比 46.1',
    '線形チャープ波・終端/開始周波数比 46.2',
    '線形チャープ波・終端/開始周波数比 46.3',
    '線形チャープ波・終端/開始周波数比 46.4',
    '線形チャープ波・終端/開始周波数比 46.5',
    '線形チャープ波・終端/開始周波数比 46.6',
    '線形チャープ波・終端/開始周波数比 46.7',
    '線形チャープ波・終端/開始周波数比 46.8',
    '線形チャープ波・終端/開始周波数比 46.9',
    '線形チャープ波・終端/開始周波数比 47.0',
    '線形チャープ波・終端/開始周波数比 47.1',
    '線形チャープ波・終端/開始周波数比 47.2',
    '線形チャープ波・終端/開始周波数比 47.3',
    '線形チャープ波・終端/開始周波数比 47.4',
    '線形チャープ波・終端/開始周波数比 47.5',
    '線形チャープ波・終端/開始周波数比 47.6',
    '線形チャープ波・終端/開始周波数比 47.7',
    '線形チャープ波・終端/開始周波数比 47.8',
    '線形チャープ波・終端/開始周波数比 47.9',
    '線形チャープ波・終端/開始周波数比 48.0',
    '線形チャープ波・終端/開始周波数比 48.1',
    '線形チャープ波・終端/開始周波数比 48.2',
    '線形チャープ波・終端/開始周波数比 48.3',
    '線形チャープ波・終端/開始周波数比 48.4',
    '線形チャープ波・終端/開始周波数比 48.5',
    '線形チャープ波・終端/開始周波数比 48.6',
    '線形チャープ波・終端/開始周波数比 48.7',
    '線形チャープ波・終端/開始周波数比 48.8',
    '線形チャープ波・終端/開始周波数比 48.9',
    '線形チャープ波・終端/開始周波数比 49.0',
    '対数チャープ波・終端/開始周波数比 0.1',
    '対数チャープ波・終端/開始周波数比 0.2',
    '対数チャープ波・終端/開始周波数比 0.3',
    '対数チャープ波・終端/開始周波数比 0.4',
    '対数チャープ波・終端/開始周波数比 0.5',
    '対数チャープ波・終端/開始周波数比 0.6',
    '対数チャープ波・終端/開始周波数比 0.7',
    '対数チャープ波・終端/開始周波数比 0.8',
    '対数チャープ波・終端/開始周波数比 0.9',
    '対数チャープ波・終端/開始周波数比 1.0',
    '対数チャープ波・終端/開始周波数比 1.1',
    '対数チャープ波・終端/開始周波数比 1.2',
    '対数チャープ波・終端/開始周波数比 1.3',
    '対数チャープ波・終端/開始周波数比 1.4',
    '対数チャープ波・終端/開始周波数比 1.5',
    '対数チャープ波・終端/開始周波数比 1.6',
    '対数チャープ波・終端/開始周波数比 1.7',
    '対数チャープ波・終端/開始周波数比 1.8',
    '対数チャープ波・終端/開始周波数比 1.9',
    '対数チャープ波・終端/開始周波数比 2.0',
    '対数チャープ波・終端/開始周波数比 2.1',
    '対数チャープ波・終端/開始周波数比 2.2',
    '対数チャープ波・終端/開始周波数比 2.3',
    '対数チャープ波・終端/開始周波数比 2.4',
    '対数チャープ波・終端/開始周波数比 2.5',
    '対数チャープ波・終端/開始周波数比 2.6',
    '対数チャープ波・終端/開始周波数比 2.7',
    '対数チャープ波・終端/開始周波数比 2.8',
    '対数チャープ波・終端/開始周波数比 2.9',
    '対数チャープ波・終端/開始周波数比 3.0',
    '対数チャープ波・終端/開始周波数比 3.1',
    '対数チャープ波・終端/開始周波数比 3.2',
    '対数チャープ波・終端/開始周波数比 3.3',
    '対数チャープ波・終端/開始周波数比 3.4',
    '対数チャープ波・終端/開始周波数比 3.5',
    '対数チャープ波・終端/開始周波数比 3.6',
    '対数チャープ波・終端/開始周波数比 3.7',
    '対数チャープ波・終端/開始周波数比 3.8',
    '対数チャープ波・終端/開始周波数比 3.9',
    '対数チャープ波・終端/開始周波数比 4.0',
    '対数チャープ波・終端/開始周波数比 4.1',
    '対数チャープ波・終端/開始周波数比 4.2',
    '対数チャープ波・終端/開始周波数比 4.3',
    '対数チャープ波・終端/開始周波数比 4.4',
    '対数チャープ波・終端/開始周波数比 4.5',
    '対数チャープ波・終端/開始周波数比 4.6',
    '対数チャープ波・終端/開始周波数比 4.7',
    '対数チャープ波・終端/開始周波数比 4.8',
    '対数チャープ波・終端/開始周波数比 4.9',
    '対数チャープ波・終端/開始周波数比 5.0',
    '対数チャープ波・終端/開始周波数比 5.1',
    '対数チャープ波・終端/開始周波数比 5.2',
    '対数チャープ波・終端/開始周波数比 5.3',
    '対数チャープ波・終端/開始周波数比 5.4',
    '対数チャープ波・終端/開始周波数比 5.5',
    '対数チャープ波・終端/開始周波数比 5.6',
    '対数チャープ波・終端/開始周波数比 5.7',
    '対数チャープ波・終端/開始周波数比 5.8',
    '対数チャープ波・終端/開始周波数比 5.9',
    '対数チャープ波・終端/開始周波数比 6.0',
    '対数チャープ波・終端/開始周波数比 6.1',
    '対数チャープ波・終端/開始周波数比 6.2',
    '対数チャープ波・終端/開始周波数比 6.3',
    '対数チャープ波・終端/開始周波数比 6.4',
    '対数チャープ波・終端/開始周波数比 6.5',
    '対数チャープ波・終端/開始周波数比 6.6',
    '対数チャープ波・終端/開始周波数比 6.7',
    '対数チャープ波・終端/開始周波数比 6.8',
    '対数チャープ波・終端/開始周波数比 6.9',
    '対数チャープ波・終端/開始周波数比 7.0',
    '対数チャープ波・終端/開始周波数比 7.1',
    '対数チャープ波・終端/開始周波数比 7.2',
    '対数チャープ波・終端/開始周波数比 7.3',
    '対数チャープ波・終端/開始周波数比 7.4',
    '対数チャープ波・終端/開始周波数比 7.5',
    '対数チャープ波・終端/開始周波数比 7.6',
    '対数チャープ波・終端/開始周波数比 7.7',
    '対数チャープ波・終端/開始周波数比 7.8',
    '対数チャープ波・終端/開始周波数比 7.9',
    '対数チャープ波・終端/開始周波数比 8.0',
    '対数チャープ波・終端/開始周波数比 8.1',
    '対数チャープ波・終端/開始周波数比 8.2',
    '対数チャープ波・終端/開始周波数比 8.3',
    '対数チャープ波・終端/開始周波数比 8.4',
    '対数チャープ波・終端/開始周波数比 8.5',
    '対数チャープ波・終端/開始周波数比 8.6',
    '対数チャープ波・終端/開始周波数比 8.7',
    '対数チャープ波・終端/開始周波数比 8.8',
    '対数チャープ波・終端/開始周波数比 8.9',
    '対数チャープ波・終端/開始周波数比 9.0',
    '対数チャープ波・終端/開始周波数比 9.1',
    '対数チャープ波・終端/開始周波数比 9.2',
    '対数チャープ波・終端/開始周波数比 9.3',
    '対数チャープ波・終端/開始周波数比 9.4',
    '対数チャープ波・終端/開始周波数比 9.5',
    '対数チャープ波・終端/開始周波数比 9.6',
    '対数チャープ波・終端/開始周波数比 9.7',
    '対数チャープ波・終端/開始周波数比 9.8',
    '対数チャープ波・終端/開始周波数比 9.9',
    '対数チャープ波・終端/開始周波数比 10.0',
    '対数チャープ波・終端/開始周波数比 10.1',
    '対数チャープ波・終端/開始周波数比 10.2',
    '対数チャープ波・終端/開始周波数比 10.3',
    '対数チャープ波・終端/開始周波数比 10.4',
    '対数チャープ波・終端/開始周波数比 10.5',
    '対数チャープ波・終端/開始周波数比 10.6',
    '対数チャープ波・終端/開始周波数比 10.7',
    '対数チャープ波・終端/開始周波数比 10.8',
    '対数チャープ波・終端/開始周波数比 10.9',
    '対数チャープ波・終端/開始周波数比 11.0',
    '対数チャープ波・終端/開始周波数比 11.1',
    '対数チャープ波・終端/開始周波数比 11.2',
    '対数チャープ波・終端/開始周波数比 11.3',
    '対数チャープ波・終端/開始周波数比 11.4',
    '対数チャープ波・終端/開始周波数比 11.5',
    '対数チャープ波・終端/開始周波数比 11.6',
    '対数チャープ波・終端/開始周波数比 11.7',
    '対数チャープ波・終端/開始周波数比 11.8',
    '対数チャープ波・終端/開始周波数比 11.9',
    '対数チャープ波・終端/開始周波数比 12.0',
    '対数チャープ波・終端/開始周波数比 12.1',
    '対数チャープ波・終端/開始周波数比 12.2',
    '対数チャープ波・終端/開始周波数比 12.3',
    '対数チャープ波・終端/開始周波数比 12.4',
    '対数チャープ波・終端/開始周波数比 12.5',
    '対数チャープ波・終端/開始周波数比 12.6',
    '対数チャープ波・終端/開始周波数比 12.7',
    '対数チャープ波・終端/開始周波数比 12.8',
    '対数チャープ波・終端/開始周波数比 12.9',
    '対数チャープ波・終端/開始周波数比 13.0',
    '対数チャープ波・終端/開始周波数比 13.1',
    '対数チャープ波・終端/開始周波数比 13.2',
    '対数チャープ波・終端/開始周波数比 13.3',
    '対数チャープ波・終端/開始周波数比 13.4',
    '対数チャープ波・終端/開始周波数比 13.5',
    '対数チャープ波・終端/開始周波数比 13.6',
    '対数チャープ波・終端/開始周波数比 13.7',
    '対数チャープ波・終端/開始周波数比 13.8',
    '対数チャープ波・終端/開始周波数比 13.9',
    '対数チャープ波・終端/開始周波数比 14.0',
    '対数チャープ波・終端/開始周波数比 14.1',
    '対数チャープ波・終端/開始周波数比 14.2',
    '対数チャープ波・終端/開始周波数比 14.3',
    '対数チャープ波・終端/開始周波数比 14.4',
    '対数チャープ波・終端/開始周波数比 14.5',
    '対数チャープ波・終端/開始周波数比 14.6',
    '対数チャープ波・終端/開始周波数比 14.7',
    '対数チャープ波・終端/開始周波数比 14.8',
    '対数チャープ波・終端/開始周波数比 14.9',
    '対数チャープ波・終端/開始周波数比 15.0',
    '対数チャープ波・終端/開始周波数比 15.1',
    '対数チャープ波・終端/開始周波数比 15.2',
    '対数チャープ波・終端/開始周波数比 15.3',
    '対数チャープ波・終端/開始周波数比 15.4',
    '対数チャープ波・終端/開始周波数比 15.5',
    '対数チャープ波・終端/開始周波数比 15.6',
    '対数チャープ波・終端/開始周波数比 15.7',
    '対数チャープ波・終端/開始周波数比 15.8',
    '対数チャープ波・終端/開始周波数比 15.9',
    '対数チャープ波・終端/開始周波数比 16.0',
    '対数チャープ波・終端/開始周波数比 16.1',
    '対数チャープ波・終端/開始周波数比 16.2',
    '対数チャープ波・終端/開始周波数比 16.3',
    '対数チャープ波・終端/開始周波数比 16.4',
    '対数チャープ波・終端/開始周波数比 16.5',
    '対数チャープ波・終端/開始周波数比 16.6',
    '対数チャープ波・終端/開始周波数比 16.7',
    '対数チャープ波・終端/開始周波数比 16.8',
    '対数チャープ波・終端/開始周波数比 16.9',
    '対数チャープ波・終端/開始周波数比 17.0',
    '対数チャープ波・終端/開始周波数比 17.1',
    '対数チャープ波・終端/開始周波数比 17.2',
    '対数チャープ波・終端/開始周波数比 17.3',
    '対数チャープ波・終端/開始周波数比 17.4',
    '対数チャープ波・終端/開始周波数比 17.5',
    '対数チャープ波・終端/開始周波数比 17.6',
    '対数チャープ波・終端/開始周波数比 17.7',
    '対数チャープ波・終端/開始周波数比 17.8',
    '対数チャープ波・終端/開始周波数比 17.9',
    '対数チャープ波・終端/開始周波数比 18.0',
    '対数チャープ波・終端/開始周波数比 18.1',
    '対数チャープ波・終端/開始周波数比 18.2',
    '対数チャープ波・終端/開始周波数比 18.3',
    '対数チャープ波・終端/開始周波数比 18.4',
    '対数チャープ波・終端/開始周波数比 18.5',
    '対数チャープ波・終端/開始周波数比 18.6',
    '対数チャープ波・終端/開始周波数比 18.7',
    '対数チャープ波・終端/開始周波数比 18.8',
    '対数チャープ波・終端/開始周波数比 18.9',
    '対数チャープ波・終端/開始周波数比 19.0',
    '対数チャープ波・終端/開始周波数比 19.1',
    '対数チャープ波・終端/開始周波数比 19.2',
    '対数チャープ波・終端/開始周波数比 19.3',
    '対数チャープ波・終端/開始周波数比 19.4',
    '対数チャープ波・終端/開始周波数比 19.5',
    '対数チャープ波・終端/開始周波数比 19.6',
    '対数チャープ波・終端/開始周波数比 19.7',
    '対数チャープ波・終端/開始周波数比 19.8',
    '対数チャープ波・終端/開始周波数比 19.9',
    '対数チャープ波・終端/開始周波数比 20.0',
    '対数チャープ波・終端/開始周波数比 20.1',
    '対数チャープ波・終端/開始周波数比 20.2',
    '対数チャープ波・終端/開始周波数比 20.3',
    '対数チャープ波・終端/開始周波数比 20.4',
    '対数チャープ波・終端/開始周波数比 20.5',
    '対数チャープ波・終端/開始周波数比 20.6',
    '対数チャープ波・終端/開始周波数比 20.7',
    '対数チャープ波・終端/開始周波数比 20.8',
    '対数チャープ波・終端/開始周波数比 20.9',
    '対数チャープ波・終端/開始周波数比 21.0',
    '対数チャープ波・終端/開始周波数比 21.1',
    '対数チャープ波・終端/開始周波数比 21.2',
    '対数チャープ波・終端/開始周波数比 21.3',
    '対数チャープ波・終端/開始周波数比 21.4',
    '対数チャープ波・終端/開始周波数比 21.5',
    '対数チャープ波・終端/開始周波数比 21.6',
    '対数チャープ波・終端/開始周波数比 21.7',
    '対数チャープ波・終端/開始周波数比 21.8',
    '対数チャープ波・終端/開始周波数比 21.9',
    '対数チャープ波・終端/開始周波数比 22.0',
    '対数チャープ波・終端/開始周波数比 22.1',
    '対数チャープ波・終端/開始周波数比 22.2',
    '対数チャープ波・終端/開始周波数比 22.3',
    '対数チャープ波・終端/開始周波数比 22.4',
    '対数チャープ波・終端/開始周波数比 22.5',
    '対数チャープ波・終端/開始周波数比 22.6',
    '対数チャープ波・終端/開始周波数比 22.7',
    '対数チャープ波・終端/開始周波数比 22.8',
    '対数チャープ波・終端/開始周波数比 22.9',
    '対数チャープ波・終端/開始周波数比 23.0',
    '対数チャープ波・終端/開始周波数比 23.1',
    '対数チャープ波・終端/開始周波数比 23.2',
    '対数チャープ波・終端/開始周波数比 23.3',
    '対数チャープ波・終端/開始周波数比 23.4',
    '対数チャープ波・終端/開始周波数比 23.5',
    '対数チャープ波・終端/開始周波数比 23.6',
    '対数チャープ波・終端/開始周波数比 23.7',
    '対数チャープ波・終端/開始周波数比 23.8',
    '対数チャープ波・終端/開始周波数比 23.9',
    '対数チャープ波・終端/開始周波数比 24.0',
    '対数チャープ波・終端/開始周波数比 24.1',
    '対数チャープ波・終端/開始周波数比 24.2',
    '対数チャープ波・終端/開始周波数比 24.3',
    '対数チャープ波・終端/開始周波数比 24.4',
    '対数チャープ波・終端/開始周波数比 24.5',
    '対数チャープ波・終端/開始周波数比 24.6',
    '対数チャープ波・終端/開始周波数比 24.7',
    '対数チャープ波・終端/開始周波数比 24.8',
    '対数チャープ波・終端/開始周波数比 24.9',
    '対数チャープ波・終端/開始周波数比 25.0',
    '対数チャープ波・終端/開始周波数比 25.1',
    '対数チャープ波・終端/開始周波数比 25.2',
    '対数チャープ波・終端/開始周波数比 25.3',
    '対数チャープ波・終端/開始周波数比 25.4',
    '対数チャープ波・終端/開始周波数比 25.5',
    '対数チャープ波・終端/開始周波数比 25.6',
    '対数チャープ波・終端/開始周波数比 25.7',
    '対数チャープ波・終端/開始周波数比 25.8',
    '対数チャープ波・終端/開始周波数比 25.9',
    '対数チャープ波・終端/開始周波数比 26.0',
    '対数チャープ波・終端/開始周波数比 26.1',
    '対数チャープ波・終端/開始周波数比 26.2',
    '対数チャープ波・終端/開始周波数比 26.3',
    '対数チャープ波・終端/開始周波数比 26.4',
    '対数チャープ波・終端/開始周波数比 26.5',
    '対数チャープ波・終端/開始周波数比 26.6',
    '対数チャープ波・終端/開始周波数比 26.7',
    '対数チャープ波・終端/開始周波数比 26.8',
    '対数チャープ波・終端/開始周波数比 26.9',
    '対数チャープ波・終端/開始周波数比 27.0',
    '対数チャープ波・終端/開始周波数比 27.1',
    '対数チャープ波・終端/開始周波数比 27.2',
    '対数チャープ波・終端/開始周波数比 27.3',
    '対数チャープ波・終端/開始周波数比 27.4',
    '対数チャープ波・終端/開始周波数比 27.5',
    '対数チャープ波・終端/開始周波数比 27.6',
    '対数チャープ波・終端/開始周波数比 27.7',
    '対数チャープ波・終端/開始周波数比 27.8',
    '対数チャープ波・終端/開始周波数比 27.9',
    '対数チャープ波・終端/開始周波数比 28.0',
    '対数チャープ波・終端/開始周波数比 28.1',
    '対数チャープ波・終端/開始周波数比 28.2',
    '対数チャープ波・終端/開始周波数比 28.3',
    '対数チャープ波・終端/開始周波数比 28.4',
    '対数チャープ波・終端/開始周波数比 28.5',
    '対数チャープ波・終端/開始周波数比 28.6',
    '対数チャープ波・終端/開始周波数比 28.7',
    '対数チャープ波・終端/開始周波数比 28.8',
    '対数チャープ波・終端/開始周波数比 28.9',
    '対数チャープ波・終端/開始周波数比 29.0',
    '対数チャープ波・終端/開始周波数比 29.1',
    '対数チャープ波・終端/開始周波数比 29.2',
    '対数チャープ波・終端/開始周波数比 29.3',
    '対数チャープ波・終端/開始周波数比 29.4',
    '対数チャープ波・終端/開始周波数比 29.5',
    '対数チャープ波・終端/開始周波数比 29.6',
    '対数チャープ波・終端/開始周波数比 29.7',
    '対数チャープ波・終端/開始周波数比 29.8',
    '対数チャープ波・終端/開始周波数比 29.9',
    '対数チャープ波・終端/開始周波数比 30.0',
    '対数チャープ波・終端/開始周波数比 30.1',
    '対数チャープ波・終端/開始周波数比 30.2',
    '対数チャープ波・終端/開始周波数比 30.3',
    '対数チャープ波・終端/開始周波数比 30.4',
    '対数チャープ波・終端/開始周波数比 30.5',
    '対数チャープ波・終端/開始周波数比 30.6',
    '対数チャープ波・終端/開始周波数比 30.7',
    '対数チャープ波・終端/開始周波数比 30.8',
    '対数チャープ波・終端/開始周波数比 30.9',
    '対数チャープ波・終端/開始周波数比 31.0',
    '対数チャープ波・終端/開始周波数比 31.1',
    '対数チャープ波・終端/開始周波数比 31.2',
    '対数チャープ波・終端/開始周波数比 31.3',
    '対数チャープ波・終端/開始周波数比 31.4',
    '対数チャープ波・終端/開始周波数比 31.5',
    '対数チャープ波・終端/開始周波数比 31.6',
    '対数チャープ波・終端/開始周波数比 31.7',
    '対数チャープ波・終端/開始周波数比 31.8',
    '対数チャープ波・終端/開始周波数比 31.9',
    '対数チャープ波・終端/開始周波数比 32.0',
    '対数チャープ波・終端/開始周波数比 32.1',
    '対数チャープ波・終端/開始周波数比 32.2',
    '対数チャープ波・終端/開始周波数比 32.3',
    '対数チャープ波・終端/開始周波数比 32.4',
    '対数チャープ波・終端/開始周波数比 32.5',
    '対数チャープ波・終端/開始周波数比 32.6',
    '対数チャープ波・終端/開始周波数比 32.7',
    '対数チャープ波・終端/開始周波数比 32.8',
    '対数チャープ波・終端/開始周波数比 32.9',
    '対数チャープ波・終端/開始周波数比 33.0',
    '対数チャープ波・終端/開始周波数比 33.1',
    '対数チャープ波・終端/開始周波数比 33.2',
    '対数チャープ波・終端/開始周波数比 33.3',
    '対数チャープ波・終端/開始周波数比 33.4',
    '対数チャープ波・終端/開始周波数比 33.5',
    '対数チャープ波・終端/開始周波数比 33.6',
    '対数チャープ波・終端/開始周波数比 33.7',
    '対数チャープ波・終端/開始周波数比 33.8',
    '対数チャープ波・終端/開始周波数比 33.9',
    '対数チャープ波・終端/開始周波数比 34.0',
    '対数チャープ波・終端/開始周波数比 34.1',
    '対数チャープ波・終端/開始周波数比 34.2',
    '対数チャープ波・終端/開始周波数比 34.3',
    '対数チャープ波・終端/開始周波数比 34.4',
    '対数チャープ波・終端/開始周波数比 34.5',
    '対数チャープ波・終端/開始周波数比 34.6',
    '対数チャープ波・終端/開始周波数比 34.7',
    '対数チャープ波・終端/開始周波数比 34.8',
    '対数チャープ波・終端/開始周波数比 34.9',
    '対数チャープ波・終端/開始周波数比 35.0',
    '対数チャープ波・終端/開始周波数比 35.1',
    '対数チャープ波・終端/開始周波数比 35.2',
    '対数チャープ波・終端/開始周波数比 35.3',
    '対数チャープ波・終端/開始周波数比 35.4',
    '対数チャープ波・終端/開始周波数比 35.5',
    '対数チャープ波・終端/開始周波数比 35.6',
    '対数チャープ波・終端/開始周波数比 35.7',
    '対数チャープ波・終端/開始周波数比 35.8',
    '対数チャープ波・終端/開始周波数比 35.9',
    '対数チャープ波・終端/開始周波数比 36.0',
    '対数チャープ波・終端/開始周波数比 36.1',
    '対数チャープ波・終端/開始周波数比 36.2',
    '対数チャープ波・終端/開始周波数比 36.3',
    '対数チャープ波・終端/開始周波数比 36.4',
    '対数チャープ波・終端/開始周波数比 36.5',
    '対数チャープ波・終端/開始周波数比 36.6',
    '対数チャープ波・終端/開始周波数比 36.7',
    '対数チャープ波・終端/開始周波数比 36.8',
    '対数チャープ波・終端/開始周波数比 36.9',
    '対数チャープ波・終端/開始周波数比 37.0',
    '対数チャープ波・終端/開始周波数比 37.1',
    '対数チャープ波・終端/開始周波数比 37.2',
    '対数チャープ波・終端/開始周波数比 37.3',
    '対数チャープ波・終端/開始周波数比 37.4',
    '対数チャープ波・終端/開始周波数比 37.5',
    '対数チャープ波・終端/開始周波数比 37.6',
    '対数チャープ波・終端/開始周波数比 37.7',
    '対数チャープ波・終端/開始周波数比 37.8',
    '対数チャープ波・終端/開始周波数比 37.9',
    '対数チャープ波・終端/開始周波数比 38.0',
    '対数チャープ波・終端/開始周波数比 38.1',
    '対数チャープ波・終端/開始周波数比 38.2',
    '対数チャープ波・終端/開始周波数比 38.3',
    '対数チャープ波・終端/開始周波数比 38.4',
    '対数チャープ波・終端/開始周波数比 38.5',
    '対数チャープ波・終端/開始周波数比 38.6',
    '対数チャープ波・終端/開始周波数比 38.7',
    '対数チャープ波・終端/開始周波数比 38.8',
    '対数チャープ波・終端/開始周波数比 38.9',
    '対数チャープ波・終端/開始周波数比 39.0',
    '対数チャープ波・終端/開始周波数比 39.1',
    '対数チャープ波・終端/開始周波数比 39.2',
    '対数チャープ波・終端/開始周波数比 39.3',
    '対数チャープ波・終端/開始周波数比 39.4',
    '対数チャープ波・終端/開始周波数比 39.5',
    '対数チャープ波・終端/開始周波数比 39.6',
    '対数チャープ波・終端/開始周波数比 39.7',
    '対数チャープ波・終端/開始周波数比 39.8',
    '対数チャープ波・終端/開始周波数比 39.9',
    '対数チャープ波・終端/開始周波数比 40.0',
    '対数チャープ波・終端/開始周波数比 40.1',
    '対数チャープ波・終端/開始周波数比 40.2',
    '対数チャープ波・終端/開始周波数比 40.3',
    '対数チャープ波・終端/開始周波数比 40.4',
    '対数チャープ波・終端/開始周波数比 40.5',
    '対数チャープ波・終端/開始周波数比 40.6',
    '対数チャープ波・終端/開始周波数比 40.7',
    '対数チャープ波・終端/開始周波数比 40.8',
    '対数チャープ波・終端/開始周波数比 40.9',
    '対数チャープ波・終端/開始周波数比 41.0',
    '対数チャープ波・終端/開始周波数比 41.1',
    '対数チャープ波・終端/開始周波数比 41.2',
    '対数チャープ波・終端/開始周波数比 41.3',
    '対数チャープ波・終端/開始周波数比 41.4',
    '対数チャープ波・終端/開始周波数比 41.5',
    '対数チャープ波・終端/開始周波数比 41.6',
    '対数チャープ波・終端/開始周波数比 41.7',
    '対数チャープ波・終端/開始周波数比 41.8',
    '対数チャープ波・終端/開始周波数比 41.9',
    '対数チャープ波・終端/開始周波数比 42.0',
    '対数チャープ波・終端/開始周波数比 42.1',
    '対数チャープ波・終端/開始周波数比 42.2',
    '対数チャープ波・終端/開始周波数比 42.3',
    '対数チャープ波・終端/開始周波数比 42.4',
    '対数チャープ波・終端/開始周波数比 42.5',
    '対数チャープ波・終端/開始周波数比 42.6',
    '対数チャープ波・終端/開始周波数比 42.7',
    '対数チャープ波・終端/開始周波数比 42.8',
    '対数チャープ波・終端/開始周波数比 42.9',
    '対数チャープ波・終端/開始周波数比 43.0',
    '対数チャープ波・終端/開始周波数比 43.1',
    '対数チャープ波・終端/開始周波数比 43.2',
    '対数チャープ波・終端/開始周波数比 43.3',
    '対数チャープ波・終端/開始周波数比 43.4',
    '対数チャープ波・終端/開始周波数比 43.5',
    '対数チャープ波・終端/開始周波数比 43.6',
    '対数チャープ波・終端/開始周波数比 43.7',
    '対数チャープ波・終端/開始周波数比 43.8',
    '対数チャープ波・終端/開始周波数比 43.9',
    '対数チャープ波・終端/開始周波数比 44.0',
    '対数チャープ波・終端/開始周波数比 44.1',
    '対数チャープ波・終端/開始周波数比 44.2',
    '対数チャープ波・終端/開始周波数比 44.3',
    '対数チャープ波・終端/開始周波数比 44.4',
    '対数チャープ波・終端/開始周波数比 44.5',
    '対数チャープ波・終端/開始周波数比 44.6',
    '対数チャープ波・終端/開始周波数比 44.7',
    '対数チャープ波・終端/開始周波数比 44.8',
    '対数チャープ波・終端/開始周波数比 44.9',
    '対数チャープ波・終端/開始周波数比 45.0',
    '対数チャープ波・終端/開始周波数比 45.1',
    '対数チャープ波・終端/開始周波数比 45.2',
    '対数チャープ波・終端/開始周波数比 45.3',
    '対数チャープ波・終端/開始周波数比 45.4',
    '対数チャープ波・終端/開始周波数比 45.5',
    '対数チャープ波・終端/開始周波数比 45.6',
    '対数チャープ波・終端/開始周波数比 45.7',
    '対数チャープ波・終端/開始周波数比 45.8',
    '対数チャープ波・終端/開始周波数比 45.9',
    '対数チャープ波・終端/開始周波数比 46.0',
    '対数チャープ波・終端/開始周波数比 46.1',
    '対数チャープ波・終端/開始周波数比 46.2',
    '対数チャープ波・終端/開始周波数比 46.3',
    '対数チャープ波・終端/開始周波数比 46.4',
    '対数チャープ波・終端/開始周波数比 46.5',
    '対数チャープ波・終端/開始周波数比 46.6',
    '対数チャープ波・終端/開始周波数比 46.7',
    '対数チャープ波・終端/開始周波数比 46.8',
    '対数チャープ波・終端/開始周波数比 46.9',
    '対数チャープ波・終端/開始周波数比 47.0',
    '対数チャープ波・終端/開始周波数比 47.1',
    '対数チャープ波・終端/開始周波数比 47.2',
    '対数チャープ波・終端/開始周波数比 47.3',
    '対数チャープ波・終端/開始周波数比 47.4',
    '対数チャープ波・終端/開始周波数比 47.5',
    '対数チャープ波・終端/開始周波数比 47.6',
    '対数チャープ波・終端/開始周波数比 47.7',
    '対数チャープ波・終端/開始周波数比 47.8',
    '対数チャープ波・終端/開始周波数比 47.9',
    '対数チャープ波・終端/開始周波数比 48.0',
    '対数チャープ波・終端/開始周波数比 48.1',
    '対数チャープ波・終端/開始周波数比 48.2',
    '対数チャープ波・終端/開始周波数比 48.3',
    '対数チャープ波・終端/開始周波数比 48.4',
    '対数チャープ波・終端/開始周波数比 48.5',
    '対数チャープ波・終端/開始周波数比 48.6',
    '対数チャープ波・終端/開始周波数比 48.7',
    '対数チャープ波・終端/開始周波数比 48.8',
    '対数チャープ波・終端/開始周波数比 48.9',
    '対数チャープ波・終端/開始周波数比 49.0',
    'クリップ正弦波・クリップ閾値 0.1%',
    'クリップ正弦波・クリップ閾値 0.2%',
    'クリップ正弦波・クリップ閾値 0.3%',
    'クリップ正弦波・クリップ閾値 0.4%',
    'クリップ正弦波・クリップ閾値 0.5%',
    'クリップ正弦波・クリップ閾値 0.6%',
    'クリップ正弦波・クリップ閾値 0.7%',
    'クリップ正弦波・クリップ閾値 0.8%',
    'クリップ正弦波・クリップ閾値 0.9%',
    'クリップ正弦波・クリップ閾値 1.0%',
    'クリップ正弦波・クリップ閾値 1.1%',
    'クリップ正弦波・クリップ閾値 1.2%',
    'クリップ正弦波・クリップ閾値 1.3%',
    'クリップ正弦波・クリップ閾値 1.4%',
    'クリップ正弦波・クリップ閾値 1.5%',
    'クリップ正弦波・クリップ閾値 1.6%',
    'クリップ正弦波・クリップ閾値 1.7%',
    'クリップ正弦波・クリップ閾値 1.8%',
    'クリップ正弦波・クリップ閾値 1.9%',
    'クリップ正弦波・クリップ閾値 2.0%',
    'クリップ正弦波・クリップ閾値 2.1%',
    'クリップ正弦波・クリップ閾値 2.2%',
    'クリップ正弦波・クリップ閾値 2.3%',
    'クリップ正弦波・クリップ閾値 2.4%',
    'クリップ正弦波・クリップ閾値 2.5%',
    'クリップ正弦波・クリップ閾値 2.6%',
    'クリップ正弦波・クリップ閾値 2.7%',
    'クリップ正弦波・クリップ閾値 2.8%',
    'クリップ正弦波・クリップ閾値 2.9%',
    'クリップ正弦波・クリップ閾値 3.0%',
    'クリップ正弦波・クリップ閾値 3.1%',
    'クリップ正弦波・クリップ閾値 3.2%',
    'クリップ正弦波・クリップ閾値 3.3%',
    'クリップ正弦波・クリップ閾値 3.4%',
    'クリップ正弦波・クリップ閾値 3.5%',
    'クリップ正弦波・クリップ閾値 3.6%',
    'クリップ正弦波・クリップ閾値 3.7%',
    'クリップ正弦波・クリップ閾値 3.8%',
    'クリップ正弦波・クリップ閾値 3.9%',
    'クリップ正弦波・クリップ閾値 4.0%',
    'クリップ正弦波・クリップ閾値 4.1%',
    'クリップ正弦波・クリップ閾値 4.2%',
    'クリップ正弦波・クリップ閾値 4.3%',
    'クリップ正弦波・クリップ閾値 4.4%',
    'クリップ正弦波・クリップ閾値 4.5%',
    'クリップ正弦波・クリップ閾値 4.6%',
    'クリップ正弦波・クリップ閾値 4.7%',
    'クリップ正弦波・クリップ閾値 4.8%',
    'クリップ正弦波・クリップ閾値 4.9%',
    'クリップ正弦波・クリップ閾値 5.0%',
    'クリップ正弦波・クリップ閾値 5.1%',
    'クリップ正弦波・クリップ閾値 5.2%',
    'クリップ正弦波・クリップ閾値 5.3%',
    'クリップ正弦波・クリップ閾値 5.4%',
    'クリップ正弦波・クリップ閾値 5.5%',
    'クリップ正弦波・クリップ閾値 5.6%',
    'クリップ正弦波・クリップ閾値 5.7%',
    'クリップ正弦波・クリップ閾値 5.8%',
    'クリップ正弦波・クリップ閾値 5.9%',
    'クリップ正弦波・クリップ閾値 6.0%',
    'クリップ正弦波・クリップ閾値 6.1%',
    'クリップ正弦波・クリップ閾値 6.2%',
    'クリップ正弦波・クリップ閾値 6.3%',
    'クリップ正弦波・クリップ閾値 6.4%',
    'クリップ正弦波・クリップ閾値 6.5%',
    'クリップ正弦波・クリップ閾値 6.6%',
    'クリップ正弦波・クリップ閾値 6.7%',
    'クリップ正弦波・クリップ閾値 6.8%',
    'クリップ正弦波・クリップ閾値 6.9%',
    'クリップ正弦波・クリップ閾値 7.0%',
    'クリップ正弦波・クリップ閾値 7.1%',
    'クリップ正弦波・クリップ閾値 7.2%',
    'クリップ正弦波・クリップ閾値 7.3%',
    'クリップ正弦波・クリップ閾値 7.4%',
    'クリップ正弦波・クリップ閾値 7.5%',
    'クリップ正弦波・クリップ閾値 7.6%',
    'クリップ正弦波・クリップ閾値 7.7%',
    'クリップ正弦波・クリップ閾値 7.8%',
    'クリップ正弦波・クリップ閾値 7.9%',
    'クリップ正弦波・クリップ閾値 8.0%',
    'クリップ正弦波・クリップ閾値 8.1%',
    'クリップ正弦波・クリップ閾値 8.2%',
    'クリップ正弦波・クリップ閾値 8.3%',
    'クリップ正弦波・クリップ閾値 8.4%',
    'クリップ正弦波・クリップ閾値 8.5%',
    'クリップ正弦波・クリップ閾値 8.6%',
    'クリップ正弦波・クリップ閾値 8.7%',
    'クリップ正弦波・クリップ閾値 8.8%',
    'クリップ正弦波・クリップ閾値 8.9%',
    'クリップ正弦波・クリップ閾値 9.0%',
    'クリップ正弦波・クリップ閾値 9.1%',
    'クリップ正弦波・クリップ閾値 9.2%',
    'クリップ正弦波・クリップ閾値 9.3%',
    'クリップ正弦波・クリップ閾値 9.4%',
    'クリップ正弦波・クリップ閾値 9.5%',
    'クリップ正弦波・クリップ閾値 9.6%',
    'クリップ正弦波・クリップ閾値 9.7%',
    'クリップ正弦波・クリップ閾値 9.8%',
    'クリップ正弦波・クリップ閾値 9.9%',
    'クリップ正弦波・クリップ閾値 10.0%',
    'クリップ正弦波・クリップ閾値 10.1%',
    'クリップ正弦波・クリップ閾値 10.2%',
    'クリップ正弦波・クリップ閾値 10.3%',
    'クリップ正弦波・クリップ閾値 10.4%',
    'クリップ正弦波・クリップ閾値 10.5%',
    'クリップ正弦波・クリップ閾値 10.6%',
    'クリップ正弦波・クリップ閾値 10.7%',
    'クリップ正弦波・クリップ閾値 10.8%',
    'クリップ正弦波・クリップ閾値 10.9%',
    'クリップ正弦波・クリップ閾値 11.0%',
    'クリップ正弦波・クリップ閾値 11.1%',
    'クリップ正弦波・クリップ閾値 11.2%',
    'クリップ正弦波・クリップ閾値 11.3%',
    'クリップ正弦波・クリップ閾値 11.4%',
    'クリップ正弦波・クリップ閾値 11.5%',
    'クリップ正弦波・クリップ閾値 11.6%',
    'クリップ正弦波・クリップ閾値 11.7%',
    'クリップ正弦波・クリップ閾値 11.8%',
    'クリップ正弦波・クリップ閾値 11.9%',
    'クリップ正弦波・クリップ閾値 12.0%',
    'クリップ正弦波・クリップ閾値 12.1%',
    'クリップ正弦波・クリップ閾値 12.2%',
    'クリップ正弦波・クリップ閾値 12.3%',
    'クリップ正弦波・クリップ閾値 12.4%',
    'クリップ正弦波・クリップ閾値 12.5%',
    'クリップ正弦波・クリップ閾値 12.6%',
    'クリップ正弦波・クリップ閾値 12.7%',
    'クリップ正弦波・クリップ閾値 12.8%',
    'クリップ正弦波・クリップ閾値 12.9%',
    'クリップ正弦波・クリップ閾値 13.0%',
    'クリップ正弦波・クリップ閾値 13.1%',
    'クリップ正弦波・クリップ閾値 13.2%',
    'クリップ正弦波・クリップ閾値 13.3%',
    'クリップ正弦波・クリップ閾値 13.4%',
    'クリップ正弦波・クリップ閾値 13.5%',
    'クリップ正弦波・クリップ閾値 13.6%',
    'クリップ正弦波・クリップ閾値 13.7%',
    'クリップ正弦波・クリップ閾値 13.8%',
    'クリップ正弦波・クリップ閾値 13.9%',
    'クリップ正弦波・クリップ閾値 14.0%',
    'クリップ正弦波・クリップ閾値 14.1%',
    'クリップ正弦波・クリップ閾値 14.2%',
    'クリップ正弦波・クリップ閾値 14.3%',
    'クリップ正弦波・クリップ閾値 14.4%',
    'クリップ正弦波・クリップ閾値 14.5%',
    'クリップ正弦波・クリップ閾値 14.6%',
    'クリップ正弦波・クリップ閾値 14.7%',
    'クリップ正弦波・クリップ閾値 14.8%',
    'クリップ正弦波・クリップ閾値 14.9%',
    'クリップ正弦波・クリップ閾値 15.0%',
    'クリップ正弦波・クリップ閾値 15.1%',
    'クリップ正弦波・クリップ閾値 15.2%',
    'クリップ正弦波・クリップ閾値 15.3%',
    'クリップ正弦波・クリップ閾値 15.4%',
    'クリップ正弦波・クリップ閾値 15.5%',
    'クリップ正弦波・クリップ閾値 15.6%',
    'クリップ正弦波・クリップ閾値 15.7%',
    'クリップ正弦波・クリップ閾値 15.8%',
    'クリップ正弦波・クリップ閾値 15.9%',
    'クリップ正弦波・クリップ閾値 16.0%',
    'クリップ正弦波・クリップ閾値 16.1%',
    'クリップ正弦波・クリップ閾値 16.2%',
    'クリップ正弦波・クリップ閾値 16.3%',
    'クリップ正弦波・クリップ閾値 16.4%',
    'クリップ正弦波・クリップ閾値 16.5%',
    'クリップ正弦波・クリップ閾値 16.6%',
    'クリップ正弦波・クリップ閾値 16.7%',
    'クリップ正弦波・クリップ閾値 16.8%',
    'クリップ正弦波・クリップ閾値 16.9%',
    'クリップ正弦波・クリップ閾値 17.0%',
    'クリップ正弦波・クリップ閾値 17.1%',
    'クリップ正弦波・クリップ閾値 17.2%',
    'クリップ正弦波・クリップ閾値 17.3%',
    'クリップ正弦波・クリップ閾値 17.4%',
    'クリップ正弦波・クリップ閾値 17.5%',
    'クリップ正弦波・クリップ閾値 17.6%',
    'クリップ正弦波・クリップ閾値 17.7%',
    'クリップ正弦波・クリップ閾値 17.8%',
    'クリップ正弦波・クリップ閾値 17.9%',
    'クリップ正弦波・クリップ閾値 18.0%',
    'クリップ正弦波・クリップ閾値 18.1%',
    'クリップ正弦波・クリップ閾値 18.2%',
    'クリップ正弦波・クリップ閾値 18.3%',
    'クリップ正弦波・クリップ閾値 18.4%',
    'クリップ正弦波・クリップ閾値 18.5%',
    'クリップ正弦波・クリップ閾値 18.6%',
    'クリップ正弦波・クリップ閾値 18.7%',
    'クリップ正弦波・クリップ閾値 18.8%',
    'クリップ正弦波・クリップ閾値 18.9%',
    'クリップ正弦波・クリップ閾値 19.0%',
    'クリップ正弦波・クリップ閾値 19.1%',
    'クリップ正弦波・クリップ閾値 19.2%',
    'クリップ正弦波・クリップ閾値 19.3%',
    'クリップ正弦波・クリップ閾値 19.4%',
    'クリップ正弦波・クリップ閾値 19.5%',
    'クリップ正弦波・クリップ閾値 19.6%',
    'クリップ正弦波・クリップ閾値 19.7%',
    'クリップ正弦波・クリップ閾値 19.8%',
    'クリップ正弦波・クリップ閾値 19.9%',
    'クリップ正弦波・クリップ閾値 20.0%',
    'クリップ正弦波・クリップ閾値 20.1%',
    'クリップ正弦波・クリップ閾値 20.2%',
    'クリップ正弦波・クリップ閾値 20.3%',
    'クリップ正弦波・クリップ閾値 20.4%',
    'クリップ正弦波・クリップ閾値 20.5%',
    'クリップ正弦波・クリップ閾値 20.6%',
    'クリップ正弦波・クリップ閾値 20.7%',
    'クリップ正弦波・クリップ閾値 20.8%',
    'クリップ正弦波・クリップ閾値 20.9%',
    'クリップ正弦波・クリップ閾値 21.0%',
    'クリップ正弦波・クリップ閾値 21.1%',
    'クリップ正弦波・クリップ閾値 21.2%',
    'クリップ正弦波・クリップ閾値 21.3%',
    'クリップ正弦波・クリップ閾値 21.4%',
    'クリップ正弦波・クリップ閾値 21.5%',
    'クリップ正弦波・クリップ閾値 21.6%',
    'クリップ正弦波・クリップ閾値 21.7%',
    'クリップ正弦波・クリップ閾値 21.8%',
    'クリップ正弦波・クリップ閾値 21.9%',
    'クリップ正弦波・クリップ閾値 22.0%',
    'クリップ正弦波・クリップ閾値 22.1%',
    'クリップ正弦波・クリップ閾値 22.2%',
    'クリップ正弦波・クリップ閾値 22.3%',
    'クリップ正弦波・クリップ閾値 22.4%',
    'クリップ正弦波・クリップ閾値 22.5%',
    'クリップ正弦波・クリップ閾値 22.6%',
    'クリップ正弦波・クリップ閾値 22.7%',
    'クリップ正弦波・クリップ閾値 22.8%',
    'クリップ正弦波・クリップ閾値 22.9%',
    'クリップ正弦波・クリップ閾値 23.0%',
    'クリップ正弦波・クリップ閾値 23.1%',
    'クリップ正弦波・クリップ閾値 23.2%',
    'クリップ正弦波・クリップ閾値 23.3%',
    'クリップ正弦波・クリップ閾値 23.4%',
    'クリップ正弦波・クリップ閾値 23.5%',
    'クリップ正弦波・クリップ閾値 23.6%',
    'クリップ正弦波・クリップ閾値 23.7%',
    'クリップ正弦波・クリップ閾値 23.8%',
    'クリップ正弦波・クリップ閾値 23.9%',
    'クリップ正弦波・クリップ閾値 24.0%',
    'クリップ正弦波・クリップ閾値 24.1%',
    'クリップ正弦波・クリップ閾値 24.2%',
    'クリップ正弦波・クリップ閾値 24.3%',
    'クリップ正弦波・クリップ閾値 24.4%',
    'クリップ正弦波・クリップ閾値 24.5%',
    'クリップ正弦波・クリップ閾値 24.6%',
    'クリップ正弦波・クリップ閾値 24.7%',
    'クリップ正弦波・クリップ閾値 24.8%',
    'クリップ正弦波・クリップ閾値 24.9%',
    'クリップ正弦波・クリップ閾値 25.0%',
    'クリップ正弦波・クリップ閾値 25.1%',
    'クリップ正弦波・クリップ閾値 25.2%',
    'クリップ正弦波・クリップ閾値 25.3%',
    'クリップ正弦波・クリップ閾値 25.4%',
    'クリップ正弦波・クリップ閾値 25.5%',
    'クリップ正弦波・クリップ閾値 25.6%',
    'クリップ正弦波・クリップ閾値 25.7%',
    'クリップ正弦波・クリップ閾値 25.8%',
    'クリップ正弦波・クリップ閾値 25.9%',
    'クリップ正弦波・クリップ閾値 26.0%',
    'クリップ正弦波・クリップ閾値 26.1%',
    'クリップ正弦波・クリップ閾値 26.2%',
    'クリップ正弦波・クリップ閾値 26.3%',
    'クリップ正弦波・クリップ閾値 26.4%',
    'クリップ正弦波・クリップ閾値 26.5%',
    'クリップ正弦波・クリップ閾値 26.6%',
    'クリップ正弦波・クリップ閾値 26.7%',
    'クリップ正弦波・クリップ閾値 26.8%',
    'クリップ正弦波・クリップ閾値 26.9%',
    'クリップ正弦波・クリップ閾値 27.0%',
    'クリップ正弦波・クリップ閾値 27.1%',
    'クリップ正弦波・クリップ閾値 27.2%',
    'クリップ正弦波・クリップ閾値 27.3%',
    'クリップ正弦波・クリップ閾値 27.4%',
    'クリップ正弦波・クリップ閾値 27.5%',
    'クリップ正弦波・クリップ閾値 27.6%',
    'クリップ正弦波・クリップ閾値 27.7%',
    'クリップ正弦波・クリップ閾値 27.8%',
    'クリップ正弦波・クリップ閾値 27.9%',
    'クリップ正弦波・クリップ閾値 28.0%',
    'クリップ正弦波・クリップ閾値 28.1%',
    'クリップ正弦波・クリップ閾値 28.2%',
    'クリップ正弦波・クリップ閾値 28.3%',
    'クリップ正弦波・クリップ閾値 28.4%',
    'クリップ正弦波・クリップ閾値 28.5%',
    'クリップ正弦波・クリップ閾値 28.6%',
    'クリップ正弦波・クリップ閾値 28.7%',
    'クリップ正弦波・クリップ閾値 28.8%',
    'クリップ正弦波・クリップ閾値 28.9%',
    'クリップ正弦波・クリップ閾値 29.0%',
    'クリップ正弦波・クリップ閾値 29.1%',
    'クリップ正弦波・クリップ閾値 29.2%',
    'クリップ正弦波・クリップ閾値 29.3%',
    'クリップ正弦波・クリップ閾値 29.4%',
    'クリップ正弦波・クリップ閾値 29.5%',
    'クリップ正弦波・クリップ閾値 29.6%',
    'クリップ正弦波・クリップ閾値 29.7%',
    'クリップ正弦波・クリップ閾値 29.8%',
    'クリップ正弦波・クリップ閾値 29.9%',
    'クリップ正弦波・クリップ閾値 30.0%',
    'クリップ正弦波・クリップ閾値 30.1%',
    'クリップ正弦波・クリップ閾値 30.2%',
    'クリップ正弦波・クリップ閾値 30.3%',
    'クリップ正弦波・クリップ閾値 30.4%',
    'クリップ正弦波・クリップ閾値 30.5%',
    'クリップ正弦波・クリップ閾値 30.6%',
    'クリップ正弦波・クリップ閾値 30.7%',
    'クリップ正弦波・クリップ閾値 30.8%',
    'クリップ正弦波・クリップ閾値 30.9%',
    'クリップ正弦波・クリップ閾値 31.0%',
    'クリップ正弦波・クリップ閾値 31.1%',
    'クリップ正弦波・クリップ閾値 31.2%',
    'クリップ正弦波・クリップ閾値 31.3%',
    'クリップ正弦波・クリップ閾値 31.4%',
    'クリップ正弦波・クリップ閾値 31.5%',
    'クリップ正弦波・クリップ閾値 31.6%',
    'クリップ正弦波・クリップ閾値 31.7%',
    'クリップ正弦波・クリップ閾値 31.8%',
    'クリップ正弦波・クリップ閾値 31.9%',
    'クリップ正弦波・クリップ閾値 32.0%',
    'クリップ正弦波・クリップ閾値 32.1%',
    'クリップ正弦波・クリップ閾値 32.2%',
    'クリップ正弦波・クリップ閾値 32.3%',
    'クリップ正弦波・クリップ閾値 32.4%',
    'クリップ正弦波・クリップ閾値 32.5%',
    'クリップ正弦波・クリップ閾値 32.6%',
    'クリップ正弦波・クリップ閾値 32.7%',
    'クリップ正弦波・クリップ閾値 32.8%',
    'クリップ正弦波・クリップ閾値 32.9%',
    'クリップ正弦波・クリップ閾値 33.0%',
    'クリップ正弦波・クリップ閾値 33.1%',
    'クリップ正弦波・クリップ閾値 33.2%',
    'クリップ正弦波・クリップ閾値 33.3%',
    'クリップ正弦波・クリップ閾値 33.4%',
    'クリップ正弦波・クリップ閾値 33.5%',
    'クリップ正弦波・クリップ閾値 33.6%',
    'クリップ正弦波・クリップ閾値 33.7%',
    'クリップ正弦波・クリップ閾値 33.8%',
    'クリップ正弦波・クリップ閾値 33.9%',
    'クリップ正弦波・クリップ閾値 34.0%',
    'クリップ正弦波・クリップ閾値 34.1%',
    'クリップ正弦波・クリップ閾値 34.2%',
    'クリップ正弦波・クリップ閾値 34.3%',
    'クリップ正弦波・クリップ閾値 34.4%',
    'クリップ正弦波・クリップ閾値 34.5%',
    'クリップ正弦波・クリップ閾値 34.6%',
    'クリップ正弦波・クリップ閾値 34.7%',
    'クリップ正弦波・クリップ閾値 34.8%',
    'クリップ正弦波・クリップ閾値 34.9%',
    'クリップ正弦波・クリップ閾値 35.0%',
    'クリップ正弦波・クリップ閾値 35.1%',
    'クリップ正弦波・クリップ閾値 35.2%',
    'クリップ正弦波・クリップ閾値 35.3%',
    'クリップ正弦波・クリップ閾値 35.4%',
    'クリップ正弦波・クリップ閾値 35.5%',
    'クリップ正弦波・クリップ閾値 35.6%',
    'クリップ正弦波・クリップ閾値 35.7%',
    'クリップ正弦波・クリップ閾値 35.8%',
    'クリップ正弦波・クリップ閾値 35.9%',
    'クリップ正弦波・クリップ閾値 36.0%',
    'クリップ正弦波・クリップ閾値 36.1%',
    'クリップ正弦波・クリップ閾値 36.2%',
    'クリップ正弦波・クリップ閾値 36.3%',
    'クリップ正弦波・クリップ閾値 36.4%',
    'クリップ正弦波・クリップ閾値 36.5%',
    'クリップ正弦波・クリップ閾値 36.6%',
    'クリップ正弦波・クリップ閾値 36.7%',
    'クリップ正弦波・クリップ閾値 36.8%',
    'クリップ正弦波・クリップ閾値 36.9%',
    'クリップ正弦波・クリップ閾値 37.0%',
    'クリップ正弦波・クリップ閾値 37.1%',
    'クリップ正弦波・クリップ閾値 37.2%',
    'クリップ正弦波・クリップ閾値 37.3%',
    'クリップ正弦波・クリップ閾値 37.4%',
    'クリップ正弦波・クリップ閾値 37.5%',
    'クリップ正弦波・クリップ閾値 37.6%',
    'クリップ正弦波・クリップ閾値 37.7%',
    'クリップ正弦波・クリップ閾値 37.8%',
    'クリップ正弦波・クリップ閾値 37.9%',
    'クリップ正弦波・クリップ閾値 38.0%',
    'クリップ正弦波・クリップ閾値 38.1%',
    'クリップ正弦波・クリップ閾値 38.2%',
    'クリップ正弦波・クリップ閾値 38.3%',
    'クリップ正弦波・クリップ閾値 38.4%',
    'クリップ正弦波・クリップ閾値 38.5%',
    'クリップ正弦波・クリップ閾値 38.6%',
    'クリップ正弦波・クリップ閾値 38.7%',
    'クリップ正弦波・クリップ閾値 38.8%',
    'クリップ正弦波・クリップ閾値 38.9%',
    'クリップ正弦波・クリップ閾値 39.0%',
    'クリップ正弦波・クリップ閾値 39.1%',
    'クリップ正弦波・クリップ閾値 39.2%',
    'クリップ正弦波・クリップ閾値 39.3%',
    'クリップ正弦波・クリップ閾値 39.4%',
    'クリップ正弦波・クリップ閾値 39.5%',
    'クリップ正弦波・クリップ閾値 39.6%',
    'クリップ正弦波・クリップ閾値 39.7%',
    'クリップ正弦波・クリップ閾値 39.8%',
    'クリップ正弦波・クリップ閾値 39.9%',
    'クリップ正弦波・クリップ閾値 40.0%',
    'クリップ正弦波・クリップ閾値 40.1%',
    'クリップ正弦波・クリップ閾値 40.2%',
    'クリップ正弦波・クリップ閾値 40.3%',
    'クリップ正弦波・クリップ閾値 40.4%',
    'クリップ正弦波・クリップ閾値 40.5%',
    'クリップ正弦波・クリップ閾値 40.6%',
    'クリップ正弦波・クリップ閾値 40.7%',
    'クリップ正弦波・クリップ閾値 40.8%',
    'クリップ正弦波・クリップ閾値 40.9%',
    'クリップ正弦波・クリップ閾値 41.0%',
    'クリップ正弦波・クリップ閾値 41.1%',
    'クリップ正弦波・クリップ閾値 41.2%',
    'クリップ正弦波・クリップ閾値 41.3%',
    'クリップ正弦波・クリップ閾値 41.4%',
    'クリップ正弦波・クリップ閾値 41.5%',
    'クリップ正弦波・クリップ閾値 41.6%',
    'クリップ正弦波・クリップ閾値 41.7%',
    'クリップ正弦波・クリップ閾値 41.8%',
    'クリップ正弦波・クリップ閾値 41.9%',
    'クリップ正弦波・クリップ閾値 42.0%',
    'クリップ正弦波・クリップ閾値 42.1%',
    'クリップ正弦波・クリップ閾値 42.2%',
    'クリップ正弦波・クリップ閾値 42.3%',
    'クリップ正弦波・クリップ閾値 42.4%',
    'クリップ正弦波・クリップ閾値 42.5%',
    'クリップ正弦波・クリップ閾値 42.6%',
    'クリップ正弦波・クリップ閾値 42.7%',
    'クリップ正弦波・クリップ閾値 42.8%',
    'クリップ正弦波・クリップ閾値 42.9%',
    'クリップ正弦波・クリップ閾値 43.0%',
    'クリップ正弦波・クリップ閾値 43.1%',
    'クリップ正弦波・クリップ閾値 43.2%',
    'クリップ正弦波・クリップ閾値 43.3%',
    'クリップ正弦波・クリップ閾値 43.4%',
    'クリップ正弦波・クリップ閾値 43.5%',
    'クリップ正弦波・クリップ閾値 43.6%',
    'クリップ正弦波・クリップ閾値 43.7%',
    'クリップ正弦波・クリップ閾値 43.8%',
    'クリップ正弦波・クリップ閾値 43.9%',
    'クリップ正弦波・クリップ閾値 44.0%',
    'クリップ正弦波・クリップ閾値 44.1%',
    'クリップ正弦波・クリップ閾値 44.2%',
    'クリップ正弦波・クリップ閾値 44.3%',
    'クリップ正弦波・クリップ閾値 44.4%',
    'クリップ正弦波・クリップ閾値 44.5%',
    'クリップ正弦波・クリップ閾値 44.6%',
    'クリップ正弦波・クリップ閾値 44.7%',
    'クリップ正弦波・クリップ閾値 44.8%',
    'クリップ正弦波・クリップ閾値 44.9%',
    'クリップ正弦波・クリップ閾値 45.0%',
    'クリップ正弦波・クリップ閾値 45.1%',
    'クリップ正弦波・クリップ閾値 45.2%',
    'クリップ正弦波・クリップ閾値 45.3%',
    'クリップ正弦波・クリップ閾値 45.4%',
    'クリップ正弦波・クリップ閾値 45.5%',
    'クリップ正弦波・クリップ閾値 45.6%',
    'クリップ正弦波・クリップ閾値 45.7%',
    'クリップ正弦波・クリップ閾値 45.8%',
    'クリップ正弦波・クリップ閾値 45.9%',
    'クリップ正弦波・クリップ閾値 46.0%',
    'クリップ正弦波・クリップ閾値 46.1%',
    'クリップ正弦波・クリップ閾値 46.2%',
    'クリップ正弦波・クリップ閾値 46.3%',
    'クリップ正弦波・クリップ閾値 46.4%',
    'クリップ正弦波・クリップ閾値 46.5%',
    'クリップ正弦波・クリップ閾値 46.6%',
    'クリップ正弦波・クリップ閾値 46.7%',
    'クリップ正弦波・クリップ閾値 46.8%',
    'クリップ正弦波・クリップ閾値 46.9%',
    'クリップ正弦波・クリップ閾値 47.0%',
    'クリップ正弦波・クリップ閾値 47.1%',
    'クリップ正弦波・クリップ閾値 47.2%',
    'クリップ正弦波・クリップ閾値 47.3%',
    'クリップ正弦波・クリップ閾値 47.4%',
    'クリップ正弦波・クリップ閾値 47.5%',
    'クリップ正弦波・クリップ閾値 47.6%',
    'クリップ正弦波・クリップ閾値 47.7%',
    'クリップ正弦波・クリップ閾値 47.8%',
    'クリップ正弦波・クリップ閾値 47.9%',
    'クリップ正弦波・クリップ閾値 48.0%',
    'クリップ正弦波・クリップ閾値 48.1%',
    'クリップ正弦波・クリップ閾値 48.2%',
    'クリップ正弦波・クリップ閾値 48.3%',
    'クリップ正弦波・クリップ閾値 48.4%',
    'クリップ正弦波・クリップ閾値 48.5%',
    'クリップ正弦波・クリップ閾値 48.6%',
    'クリップ正弦波・クリップ閾値 48.7%',
    'クリップ正弦波・クリップ閾値 48.8%',
    'クリップ正弦波・クリップ閾値 48.9%',
    'クリップ正弦波・クリップ閾値 49.0%',
    'サインべき乗波・指数 0.1',
    'サインべき乗波・指数 0.2',
    'サインべき乗波・指数 0.3',
    'サインべき乗波・指数 0.4',
    'サインべき乗波・指数 0.5',
    'サインべき乗波・指数 0.6',
    'サインべき乗波・指数 0.7',
    'サインべき乗波・指数 0.8',
    'サインべき乗波・指数 0.9',
    'サインべき乗波・指数 1.0',
    'サインべき乗波・指数 1.1',
    'サインべき乗波・指数 1.2',
    'サインべき乗波・指数 1.3',
    'サインべき乗波・指数 1.4',
    'サインべき乗波・指数 1.5',
    'サインべき乗波・指数 1.6',
    'サインべき乗波・指数 1.7',
    'サインべき乗波・指数 1.8',
    'サインべき乗波・指数 1.9',
    'サインべき乗波・指数 2.0',
    'サインべき乗波・指数 2.1',
    'サインべき乗波・指数 2.2',
    'サインべき乗波・指数 2.3',
    'サインべき乗波・指数 2.4',
    'サインべき乗波・指数 2.5',
    'サインべき乗波・指数 2.6',
    'サインべき乗波・指数 2.7',
    'サインべき乗波・指数 2.8',
    'サインべき乗波・指数 2.9',
    'サインべき乗波・指数 3.0',
    'サインべき乗波・指数 3.1',
    'サインべき乗波・指数 3.2',
    'サインべき乗波・指数 3.3',
    'サインべき乗波・指数 3.4',
    'サインべき乗波・指数 3.5',
    'サインべき乗波・指数 3.6',
    'サインべき乗波・指数 3.7',
    'サインべき乗波・指数 3.8',
    'サインべき乗波・指数 3.9',
    'サインべき乗波・指数 4.0',
    'サインべき乗波・指数 4.1',
    'サインべき乗波・指数 4.2',
    'サインべき乗波・指数 4.3',
    'サインべき乗波・指数 4.4',
    'サインべき乗波・指数 4.5',
    'サインべき乗波・指数 4.6',
    'サインべき乗波・指数 4.7',
    'サインべき乗波・指数 4.8',
    'サインべき乗波・指数 4.9',
    'サインべき乗波・指数 5.0',
    'サインべき乗波・指数 5.1',
    'サインべき乗波・指数 5.2',
    'サインべき乗波・指数 5.3',
    'サインべき乗波・指数 5.4',
    'サインべき乗波・指数 5.5',
    'サインべき乗波・指数 5.6',
    'サインべき乗波・指数 5.7',
    'サインべき乗波・指数 5.8',
    'サインべき乗波・指数 5.9',
    'サインべき乗波・指数 6.0',
    'サインべき乗波・指数 6.1',
    'サインべき乗波・指数 6.2',
    'サインべき乗波・指数 6.3',
    'サインべき乗波・指数 6.4',
    'サインべき乗波・指数 6.5',
    'サインべき乗波・指数 6.6',
    'サインべき乗波・指数 6.7',
    'サインべき乗波・指数 6.8',
    'サインべき乗波・指数 6.9',
    'サインべき乗波・指数 7.0',
    'サインべき乗波・指数 7.1',
    'サインべき乗波・指数 7.2',
    'サインべき乗波・指数 7.3',
    'サインべき乗波・指数 7.4',
    'サインべき乗波・指数 7.5',
    'サインべき乗波・指数 7.6',
    'サインべき乗波・指数 7.7',
    'サインべき乗波・指数 7.8',
    'サインべき乗波・指数 7.9',
    'サインべき乗波・指数 8.0',
    'サインべき乗波・指数 8.1',
    'サインべき乗波・指数 8.2',
    'サインべき乗波・指数 8.3',
    'サインべき乗波・指数 8.4',
    'サインべき乗波・指数 8.5',
    'サインべき乗波・指数 8.6',
    'サインべき乗波・指数 8.7',
    'サインべき乗波・指数 8.8',
    'サインべき乗波・指数 8.9',
    'サインべき乗波・指数 9.0',
    'サインべき乗波・指数 9.1',
    'サインべき乗波・指数 9.2',
    'サインべき乗波・指数 9.3',
    'サインべき乗波・指数 9.4',
    'サインべき乗波・指数 9.5',
    'サインべき乗波・指数 9.6',
    'サインべき乗波・指数 9.7',
    'サインべき乗波・指数 9.8',
    'サインべき乗波・指数 9.9',
    'サインべき乗波・指数 10.0',
    'サインべき乗波・指数 10.1',
    'サインべき乗波・指数 10.2',
    'サインべき乗波・指数 10.3',
    'サインべき乗波・指数 10.4',
    'サインべき乗波・指数 10.5',
    'サインべき乗波・指数 10.6',
    'サインべき乗波・指数 10.7',
    'サインべき乗波・指数 10.8',
    'サインべき乗波・指数 10.9',
    'サインべき乗波・指数 11.0',
    'サインべき乗波・指数 11.1',
    'サインべき乗波・指数 11.2',
    'サインべき乗波・指数 11.3',
    'サインべき乗波・指数 11.4',
    'サインべき乗波・指数 11.5',
    'サインべき乗波・指数 11.6',
    'サインべき乗波・指数 11.7',
    'サインべき乗波・指数 11.8',
    'サインべき乗波・指数 11.9',
    'サインべき乗波・指数 12.0',
    'サインべき乗波・指数 12.1',
    'サインべき乗波・指数 12.2',
    'サインべき乗波・指数 12.3',
    'サインべき乗波・指数 12.4',
    'サインべき乗波・指数 12.5',
    'サインべき乗波・指数 12.6',
    'サインべき乗波・指数 12.7',
    'サインべき乗波・指数 12.8',
    'サインべき乗波・指数 12.9',
    'サインべき乗波・指数 13.0',
    'サインべき乗波・指数 13.1',
    'サインべき乗波・指数 13.2',
    'サインべき乗波・指数 13.3',
    'サインべき乗波・指数 13.4',
    'サインべき乗波・指数 13.5',
    'サインべき乗波・指数 13.6',
    'サインべき乗波・指数 13.7',
    'サインべき乗波・指数 13.8',
    'サインべき乗波・指数 13.9',
    'サインべき乗波・指数 14.0',
    'サインべき乗波・指数 14.1',
    'サインべき乗波・指数 14.2',
    'サインべき乗波・指数 14.3',
    'サインべき乗波・指数 14.4',
    'サインべき乗波・指数 14.5',
    'サインべき乗波・指数 14.6',
    'サインべき乗波・指数 14.7',
    'サインべき乗波・指数 14.8',
    'サインべき乗波・指数 14.9',
    'サインべき乗波・指数 15.0',
    'サインべき乗波・指数 15.1',
    'サインべき乗波・指数 15.2',
    'サインべき乗波・指数 15.3',
    'サインべき乗波・指数 15.4',
    'サインべき乗波・指数 15.5',
    'サインべき乗波・指数 15.6',
    'サインべき乗波・指数 15.7',
    'サインべき乗波・指数 15.8',
    'サインべき乗波・指数 15.9',
    'サインべき乗波・指数 16.0',
    'サインべき乗波・指数 16.1',
    'サインべき乗波・指数 16.2',
    'サインべき乗波・指数 16.3',
    'サインべき乗波・指数 16.4',
    'サインべき乗波・指数 16.5',
    'サインべき乗波・指数 16.6',
    'サインべき乗波・指数 16.7',
    'サインべき乗波・指数 16.8',
    'サインべき乗波・指数 16.9',
    'サインべき乗波・指数 17.0',
    'サインべき乗波・指数 17.1',
    'サインべき乗波・指数 17.2',
    'サインべき乗波・指数 17.3',
    'サインべき乗波・指数 17.4',
    'サインべき乗波・指数 17.5',
    'サインべき乗波・指数 17.6',
    'サインべき乗波・指数 17.7',
    'サインべき乗波・指数 17.8',
    'サインべき乗波・指数 17.9',
    'サインべき乗波・指数 18.0',
    'サインべき乗波・指数 18.1',
    'サインべき乗波・指数 18.2',
    'サインべき乗波・指数 18.3',
    'サインべき乗波・指数 18.4',
    'サインべき乗波・指数 18.5',
    'サインべき乗波・指数 18.6',
    'サインべき乗波・指数 18.7',
    'サインべき乗波・指数 18.8',
    'サインべき乗波・指数 18.9',
    'サインべき乗波・指数 19.0',
    'サインべき乗波・指数 19.1',
    'サインべき乗波・指数 19.2',
    'サインべき乗波・指数 19.3',
    'サインべき乗波・指数 19.4',
    'サインべき乗波・指数 19.5',
    'サインべき乗波・指数 19.6',
    'サインべき乗波・指数 19.7',
    'サインべき乗波・指数 19.8',
    'サインべき乗波・指数 19.9',
    'サインべき乗波・指数 20.0',
    'サインべき乗波・指数 20.1',
    'サインべき乗波・指数 20.2',
    'サインべき乗波・指数 20.3',
    'サインべき乗波・指数 20.4',
    'サインべき乗波・指数 20.5',
    'サインべき乗波・指数 20.6',
    'サインべき乗波・指数 20.7',
    'サインべき乗波・指数 20.8',
    'サインべき乗波・指数 20.9',
    'サインべき乗波・指数 21.0',
    'サインべき乗波・指数 21.1',
    'サインべき乗波・指数 21.2',
    'サインべき乗波・指数 21.3',
    'サインべき乗波・指数 21.4',
    'サインべき乗波・指数 21.5',
    'サインべき乗波・指数 21.6',
    'サインべき乗波・指数 21.7',
    'サインべき乗波・指数 21.8',
    'サインべき乗波・指数 21.9',
    'サインべき乗波・指数 22.0',
    'サインべき乗波・指数 22.1',
    'サインべき乗波・指数 22.2',
    'サインべき乗波・指数 22.3',
    'サインべき乗波・指数 22.4',
    'サインべき乗波・指数 22.5',
    'サインべき乗波・指数 22.6',
    'サインべき乗波・指数 22.7',
    'サインべき乗波・指数 22.8',
    'サインべき乗波・指数 22.9',
    'サインべき乗波・指数 23.0',
    'サインべき乗波・指数 23.1',
    'サインべき乗波・指数 23.2',
    'サインべき乗波・指数 23.3',
    'サインべき乗波・指数 23.4',
    'サインべき乗波・指数 23.5',
    'サインべき乗波・指数 23.6',
    'サインべき乗波・指数 23.7',
    'サインべき乗波・指数 23.8',
    'サインべき乗波・指数 23.9',
    'サインべき乗波・指数 24.0',
    'サインべき乗波・指数 24.1',
    'サインべき乗波・指数 24.2',
    'サインべき乗波・指数 24.3',
    'サインべき乗波・指数 24.4',
    'サインべき乗波・指数 24.5',
    'サインべき乗波・指数 24.6',
    'サインべき乗波・指数 24.7',
    'サインべき乗波・指数 24.8',
    'サインべき乗波・指数 24.9',
    'サインべき乗波・指数 25.0',
    'サインべき乗波・指数 25.1',
    'サインべき乗波・指数 25.2',
    'サインべき乗波・指数 25.3',
    'サインべき乗波・指数 25.4',
    'サインべき乗波・指数 25.5',
    'サインべき乗波・指数 25.6',
    'サインべき乗波・指数 25.7',
    'サインべき乗波・指数 25.8',
    'サインべき乗波・指数 25.9',
    'サインべき乗波・指数 26.0',
    'サインべき乗波・指数 26.1',
    'サインべき乗波・指数 26.2',
    'サインべき乗波・指数 26.3',
    'サインべき乗波・指数 26.4',
    'サインべき乗波・指数 26.5',
    'サインべき乗波・指数 26.6',
    'サインべき乗波・指数 26.7',
    'サインべき乗波・指数 26.8',
    'サインべき乗波・指数 26.9',
    'サインべき乗波・指数 27.0',
    'サインべき乗波・指数 27.1',
    'サインべき乗波・指数 27.2',
    'サインべき乗波・指数 27.3',
    'サインべき乗波・指数 27.4',
    'サインべき乗波・指数 27.5',
    'サインべき乗波・指数 27.6',
    'サインべき乗波・指数 27.7',
    'サインべき乗波・指数 27.8',
    'サインべき乗波・指数 27.9',
    'サインべき乗波・指数 28.0',
    'サインべき乗波・指数 28.1',
    'サインべき乗波・指数 28.2',
    'サインべき乗波・指数 28.3',
    'サインべき乗波・指数 28.4',
    'サインべき乗波・指数 28.5',
    'サインべき乗波・指数 28.6',
    'サインべき乗波・指数 28.7',
    'サインべき乗波・指数 28.8',
    'サインべき乗波・指数 28.9',
    'サインべき乗波・指数 29.0',
    'サインべき乗波・指数 29.1',
    'サインべき乗波・指数 29.2',
    'サインべき乗波・指数 29.3',
    'サインべき乗波・指数 29.4',
    'サインべき乗波・指数 29.5',
    'サインべき乗波・指数 29.6',
    'サインべき乗波・指数 29.7',
    'サインべき乗波・指数 29.8',
    'サインべき乗波・指数 29.9',
    'サインべき乗波・指数 30.0',
    'サインべき乗波・指数 30.1',
    'サインべき乗波・指数 30.2',
    'サインべき乗波・指数 30.3',
    'サインべき乗波・指数 30.4',
    'サインべき乗波・指数 30.5',
    'サインべき乗波・指数 30.6',
    'サインべき乗波・指数 30.7',
    'サインべき乗波・指数 30.8',
    'サインべき乗波・指数 30.9',
    'サインべき乗波・指数 31.0',
    'サインべき乗波・指数 31.1',
    'サインべき乗波・指数 31.2',
    'サインべき乗波・指数 31.3',
    'サインべき乗波・指数 31.4',
    'サインべき乗波・指数 31.5',
    'サインべき乗波・指数 31.6',
    'サインべき乗波・指数 31.7',
    'サインべき乗波・指数 31.8',
    'サインべき乗波・指数 31.9',
    'サインべき乗波・指数 32.0',
    'サインべき乗波・指数 32.1',
    'サインべき乗波・指数 32.2',
    'サインべき乗波・指数 32.3',
    'サインべき乗波・指数 32.4',
    'サインべき乗波・指数 32.5',
    'サインべき乗波・指数 32.6',
    'サインべき乗波・指数 32.7',
    'サインべき乗波・指数 32.8',
    'サインべき乗波・指数 32.9',
    'サインべき乗波・指数 33.0',
    'サインべき乗波・指数 33.1',
    'サインべき乗波・指数 33.2',
    'サインべき乗波・指数 33.3',
    'サインべき乗波・指数 33.4',
    'サインべき乗波・指数 33.5',
    'サインべき乗波・指数 33.6',
    'サインべき乗波・指数 33.7',
    'サインべき乗波・指数 33.8',
    'サインべき乗波・指数 33.9',
    'サインべき乗波・指数 34.0',
    'サインべき乗波・指数 34.1',
    'サインべき乗波・指数 34.2',
    'サインべき乗波・指数 34.3',
    'サインべき乗波・指数 34.4',
    'サインべき乗波・指数 34.5',
    'サインべき乗波・指数 34.6',
    'サインべき乗波・指数 34.7',
    'サインべき乗波・指数 34.8',
    'サインべき乗波・指数 34.9',
    'サインべき乗波・指数 35.0',
    'サインべき乗波・指数 35.1',
    'サインべき乗波・指数 35.2',
    'サインべき乗波・指数 35.3',
    'サインべき乗波・指数 35.4',
    'サインべき乗波・指数 35.5',
    'サインべき乗波・指数 35.6',
    'サインべき乗波・指数 35.7',
    'サインべき乗波・指数 35.8',
    'サインべき乗波・指数 35.9',
    'サインべき乗波・指数 36.0',
    'サインべき乗波・指数 36.1',
    'サインべき乗波・指数 36.2',
    'サインべき乗波・指数 36.3',
    'サインべき乗波・指数 36.4',
    'サインべき乗波・指数 36.5',
    'サインべき乗波・指数 36.6',
    'サインべき乗波・指数 36.7',
    'サインべき乗波・指数 36.8',
    'サインべき乗波・指数 36.9',
    'サインべき乗波・指数 37.0',
    'サインべき乗波・指数 37.1',
    'サインべき乗波・指数 37.2',
    'サインべき乗波・指数 37.3',
    'サインべき乗波・指数 37.4',
    'サインべき乗波・指数 37.5',
    'サインべき乗波・指数 37.6',
    'サインべき乗波・指数 37.7',
    'サインべき乗波・指数 37.8',
    'サインべき乗波・指数 37.9',
    'サインべき乗波・指数 38.0',
    'サインべき乗波・指数 38.1',
    'サインべき乗波・指数 38.2',
    'サインべき乗波・指数 38.3',
    'サインべき乗波・指数 38.4',
    'サインべき乗波・指数 38.5',
    'サインべき乗波・指数 38.6',
    'サインべき乗波・指数 38.7',
    'サインべき乗波・指数 38.8',
    'サインべき乗波・指数 38.9',
    'サインべき乗波・指数 39.0',
    'サインべき乗波・指数 39.1',
    'サインべき乗波・指数 39.2',
    'サインべき乗波・指数 39.3',
    'サインべき乗波・指数 39.4',
    'サインべき乗波・指数 39.5',
    'サインべき乗波・指数 39.6',
    'サインべき乗波・指数 39.7',
    'サインべき乗波・指数 39.8',
    'サインべき乗波・指数 39.9',
    'サインべき乗波・指数 40.0',
    'サインべき乗波・指数 40.1',
    'サインべき乗波・指数 40.2',
    'サインべき乗波・指数 40.3',
    'サインべき乗波・指数 40.4',
    'サインべき乗波・指数 40.5',
    'サインべき乗波・指数 40.6',
    'サインべき乗波・指数 40.7',
    'サインべき乗波・指数 40.8',
    'サインべき乗波・指数 40.9',
    'サインべき乗波・指数 41.0',
    'サインべき乗波・指数 41.1',
    'サインべき乗波・指数 41.2',
    'サインべき乗波・指数 41.3',
    'サインべき乗波・指数 41.4',
    'サインべき乗波・指数 41.5',
    'サインべき乗波・指数 41.6',
    'サインべき乗波・指数 41.7',
    'サインべき乗波・指数 41.8',
    'サインべき乗波・指数 41.9',
    'サインべき乗波・指数 42.0',
    'サインべき乗波・指数 42.1',
    'サインべき乗波・指数 42.2',
    'サインべき乗波・指数 42.3',
    'サインべき乗波・指数 42.4',
    'サインべき乗波・指数 42.5',
    'サインべき乗波・指数 42.6',
    'サインべき乗波・指数 42.7',
    'サインべき乗波・指数 42.8',
    'サインべき乗波・指数 42.9',
    'サインべき乗波・指数 43.0',
    'サインべき乗波・指数 43.1',
    'サインべき乗波・指数 43.2',
    'サインべき乗波・指数 43.3',
    'サインべき乗波・指数 43.4',
    'サインべき乗波・指数 43.5',
    'サインべき乗波・指数 43.6',
    'サインべき乗波・指数 43.7',
    'サインべき乗波・指数 43.8',
    'サインべき乗波・指数 43.9',
    'サインべき乗波・指数 44.0',
    'サインべき乗波・指数 44.1',
    'サインべき乗波・指数 44.2',
    'サインべき乗波・指数 44.3',
    'サインべき乗波・指数 44.4',
    'サインべき乗波・指数 44.5',
    'サインべき乗波・指数 44.6',
    'サインべき乗波・指数 44.7',
    'サインべき乗波・指数 44.8',
    'サインべき乗波・指数 44.9',
    'サインべき乗波・指数 45.0',
    'サインべき乗波・指数 45.1',
    'サインべき乗波・指数 45.2',
    'サインべき乗波・指数 45.3',
    'サインべき乗波・指数 45.4',
    'サインべき乗波・指数 45.5',
    'サインべき乗波・指数 45.6',
    'サインべき乗波・指数 45.7',
    'サインべき乗波・指数 45.8',
    'サインべき乗波・指数 45.9',
    'サインべき乗波・指数 46.0',
    'サインべき乗波・指数 46.1',
    'サインべき乗波・指数 46.2',
    'サインべき乗波・指数 46.3',
    'サインべき乗波・指数 46.4',
    'サインべき乗波・指数 46.5',
    'サインべき乗波・指数 46.6',
    'サインべき乗波・指数 46.7',
    'サインべき乗波・指数 46.8',
    'サインべき乗波・指数 46.9',
    'サインべき乗波・指数 47.0',
    'サインべき乗波・指数 47.1',
    'サインべき乗波・指数 47.2',
    'サインべき乗波・指数 47.3',
    'サインべき乗波・指数 47.4',
    'サインべき乗波・指数 47.5',
    'サインべき乗波・指数 47.6',
    'サインべき乗波・指数 47.7',
    'サインべき乗波・指数 47.8',
    'サインべき乗波・指数 47.9',
    'サインべき乗波・指数 48.0',
    'サインべき乗波・指数 48.1',
    'サインべき乗波・指数 48.2',
    'サインべき乗波・指数 48.3',
    'サインべき乗波・指数 48.4',
    'サインべき乗波・指数 48.5',
    'サインべき乗波・指数 48.6',
    'サインべき乗波・指数 48.7',
    'サインべき乗波・指数 48.8',
    'サインべき乗波・指数 48.9',
    'サインべき乗波・指数 49.0',
    'sincパルス列・幅/周期 0.1%',
    'sincパルス列・幅/周期 0.2%',
    'sincパルス列・幅/周期 0.3%',
    'sincパルス列・幅/周期 0.4%',
    'sincパルス列・幅/周期 0.5%',
    'sincパルス列・幅/周期 0.6%',
    'sincパルス列・幅/周期 0.7%',
    'sincパルス列・幅/周期 0.8%',
    'sincパルス列・幅/周期 0.9%',
    'sincパルス列・幅/周期 1.0%',
    'sincパルス列・幅/周期 1.1%',
    'sincパルス列・幅/周期 1.2%',
    'sincパルス列・幅/周期 1.3%',
    'sincパルス列・幅/周期 1.4%',
    'sincパルス列・幅/周期 1.5%',
    'sincパルス列・幅/周期 1.6%',
    'sincパルス列・幅/周期 1.7%',
    'sincパルス列・幅/周期 1.8%',
    'sincパルス列・幅/周期 1.9%',
    'sincパルス列・幅/周期 2.0%',
    'sincパルス列・幅/周期 2.1%',
    'sincパルス列・幅/周期 2.2%',
    'sincパルス列・幅/周期 2.3%',
    'sincパルス列・幅/周期 2.4%',
    'sincパルス列・幅/周期 2.5%',
    'sincパルス列・幅/周期 2.6%',
    'sincパルス列・幅/周期 2.7%',
    'sincパルス列・幅/周期 2.8%',
    'sincパルス列・幅/周期 2.9%',
    'sincパルス列・幅/周期 3.0%',
    'sincパルス列・幅/周期 3.1%',
    'sincパルス列・幅/周期 3.2%',
    'sincパルス列・幅/周期 3.3%',
    'sincパルス列・幅/周期 3.4%',
    'sincパルス列・幅/周期 3.5%',
    'sincパルス列・幅/周期 3.6%',
    'sincパルス列・幅/周期 3.7%',
    'sincパルス列・幅/周期 3.8%',
    'sincパルス列・幅/周期 3.9%',
    'sincパルス列・幅/周期 4.0%',
    'sincパルス列・幅/周期 4.1%',
    'sincパルス列・幅/周期 4.2%',
    'sincパルス列・幅/周期 4.3%',
    'sincパルス列・幅/周期 4.4%',
    'sincパルス列・幅/周期 4.5%',
    'sincパルス列・幅/周期 4.6%',
    'sincパルス列・幅/周期 4.7%',
    'sincパルス列・幅/周期 4.8%',
    'sincパルス列・幅/周期 4.9%',
    'sincパルス列・幅/周期 5.0%',
    'sincパルス列・幅/周期 5.1%',
    'sincパルス列・幅/周期 5.2%',
    'sincパルス列・幅/周期 5.3%',
    'sincパルス列・幅/周期 5.4%',
    'sincパルス列・幅/周期 5.5%',
    'sincパルス列・幅/周期 5.6%',
    'sincパルス列・幅/周期 5.7%',
    'sincパルス列・幅/周期 5.8%',
    'sincパルス列・幅/周期 5.9%',
    'sincパルス列・幅/周期 6.0%',
    'sincパルス列・幅/周期 6.1%',
    'sincパルス列・幅/周期 6.2%',
    'sincパルス列・幅/周期 6.3%',
    'sincパルス列・幅/周期 6.4%',
    'sincパルス列・幅/周期 6.5%',
    'sincパルス列・幅/周期 6.6%',
    'sincパルス列・幅/周期 6.7%',
    'sincパルス列・幅/周期 6.8%',
    'sincパルス列・幅/周期 6.9%',
    'sincパルス列・幅/周期 7.0%',
    'sincパルス列・幅/周期 7.1%',
    'sincパルス列・幅/周期 7.2%',
    'sincパルス列・幅/周期 7.3%',
    'sincパルス列・幅/周期 7.4%',
    'sincパルス列・幅/周期 7.5%',
    'sincパルス列・幅/周期 7.6%',
    'sincパルス列・幅/周期 7.7%',
    'sincパルス列・幅/周期 7.8%',
    'sincパルス列・幅/周期 7.9%',
    'sincパルス列・幅/周期 8.0%',
    'sincパルス列・幅/周期 8.1%',
    'sincパルス列・幅/周期 8.2%',
    'sincパルス列・幅/周期 8.3%',
    'sincパルス列・幅/周期 8.4%',
    'sincパルス列・幅/周期 8.5%',
    'sincパルス列・幅/周期 8.6%',
    'sincパルス列・幅/周期 8.7%',
    'sincパルス列・幅/周期 8.8%',
    'sincパルス列・幅/周期 8.9%',
    'sincパルス列・幅/周期 9.0%',
    'sincパルス列・幅/周期 9.1%',
    'sincパルス列・幅/周期 9.2%',
    'sincパルス列・幅/周期 9.3%',
    'sincパルス列・幅/周期 9.4%',
    'sincパルス列・幅/周期 9.5%',
    'sincパルス列・幅/周期 9.6%',
    'sincパルス列・幅/周期 9.7%',
    'sincパルス列・幅/周期 9.8%',
    'sincパルス列・幅/周期 9.9%',
    'sincパルス列・幅/周期 10.0%',
    'sincパルス列・幅/周期 10.1%',
    'sincパルス列・幅/周期 10.2%',
    'sincパルス列・幅/周期 10.3%',
    'sincパルス列・幅/周期 10.4%',
    'sincパルス列・幅/周期 10.5%',
    'sincパルス列・幅/周期 10.6%',
    'sincパルス列・幅/周期 10.7%',
    'sincパルス列・幅/周期 10.8%',
    'sincパルス列・幅/周期 10.9%',
    'sincパルス列・幅/周期 11.0%',
    'sincパルス列・幅/周期 11.1%',
    'sincパルス列・幅/周期 11.2%',
    'sincパルス列・幅/周期 11.3%',
    'sincパルス列・幅/周期 11.4%',
    'sincパルス列・幅/周期 11.5%',
    'sincパルス列・幅/周期 11.6%',
    'sincパルス列・幅/周期 11.7%',
    'sincパルス列・幅/周期 11.8%',
    'sincパルス列・幅/周期 11.9%',
    'sincパルス列・幅/周期 12.0%',
    'sincパルス列・幅/周期 12.1%',
    'sincパルス列・幅/周期 12.2%',
    'sincパルス列・幅/周期 12.3%',
    'sincパルス列・幅/周期 12.4%',
    'sincパルス列・幅/周期 12.5%',
    'sincパルス列・幅/周期 12.6%',
    'sincパルス列・幅/周期 12.7%',
    'sincパルス列・幅/周期 12.8%',
    'sincパルス列・幅/周期 12.9%',
    'sincパルス列・幅/周期 13.0%',
    'sincパルス列・幅/周期 13.1%',
    'sincパルス列・幅/周期 13.2%',
    'sincパルス列・幅/周期 13.3%',
    'sincパルス列・幅/周期 13.4%',
    'sincパルス列・幅/周期 13.5%',
    'sincパルス列・幅/周期 13.6%',
    'sincパルス列・幅/周期 13.7%',
    'sincパルス列・幅/周期 13.8%',
    'sincパルス列・幅/周期 13.9%',
    'sincパルス列・幅/周期 14.0%',
    'sincパルス列・幅/周期 14.1%',
    'sincパルス列・幅/周期 14.2%',
    'sincパルス列・幅/周期 14.3%',
    'sincパルス列・幅/周期 14.4%',
    'sincパルス列・幅/周期 14.5%',
    'sincパルス列・幅/周期 14.6%',
    'sincパルス列・幅/周期 14.7%',
    'sincパルス列・幅/周期 14.8%',
    'sincパルス列・幅/周期 14.9%',
    'sincパルス列・幅/周期 15.0%',
    'sincパルス列・幅/周期 15.1%',
    'sincパルス列・幅/周期 15.2%',
    'sincパルス列・幅/周期 15.3%',
    'sincパルス列・幅/周期 15.4%',
    'sincパルス列・幅/周期 15.5%',
    'sincパルス列・幅/周期 15.6%',
    'sincパルス列・幅/周期 15.7%',
    'sincパルス列・幅/周期 15.8%',
    'sincパルス列・幅/周期 15.9%',
    'sincパルス列・幅/周期 16.0%',
    'sincパルス列・幅/周期 16.1%',
    'sincパルス列・幅/周期 16.2%',
    'sincパルス列・幅/周期 16.3%',
    'sincパルス列・幅/周期 16.4%',
    'sincパルス列・幅/周期 16.5%',
    'sincパルス列・幅/周期 16.6%',
    'sincパルス列・幅/周期 16.7%',
    'sincパルス列・幅/周期 16.8%',
    'sincパルス列・幅/周期 16.9%',
    'sincパルス列・幅/周期 17.0%',
    'sincパルス列・幅/周期 17.1%',
    'sincパルス列・幅/周期 17.2%',
    'sincパルス列・幅/周期 17.3%',
    'sincパルス列・幅/周期 17.4%',
    'sincパルス列・幅/周期 17.5%',
    'sincパルス列・幅/周期 17.6%',
    'sincパルス列・幅/周期 17.7%',
    'sincパルス列・幅/周期 17.8%',
    'sincパルス列・幅/周期 17.9%',
    'sincパルス列・幅/周期 18.0%',
    'sincパルス列・幅/周期 18.1%',
    'sincパルス列・幅/周期 18.2%',
    'sincパルス列・幅/周期 18.3%',
    'sincパルス列・幅/周期 18.4%',
    'sincパルス列・幅/周期 18.5%',
    'sincパルス列・幅/周期 18.6%',
    'sincパルス列・幅/周期 18.7%',
    'sincパルス列・幅/周期 18.8%',
    'sincパルス列・幅/周期 18.9%',
    'sincパルス列・幅/周期 19.0%',
    'sincパルス列・幅/周期 19.1%',
    'sincパルス列・幅/周期 19.2%',
    'sincパルス列・幅/周期 19.3%',
    'sincパルス列・幅/周期 19.4%',
    'sincパルス列・幅/周期 19.5%',
    'sincパルス列・幅/周期 19.6%',
    'sincパルス列・幅/周期 19.7%',
    'sincパルス列・幅/周期 19.8%',
    'sincパルス列・幅/周期 19.9%',
    'sincパルス列・幅/周期 20.0%',
    'sincパルス列・幅/周期 20.1%',
    'sincパルス列・幅/周期 20.2%',
    'sincパルス列・幅/周期 20.3%',
    'sincパルス列・幅/周期 20.4%',
    'sincパルス列・幅/周期 20.5%',
    'sincパルス列・幅/周期 20.6%',
    'sincパルス列・幅/周期 20.7%',
    'sincパルス列・幅/周期 20.8%',
    'sincパルス列・幅/周期 20.9%',
    'sincパルス列・幅/周期 21.0%',
    'sincパルス列・幅/周期 21.1%',
    'sincパルス列・幅/周期 21.2%',
    'sincパルス列・幅/周期 21.3%',
    'sincパルス列・幅/周期 21.4%',
    'sincパルス列・幅/周期 21.5%',
    'sincパルス列・幅/周期 21.6%',
    'sincパルス列・幅/周期 21.7%',
    'sincパルス列・幅/周期 21.8%',
    'sincパルス列・幅/周期 21.9%',
    'sincパルス列・幅/周期 22.0%',
    'sincパルス列・幅/周期 22.1%',
    'sincパルス列・幅/周期 22.2%',
    'sincパルス列・幅/周期 22.3%',
    'sincパルス列・幅/周期 22.4%',
    'sincパルス列・幅/周期 22.5%',
    'sincパルス列・幅/周期 22.6%',
    'sincパルス列・幅/周期 22.7%',
    'sincパルス列・幅/周期 22.8%',
    'sincパルス列・幅/周期 22.9%',
    'sincパルス列・幅/周期 23.0%',
    'sincパルス列・幅/周期 23.1%',
    'sincパルス列・幅/周期 23.2%',
    'sincパルス列・幅/周期 23.3%',
    'sincパルス列・幅/周期 23.4%',
    'sincパルス列・幅/周期 23.5%',
    'sincパルス列・幅/周期 23.6%',
    'sincパルス列・幅/周期 23.7%',
    'sincパルス列・幅/周期 23.8%',
    'sincパルス列・幅/周期 23.9%',
    'sincパルス列・幅/周期 24.0%',
    'sincパルス列・幅/周期 24.1%',
    'sincパルス列・幅/周期 24.2%',
    'sincパルス列・幅/周期 24.3%',
    'sincパルス列・幅/周期 24.4%',
    'sincパルス列・幅/周期 24.5%',
    'sincパルス列・幅/周期 24.6%',
    'sincパルス列・幅/周期 24.7%',
    'sincパルス列・幅/周期 24.8%',
    'sincパルス列・幅/周期 24.9%',
    'sincパルス列・幅/周期 25.0%',
    'sincパルス列・幅/周期 25.1%',
    'sincパルス列・幅/周期 25.2%',
    'sincパルス列・幅/周期 25.3%',
    'sincパルス列・幅/周期 25.4%',
    'sincパルス列・幅/周期 25.5%',
    'sincパルス列・幅/周期 25.6%',
    'sincパルス列・幅/周期 25.7%',
    'sincパルス列・幅/周期 25.8%',
    'sincパルス列・幅/周期 25.9%',
    'sincパルス列・幅/周期 26.0%',
    'sincパルス列・幅/周期 26.1%',
    'sincパルス列・幅/周期 26.2%',
    'sincパルス列・幅/周期 26.3%',
    'sincパルス列・幅/周期 26.4%',
    'sincパルス列・幅/周期 26.5%',
    'sincパルス列・幅/周期 26.6%',
    'sincパルス列・幅/周期 26.7%',
    'sincパルス列・幅/周期 26.8%',
    'sincパルス列・幅/周期 26.9%',
    'sincパルス列・幅/周期 27.0%',
    'sincパルス列・幅/周期 27.1%',
    'sincパルス列・幅/周期 27.2%',
    'sincパルス列・幅/周期 27.3%',
    'sincパルス列・幅/周期 27.4%',
    'sincパルス列・幅/周期 27.5%',
    'sincパルス列・幅/周期 27.6%',
    'sincパルス列・幅/周期 27.7%',
    'sincパルス列・幅/周期 27.8%',
    'sincパルス列・幅/周期 27.9%',
    'sincパルス列・幅/周期 28.0%',
    'sincパルス列・幅/周期 28.1%',
    'sincパルス列・幅/周期 28.2%',
    'sincパルス列・幅/周期 28.3%',
    'sincパルス列・幅/周期 28.4%',
    'sincパルス列・幅/周期 28.5%',
    'sincパルス列・幅/周期 28.6%',
    'sincパルス列・幅/周期 28.7%',
    'sincパルス列・幅/周期 28.8%',
    'sincパルス列・幅/周期 28.9%',
    'sincパルス列・幅/周期 29.0%',
    'sincパルス列・幅/周期 29.1%',
    'sincパルス列・幅/周期 29.2%',
    'sincパルス列・幅/周期 29.3%',
    'sincパルス列・幅/周期 29.4%',
    'sincパルス列・幅/周期 29.5%',
    'sincパルス列・幅/周期 29.6%',
    'sincパルス列・幅/周期 29.7%',
    'sincパルス列・幅/周期 29.8%',
    'sincパルス列・幅/周期 29.9%',
    'sincパルス列・幅/周期 30.0%',
    'sincパルス列・幅/周期 30.1%',
    'sincパルス列・幅/周期 30.2%',
    'sincパルス列・幅/周期 30.3%',
    'sincパルス列・幅/周期 30.4%',
    'sincパルス列・幅/周期 30.5%',
    'sincパルス列・幅/周期 30.6%',
    'sincパルス列・幅/周期 30.7%',
    'sincパルス列・幅/周期 30.8%',
    'sincパルス列・幅/周期 30.9%',
    'sincパルス列・幅/周期 31.0%',
    'sincパルス列・幅/周期 31.1%',
    'sincパルス列・幅/周期 31.2%',
    'sincパルス列・幅/周期 31.3%',
    'sincパルス列・幅/周期 31.4%',
    'sincパルス列・幅/周期 31.5%',
    'sincパルス列・幅/周期 31.6%',
    'sincパルス列・幅/周期 31.7%',
    'sincパルス列・幅/周期 31.8%',
    'sincパルス列・幅/周期 31.9%',
    'sincパルス列・幅/周期 32.0%',
    'sincパルス列・幅/周期 32.1%',
    'sincパルス列・幅/周期 32.2%',
    'sincパルス列・幅/周期 32.3%',
    'sincパルス列・幅/周期 32.4%',
    'sincパルス列・幅/周期 32.5%',
    'sincパルス列・幅/周期 32.6%',
    'sincパルス列・幅/周期 32.7%',
    'sincパルス列・幅/周期 32.8%',
    'sincパルス列・幅/周期 32.9%',
    'sincパルス列・幅/周期 33.0%',
    'sincパルス列・幅/周期 33.1%',
    'sincパルス列・幅/周期 33.2%',
    'sincパルス列・幅/周期 33.3%',
    'sincパルス列・幅/周期 33.4%',
    'sincパルス列・幅/周期 33.5%',
    'sincパルス列・幅/周期 33.6%',
    'sincパルス列・幅/周期 33.7%',
    'sincパルス列・幅/周期 33.8%',
    'sincパルス列・幅/周期 33.9%',
    'sincパルス列・幅/周期 34.0%',
    'sincパルス列・幅/周期 34.1%',
    'sincパルス列・幅/周期 34.2%',
    'sincパルス列・幅/周期 34.3%',
    'sincパルス列・幅/周期 34.4%',
    'sincパルス列・幅/周期 34.5%',
    'sincパルス列・幅/周期 34.6%',
    'sincパルス列・幅/周期 34.7%',
    'sincパルス列・幅/周期 34.8%',
    'sincパルス列・幅/周期 34.9%',
    'sincパルス列・幅/周期 35.0%',
    'sincパルス列・幅/周期 35.1%',
    'sincパルス列・幅/周期 35.2%',
    'sincパルス列・幅/周期 35.3%',
    'sincパルス列・幅/周期 35.4%',
    'sincパルス列・幅/周期 35.5%',
    'sincパルス列・幅/周期 35.6%',
    'sincパルス列・幅/周期 35.7%',
    'sincパルス列・幅/周期 35.8%',
    'sincパルス列・幅/周期 35.9%',
    'sincパルス列・幅/周期 36.0%',
    'sincパルス列・幅/周期 36.1%',
    'sincパルス列・幅/周期 36.2%',
    'sincパルス列・幅/周期 36.3%',
    'sincパルス列・幅/周期 36.4%',
    'sincパルス列・幅/周期 36.5%',
    'sincパルス列・幅/周期 36.6%',
    'sincパルス列・幅/周期 36.7%',
    'sincパルス列・幅/周期 36.8%',
    'sincパルス列・幅/周期 36.9%',
    'sincパルス列・幅/周期 37.0%',
    'sincパルス列・幅/周期 37.1%',
    'sincパルス列・幅/周期 37.2%',
    'sincパルス列・幅/周期 37.3%',
    'sincパルス列・幅/周期 37.4%',
    'sincパルス列・幅/周期 37.5%',
    'sincパルス列・幅/周期 37.6%',
    'sincパルス列・幅/周期 37.7%',
    'sincパルス列・幅/周期 37.8%',
    'sincパルス列・幅/周期 37.9%',
    'sincパルス列・幅/周期 38.0%',
    'sincパルス列・幅/周期 38.1%',
    'sincパルス列・幅/周期 38.2%',
    'sincパルス列・幅/周期 38.3%',
    'sincパルス列・幅/周期 38.4%',
    'sincパルス列・幅/周期 38.5%',
    'sincパルス列・幅/周期 38.6%',
    'sincパルス列・幅/周期 38.7%',
    'sincパルス列・幅/周期 38.8%',
    'sincパルス列・幅/周期 38.9%',
    'sincパルス列・幅/周期 39.0%',
    'sincパルス列・幅/周期 39.1%',
    'sincパルス列・幅/周期 39.2%',
    'sincパルス列・幅/周期 39.3%',
    'sincパルス列・幅/周期 39.4%',
    'sincパルス列・幅/周期 39.5%',
    'sincパルス列・幅/周期 39.6%',
    'sincパルス列・幅/周期 39.7%',
    'sincパルス列・幅/周期 39.8%',
    'sincパルス列・幅/周期 39.9%',
    'sincパルス列・幅/周期 40.0%',
    'sincパルス列・幅/周期 40.1%',
    'sincパルス列・幅/周期 40.2%',
    'sincパルス列・幅/周期 40.3%',
    'sincパルス列・幅/周期 40.4%',
    'sincパルス列・幅/周期 40.5%',
    'sincパルス列・幅/周期 40.6%',
    'sincパルス列・幅/周期 40.7%',
    'sincパルス列・幅/周期 40.8%',
    'sincパルス列・幅/周期 40.9%',
    'sincパルス列・幅/周期 41.0%',
    'sincパルス列・幅/周期 41.1%',
    'sincパルス列・幅/周期 41.2%',
    'sincパルス列・幅/周期 41.3%',
    'sincパルス列・幅/周期 41.4%',
    'sincパルス列・幅/周期 41.5%',
    'sincパルス列・幅/周期 41.6%',
    'sincパルス列・幅/周期 41.7%',
    'sincパルス列・幅/周期 41.8%',
    'sincパルス列・幅/周期 41.9%',
    'sincパルス列・幅/周期 42.0%',
    'sincパルス列・幅/周期 42.1%',
    'sincパルス列・幅/周期 42.2%',
    'sincパルス列・幅/周期 42.3%',
    'sincパルス列・幅/周期 42.4%',
    'sincパルス列・幅/周期 42.5%',
    'sincパルス列・幅/周期 42.6%',
    'sincパルス列・幅/周期 42.7%',
    'sincパルス列・幅/周期 42.8%',
    'sincパルス列・幅/周期 42.9%',
    'sincパルス列・幅/周期 43.0%',
    'sincパルス列・幅/周期 43.1%',
    'sincパルス列・幅/周期 43.2%',
    'sincパルス列・幅/周期 43.3%',
    'sincパルス列・幅/周期 43.4%',
    'sincパルス列・幅/周期 43.5%',
    'sincパルス列・幅/周期 43.6%',
    'sincパルス列・幅/周期 43.7%',
    'sincパルス列・幅/周期 43.8%',
    'sincパルス列・幅/周期 43.9%',
    'sincパルス列・幅/周期 44.0%',
    'sincパルス列・幅/周期 44.1%',
    'sincパルス列・幅/周期 44.2%',
    'sincパルス列・幅/周期 44.3%',
    'sincパルス列・幅/周期 44.4%',
    'sincパルス列・幅/周期 44.5%',
    'sincパルス列・幅/周期 44.6%',
    'sincパルス列・幅/周期 44.7%',
    'sincパルス列・幅/周期 44.8%',
    'sincパルス列・幅/周期 44.9%',
    'sincパルス列・幅/周期 45.0%',
    'sincパルス列・幅/周期 45.1%',
    'sincパルス列・幅/周期 45.2%',
    'sincパルス列・幅/周期 45.3%',
    'sincパルス列・幅/周期 45.4%',
    'sincパルス列・幅/周期 45.5%',
    'sincパルス列・幅/周期 45.6%',
    'sincパルス列・幅/周期 45.7%',
    'sincパルス列・幅/周期 45.8%',
    'sincパルス列・幅/周期 45.9%',
    'sincパルス列・幅/周期 46.0%',
    'sincパルス列・幅/周期 46.1%',
    'sincパルス列・幅/周期 46.2%',
    'sincパルス列・幅/周期 46.3%',
    'sincパルス列・幅/周期 46.4%',
    'sincパルス列・幅/周期 46.5%',
    'sincパルス列・幅/周期 46.6%',
    'sincパルス列・幅/周期 46.7%',
    'sincパルス列・幅/周期 46.8%',
    'sincパルス列・幅/周期 46.9%',
    'sincパルス列・幅/周期 47.0%',
    'sincパルス列・幅/周期 47.1%',
    'sincパルス列・幅/周期 47.2%',
    'sincパルス列・幅/周期 47.3%',
    'sincパルス列・幅/周期 47.4%',
    'sincパルス列・幅/周期 47.5%',
    'sincパルス列・幅/周期 47.6%',
    'sincパルス列・幅/周期 47.7%',
    'sincパルス列・幅/周期 47.8%',
    'sincパルス列・幅/周期 47.9%',
    'sincパルス列・幅/周期 48.0%',
    'sincパルス列・幅/周期 48.1%',
    'sincパルス列・幅/周期 48.2%',
    'sincパルス列・幅/周期 48.3%',
    'sincパルス列・幅/周期 48.4%',
    'sincパルス列・幅/周期 48.5%',
    'sincパルス列・幅/周期 48.6%',
    'sincパルス列・幅/周期 48.7%',
    'sincパルス列・幅/周期 48.8%',
    'sincパルス列・幅/周期 48.9%',
    'sincパルス列・幅/周期 49.0%',
    'リッカー波・幅/周期 0.1%',
    'リッカー波・幅/周期 0.2%',
    'リッカー波・幅/周期 0.3%',
    'リッカー波・幅/周期 0.4%',
    'リッカー波・幅/周期 0.5%',
    'リッカー波・幅/周期 0.6%',
    'リッカー波・幅/周期 0.7%',
    'リッカー波・幅/周期 0.8%',
    'リッカー波・幅/周期 0.9%',
    'リッカー波・幅/周期 1.0%',
    'リッカー波・幅/周期 1.1%',
    'リッカー波・幅/周期 1.2%',
    'リッカー波・幅/周期 1.3%',
    'リッカー波・幅/周期 1.4%',
    'リッカー波・幅/周期 1.5%',
    'リッカー波・幅/周期 1.6%',
    'リッカー波・幅/周期 1.7%',
    'リッカー波・幅/周期 1.8%',
    'リッカー波・幅/周期 1.9%',
    'リッカー波・幅/周期 2.0%',
    'リッカー波・幅/周期 2.1%',
    'リッカー波・幅/周期 2.2%',
    'リッカー波・幅/周期 2.3%',
    'リッカー波・幅/周期 2.4%',
    'リッカー波・幅/周期 2.5%',
    'リッカー波・幅/周期 2.6%',
    'リッカー波・幅/周期 2.7%',
    'リッカー波・幅/周期 2.8%',
    'リッカー波・幅/周期 2.9%',
    'リッカー波・幅/周期 3.0%',
    'リッカー波・幅/周期 3.1%',
    'リッカー波・幅/周期 3.2%',
    'リッカー波・幅/周期 3.3%',
    'リッカー波・幅/周期 3.4%',
    'リッカー波・幅/周期 3.5%',
    'リッカー波・幅/周期 3.6%',
    'リッカー波・幅/周期 3.7%',
    'リッカー波・幅/周期 3.8%',
    'リッカー波・幅/周期 3.9%',
    'リッカー波・幅/周期 4.0%',
    'リッカー波・幅/周期 4.1%',
    'リッカー波・幅/周期 4.2%',
    'リッカー波・幅/周期 4.3%',
    'リッカー波・幅/周期 4.4%',
    'リッカー波・幅/周期 4.5%',
    'リッカー波・幅/周期 4.6%',
    'リッカー波・幅/周期 4.7%',
    'リッカー波・幅/周期 4.8%',
    'リッカー波・幅/周期 4.9%',
    'リッカー波・幅/周期 5.0%',
    'リッカー波・幅/周期 5.1%',
    'リッカー波・幅/周期 5.2%',
    'リッカー波・幅/周期 5.3%',
    'リッカー波・幅/周期 5.4%',
    'リッカー波・幅/周期 5.5%',
    'リッカー波・幅/周期 5.6%',
    'リッカー波・幅/周期 5.7%',
    'リッカー波・幅/周期 5.8%',
    'リッカー波・幅/周期 5.9%',
    'リッカー波・幅/周期 6.0%',
    'リッカー波・幅/周期 6.1%',
    'リッカー波・幅/周期 6.2%',
    'リッカー波・幅/周期 6.3%',
    'リッカー波・幅/周期 6.4%',
    'リッカー波・幅/周期 6.5%',
    'リッカー波・幅/周期 6.6%',
    'リッカー波・幅/周期 6.7%',
    'リッカー波・幅/周期 6.8%',
    'リッカー波・幅/周期 6.9%',
    'リッカー波・幅/周期 7.0%',
    'リッカー波・幅/周期 7.1%',
    'リッカー波・幅/周期 7.2%',
    'リッカー波・幅/周期 7.3%',
    'リッカー波・幅/周期 7.4%',
    'リッカー波・幅/周期 7.5%',
    'リッカー波・幅/周期 7.6%',
    'リッカー波・幅/周期 7.7%',
    'リッカー波・幅/周期 7.8%',
    'リッカー波・幅/周期 7.9%',
    'リッカー波・幅/周期 8.0%',
    'リッカー波・幅/周期 8.1%',
    'リッカー波・幅/周期 8.2%',
    'リッカー波・幅/周期 8.3%',
    'リッカー波・幅/周期 8.4%',
    'リッカー波・幅/周期 8.5%',
    'リッカー波・幅/周期 8.6%',
    'リッカー波・幅/周期 8.7%',
    'リッカー波・幅/周期 8.8%',
    'リッカー波・幅/周期 8.9%',
    'リッカー波・幅/周期 9.0%',
    'リッカー波・幅/周期 9.1%',
    'リッカー波・幅/周期 9.2%',
    'リッカー波・幅/周期 9.3%',
    'リッカー波・幅/周期 9.4%',
    'リッカー波・幅/周期 9.5%',
    'リッカー波・幅/周期 9.6%',
    'リッカー波・幅/周期 9.7%',
    'リッカー波・幅/周期 9.8%',
    'リッカー波・幅/周期 9.9%',
    'リッカー波・幅/周期 10.0%',
    'リッカー波・幅/周期 10.1%',
    'リッカー波・幅/周期 10.2%',
    'リッカー波・幅/周期 10.3%',
    'リッカー波・幅/周期 10.4%',
    'リッカー波・幅/周期 10.5%',
    'リッカー波・幅/周期 10.6%',
    'リッカー波・幅/周期 10.7%',
    'リッカー波・幅/周期 10.8%',
    'リッカー波・幅/周期 10.9%',
    'リッカー波・幅/周期 11.0%',
    'リッカー波・幅/周期 11.1%',
    'リッカー波・幅/周期 11.2%',
    'リッカー波・幅/周期 11.3%',
    'リッカー波・幅/周期 11.4%',
    'リッカー波・幅/周期 11.5%',
    'リッカー波・幅/周期 11.6%',
    'リッカー波・幅/周期 11.7%',
    'リッカー波・幅/周期 11.8%',
    'リッカー波・幅/周期 11.9%',
    'リッカー波・幅/周期 12.0%',
    'リッカー波・幅/周期 12.1%',
    'リッカー波・幅/周期 12.2%',
    'リッカー波・幅/周期 12.3%',
    'リッカー波・幅/周期 12.4%',
    'リッカー波・幅/周期 12.5%',
    'リッカー波・幅/周期 12.6%',
    'リッカー波・幅/周期 12.7%',
    'リッカー波・幅/周期 12.8%',
    'リッカー波・幅/周期 12.9%',
    'リッカー波・幅/周期 13.0%',
    'リッカー波・幅/周期 13.1%',
    'リッカー波・幅/周期 13.2%',
    'リッカー波・幅/周期 13.3%',
    'リッカー波・幅/周期 13.4%',
    'リッカー波・幅/周期 13.5%',
    'リッカー波・幅/周期 13.6%',
    'リッカー波・幅/周期 13.7%',
    'リッカー波・幅/周期 13.8%',
    'リッカー波・幅/周期 13.9%',
    'リッカー波・幅/周期 14.0%',
    'リッカー波・幅/周期 14.1%',
    'リッカー波・幅/周期 14.2%',
    'リッカー波・幅/周期 14.3%',
    'リッカー波・幅/周期 14.4%',
    'リッカー波・幅/周期 14.5%',
    'リッカー波・幅/周期 14.6%',
    'リッカー波・幅/周期 14.7%',
    'リッカー波・幅/周期 14.8%',
    'リッカー波・幅/周期 14.9%',
    'リッカー波・幅/周期 15.0%',
    'リッカー波・幅/周期 15.1%',
    'リッカー波・幅/周期 15.2%',
    'リッカー波・幅/周期 15.3%',
    'リッカー波・幅/周期 15.4%',
    'リッカー波・幅/周期 15.5%',
    'リッカー波・幅/周期 15.6%',
    'リッカー波・幅/周期 15.7%',
    'リッカー波・幅/周期 15.8%',
    'リッカー波・幅/周期 15.9%',
    'リッカー波・幅/周期 16.0%',
    'リッカー波・幅/周期 16.1%',
    'リッカー波・幅/周期 16.2%',
    'リッカー波・幅/周期 16.3%',
    'リッカー波・幅/周期 16.4%',
    'リッカー波・幅/周期 16.5%',
    'リッカー波・幅/周期 16.6%',
    'リッカー波・幅/周期 16.7%',
    'リッカー波・幅/周期 16.8%',
    'リッカー波・幅/周期 16.9%',
    'リッカー波・幅/周期 17.0%',
    'リッカー波・幅/周期 17.1%',
    'リッカー波・幅/周期 17.2%',
    'リッカー波・幅/周期 17.3%',
    'リッカー波・幅/周期 17.4%',
    'リッカー波・幅/周期 17.5%',
    'リッカー波・幅/周期 17.6%',
    'リッカー波・幅/周期 17.7%',
    'リッカー波・幅/周期 17.8%',
    'リッカー波・幅/周期 17.9%',
    'リッカー波・幅/周期 18.0%',
    'リッカー波・幅/周期 18.1%',
    'リッカー波・幅/周期 18.2%',
    'リッカー波・幅/周期 18.3%',
    'リッカー波・幅/周期 18.4%',
    'リッカー波・幅/周期 18.5%',
    'リッカー波・幅/周期 18.6%',
    'リッカー波・幅/周期 18.7%',
    'リッカー波・幅/周期 18.8%',
    'リッカー波・幅/周期 18.9%',
    'リッカー波・幅/周期 19.0%',
    'リッカー波・幅/周期 19.1%',
    'リッカー波・幅/周期 19.2%',
    'リッカー波・幅/周期 19.3%',
    'リッカー波・幅/周期 19.4%',
    'リッカー波・幅/周期 19.5%',
    'リッカー波・幅/周期 19.6%',
    'リッカー波・幅/周期 19.7%',
    'リッカー波・幅/周期 19.8%',
    'リッカー波・幅/周期 19.9%',
    'リッカー波・幅/周期 20.0%',
    'リッカー波・幅/周期 20.1%',
    'リッカー波・幅/周期 20.2%',
    'リッカー波・幅/周期 20.3%',
    'リッカー波・幅/周期 20.4%',
    'リッカー波・幅/周期 20.5%',
    'リッカー波・幅/周期 20.6%',
    'リッカー波・幅/周期 20.7%',
    'リッカー波・幅/周期 20.8%',
    'リッカー波・幅/周期 20.9%',
    'リッカー波・幅/周期 21.0%',
    'リッカー波・幅/周期 21.1%',
    'リッカー波・幅/周期 21.2%',
    'リッカー波・幅/周期 21.3%',
    'リッカー波・幅/周期 21.4%',
    'リッカー波・幅/周期 21.5%',
    'リッカー波・幅/周期 21.6%',
    'リッカー波・幅/周期 21.7%',
    'リッカー波・幅/周期 21.8%',
    'リッカー波・幅/周期 21.9%',
    'リッカー波・幅/周期 22.0%',
    'リッカー波・幅/周期 22.1%',
    'リッカー波・幅/周期 22.2%',
    'リッカー波・幅/周期 22.3%',
    'リッカー波・幅/周期 22.4%',
    'リッカー波・幅/周期 22.5%',
    'リッカー波・幅/周期 22.6%',
    'リッカー波・幅/周期 22.7%',
    'リッカー波・幅/周期 22.8%',
    'リッカー波・幅/周期 22.9%',
    'リッカー波・幅/周期 23.0%',
    'リッカー波・幅/周期 23.1%',
    'リッカー波・幅/周期 23.2%',
    'リッカー波・幅/周期 23.3%',
    'リッカー波・幅/周期 23.4%',
    'リッカー波・幅/周期 23.5%',
    'リッカー波・幅/周期 23.6%',
    'リッカー波・幅/周期 23.7%',
    'リッカー波・幅/周期 23.8%',
    'リッカー波・幅/周期 23.9%',
    'リッカー波・幅/周期 24.0%',
    'リッカー波・幅/周期 24.1%',
    'リッカー波・幅/周期 24.2%',
    'リッカー波・幅/周期 24.3%',
    'リッカー波・幅/周期 24.4%',
    'リッカー波・幅/周期 24.5%',
    'リッカー波・幅/周期 24.6%',
    'リッカー波・幅/周期 24.7%',
    'リッカー波・幅/周期 24.8%',
    'リッカー波・幅/周期 24.9%',
    'リッカー波・幅/周期 25.0%',
    'リッカー波・幅/周期 25.1%',
    'リッカー波・幅/周期 25.2%',
    'リッカー波・幅/周期 25.3%',
    'リッカー波・幅/周期 25.4%',
    'リッカー波・幅/周期 25.5%',
    'リッカー波・幅/周期 25.6%',
    'リッカー波・幅/周期 25.7%',
    'リッカー波・幅/周期 25.8%',
    'リッカー波・幅/周期 25.9%',
    'リッカー波・幅/周期 26.0%',
    'リッカー波・幅/周期 26.1%',
    'リッカー波・幅/周期 26.2%',
    'リッカー波・幅/周期 26.3%',
    'リッカー波・幅/周期 26.4%',
    'リッカー波・幅/周期 26.5%',
    'リッカー波・幅/周期 26.6%',
    'リッカー波・幅/周期 26.7%',
    'リッカー波・幅/周期 26.8%',
    'リッカー波・幅/周期 26.9%',
    'リッカー波・幅/周期 27.0%',
    'リッカー波・幅/周期 27.1%',
    'リッカー波・幅/周期 27.2%',
    'リッカー波・幅/周期 27.3%',
    'リッカー波・幅/周期 27.4%',
    'リッカー波・幅/周期 27.5%',
    'リッカー波・幅/周期 27.6%',
    'リッカー波・幅/周期 27.7%',
    'リッカー波・幅/周期 27.8%',
    'リッカー波・幅/周期 27.9%',
    'リッカー波・幅/周期 28.0%',
    'リッカー波・幅/周期 28.1%',
    'リッカー波・幅/周期 28.2%',
    'リッカー波・幅/周期 28.3%',
    'リッカー波・幅/周期 28.4%',
    'リッカー波・幅/周期 28.5%',
    'リッカー波・幅/周期 28.6%',
    'リッカー波・幅/周期 28.7%',
    'リッカー波・幅/周期 28.8%',
    'リッカー波・幅/周期 28.9%',
    'リッカー波・幅/周期 29.0%',
    'リッカー波・幅/周期 29.1%',
    'リッカー波・幅/周期 29.2%',
    'リッカー波・幅/周期 29.3%',
    'リッカー波・幅/周期 29.4%',
    'リッカー波・幅/周期 29.5%',
    'リッカー波・幅/周期 29.6%',
    'リッカー波・幅/周期 29.7%',
    'リッカー波・幅/周期 29.8%',
    'リッカー波・幅/周期 29.9%',
    'リッカー波・幅/周期 30.0%',
    'リッカー波・幅/周期 30.1%',
    'リッカー波・幅/周期 30.2%',
    'リッカー波・幅/周期 30.3%',
    'リッカー波・幅/周期 30.4%',
    'リッカー波・幅/周期 30.5%',
    'リッカー波・幅/周期 30.6%',
    'リッカー波・幅/周期 30.7%',
    'リッカー波・幅/周期 30.8%',
    'リッカー波・幅/周期 30.9%',
    'リッカー波・幅/周期 31.0%',
    'リッカー波・幅/周期 31.1%',
    'リッカー波・幅/周期 31.2%',
    'リッカー波・幅/周期 31.3%',
    'リッカー波・幅/周期 31.4%',
    'リッカー波・幅/周期 31.5%',
    'リッカー波・幅/周期 31.6%',
    'リッカー波・幅/周期 31.7%',
    'リッカー波・幅/周期 31.8%',
    'リッカー波・幅/周期 31.9%',
    'リッカー波・幅/周期 32.0%',
    'リッカー波・幅/周期 32.1%',
    'リッカー波・幅/周期 32.2%',
    'リッカー波・幅/周期 32.3%',
    'リッカー波・幅/周期 32.4%',
    'リッカー波・幅/周期 32.5%',
    'リッカー波・幅/周期 32.6%',
    'リッカー波・幅/周期 32.7%',
    'リッカー波・幅/周期 32.8%',
    'リッカー波・幅/周期 32.9%',
    'リッカー波・幅/周期 33.0%',
    'リッカー波・幅/周期 33.1%',
    'リッカー波・幅/周期 33.2%',
    'リッカー波・幅/周期 33.3%',
    'リッカー波・幅/周期 33.4%',
    'リッカー波・幅/周期 33.5%',
    'リッカー波・幅/周期 33.6%',
    'リッカー波・幅/周期 33.7%',
    'リッカー波・幅/周期 33.8%',
    'リッカー波・幅/周期 33.9%',
    'リッカー波・幅/周期 34.0%',
    'リッカー波・幅/周期 34.1%',
    'リッカー波・幅/周期 34.2%',
    'リッカー波・幅/周期 34.3%',
    'リッカー波・幅/周期 34.4%',
    'リッカー波・幅/周期 34.5%',
    'リッカー波・幅/周期 34.6%',
    'リッカー波・幅/周期 34.7%',
    'リッカー波・幅/周期 34.8%',
    'リッカー波・幅/周期 34.9%',
    'リッカー波・幅/周期 35.0%',
    'リッカー波・幅/周期 35.1%',
    'リッカー波・幅/周期 35.2%',
    'リッカー波・幅/周期 35.3%',
    'リッカー波・幅/周期 35.4%',
    'リッカー波・幅/周期 35.5%',
    'リッカー波・幅/周期 35.6%',
    'リッカー波・幅/周期 35.7%',
    'リッカー波・幅/周期 35.8%',
    'リッカー波・幅/周期 35.9%',
    'リッカー波・幅/周期 36.0%',
    'リッカー波・幅/周期 36.1%',
    'リッカー波・幅/周期 36.2%',
    'リッカー波・幅/周期 36.3%',
    'リッカー波・幅/周期 36.4%',
    'リッカー波・幅/周期 36.5%',
    'リッカー波・幅/周期 36.6%',
    'リッカー波・幅/周期 36.7%',
    'リッカー波・幅/周期 36.8%',
    'リッカー波・幅/周期 36.9%',
    'リッカー波・幅/周期 37.0%',
    'リッカー波・幅/周期 37.1%',
    'リッカー波・幅/周期 37.2%',
    'リッカー波・幅/周期 37.3%',
    'リッカー波・幅/周期 37.4%',
    'リッカー波・幅/周期 37.5%',
    'リッカー波・幅/周期 37.6%',
    'リッカー波・幅/周期 37.7%',
    'リッカー波・幅/周期 37.8%',
    'リッカー波・幅/周期 37.9%',
    'リッカー波・幅/周期 38.0%',
    'リッカー波・幅/周期 38.1%',
    'リッカー波・幅/周期 38.2%',
    'リッカー波・幅/周期 38.3%',
    'リッカー波・幅/周期 38.4%',
    'リッカー波・幅/周期 38.5%',
    'リッカー波・幅/周期 38.6%',
    'リッカー波・幅/周期 38.7%',
    'リッカー波・幅/周期 38.8%',
    'リッカー波・幅/周期 38.9%',
    'リッカー波・幅/周期 39.0%',
    'リッカー波・幅/周期 39.1%',
    'リッカー波・幅/周期 39.2%',
    'リッカー波・幅/周期 39.3%',
    'リッカー波・幅/周期 39.4%',
    'リッカー波・幅/周期 39.5%',
    'リッカー波・幅/周期 39.6%',
    'リッカー波・幅/周期 39.7%',
    'リッカー波・幅/周期 39.8%',
    'リッカー波・幅/周期 39.9%',
    'リッカー波・幅/周期 40.0%',
    'リッカー波・幅/周期 40.1%',
    'リッカー波・幅/周期 40.2%',
    'リッカー波・幅/周期 40.3%',
    'リッカー波・幅/周期 40.4%',
    'リッカー波・幅/周期 40.5%',
    'リッカー波・幅/周期 40.6%',
    'リッカー波・幅/周期 40.7%',
    'リッカー波・幅/周期 40.8%',
    'リッカー波・幅/周期 40.9%',
    'リッカー波・幅/周期 41.0%',
    'リッカー波・幅/周期 41.1%',
    'リッカー波・幅/周期 41.2%',
    'リッカー波・幅/周期 41.3%',
    'リッカー波・幅/周期 41.4%',
    'リッカー波・幅/周期 41.5%',
    'リッカー波・幅/周期 41.6%',
    'リッカー波・幅/周期 41.7%',
    'リッカー波・幅/周期 41.8%',
    'リッカー波・幅/周期 41.9%',
    'リッカー波・幅/周期 42.0%',
    'リッカー波・幅/周期 42.1%',
    'リッカー波・幅/周期 42.2%',
    'リッカー波・幅/周期 42.3%',
    'リッカー波・幅/周期 42.4%',
    'リッカー波・幅/周期 42.5%',
    'リッカー波・幅/周期 42.6%',
    'リッカー波・幅/周期 42.7%',
    'リッカー波・幅/周期 42.8%',
    'リッカー波・幅/周期 42.9%',
    'リッカー波・幅/周期 43.0%',
    'リッカー波・幅/周期 43.1%',
    'リッカー波・幅/周期 43.2%',
    'リッカー波・幅/周期 43.3%',
    'リッカー波・幅/周期 43.4%',
    'リッカー波・幅/周期 43.5%',
    'リッカー波・幅/周期 43.6%',
    'リッカー波・幅/周期 43.7%',
    'リッカー波・幅/周期 43.8%',
    'リッカー波・幅/周期 43.9%',
    'リッカー波・幅/周期 44.0%',
    'リッカー波・幅/周期 44.1%',
    'リッカー波・幅/周期 44.2%',
    'リッカー波・幅/周期 44.3%',
    'リッカー波・幅/周期 44.4%',
    'リッカー波・幅/周期 44.5%',
    'リッカー波・幅/周期 44.6%',
    'リッカー波・幅/周期 44.7%',
    'リッカー波・幅/周期 44.8%',
    'リッカー波・幅/周期 44.9%',
    'リッカー波・幅/周期 45.0%',
    'リッカー波・幅/周期 45.1%',
    'リッカー波・幅/周期 45.2%',
    'リッカー波・幅/周期 45.3%',
    'リッカー波・幅/周期 45.4%',
    'リッカー波・幅/周期 45.5%',
    'リッカー波・幅/周期 45.6%',
    'リッカー波・幅/周期 45.7%',
    'リッカー波・幅/周期 45.8%',
    'リッカー波・幅/周期 45.9%',
    'リッカー波・幅/周期 46.0%',
    'リッカー波・幅/周期 46.1%',
    'リッカー波・幅/周期 46.2%',
    'リッカー波・幅/周期 46.3%',
    'リッカー波・幅/周期 46.4%',
    'リッカー波・幅/周期 46.5%',
    'リッカー波・幅/周期 46.6%',
    'リッカー波・幅/周期 46.7%',
    'リッカー波・幅/周期 46.8%',
    'リッカー波・幅/周期 46.9%',
    'リッカー波・幅/周期 47.0%',
    'リッカー波・幅/周期 47.1%',
    'リッカー波・幅/周期 47.2%',
    'リッカー波・幅/周期 47.3%',
    'リッカー波・幅/周期 47.4%',
    'リッカー波・幅/周期 47.5%',
    'リッカー波・幅/周期 47.6%',
    'リッカー波・幅/周期 47.7%',
    'リッカー波・幅/周期 47.8%',
    'リッカー波・幅/周期 47.9%',
    'リッカー波・幅/周期 48.0%',
    'リッカー波・幅/周期 48.1%',
    'リッカー波・幅/周期 48.2%',
    'リッカー波・幅/周期 48.3%',
    'リッカー波・幅/周期 48.4%',
    'リッカー波・幅/周期 48.5%',
    'リッカー波・幅/周期 48.6%',
    'リッカー波・幅/周期 48.7%',
    'リッカー波・幅/周期 48.8%',
    'リッカー波・幅/周期 48.9%',
    'リッカー波・幅/周期 49.0%',
    'Morlet波・幅/周期 0.1%',
    'Morlet波・幅/周期 0.2%',
    'Morlet波・幅/周期 0.3%',
    'Morlet波・幅/周期 0.4%',
    'Morlet波・幅/周期 0.5%',
    'Morlet波・幅/周期 0.6%',
    'Morlet波・幅/周期 0.7%',
    'Morlet波・幅/周期 0.8%',
    'Morlet波・幅/周期 0.9%',
    'Morlet波・幅/周期 1.0%',
    'Morlet波・幅/周期 1.1%',
    'Morlet波・幅/周期 1.2%',
    'Morlet波・幅/周期 1.3%',
    'Morlet波・幅/周期 1.4%',
    'Morlet波・幅/周期 1.5%',
    'Morlet波・幅/周期 1.6%',
    'Morlet波・幅/周期 1.7%',
    'Morlet波・幅/周期 1.8%',
    'Morlet波・幅/周期 1.9%',
    'Morlet波・幅/周期 2.0%',
    'Morlet波・幅/周期 2.1%',
    'Morlet波・幅/周期 2.2%',
    'Morlet波・幅/周期 2.3%',
    'Morlet波・幅/周期 2.4%',
    'Morlet波・幅/周期 2.5%',
    'Morlet波・幅/周期 2.6%',
    'Morlet波・幅/周期 2.7%',
    'Morlet波・幅/周期 2.8%',
    'Morlet波・幅/周期 2.9%',
    'Morlet波・幅/周期 3.0%',
    'Morlet波・幅/周期 3.1%',
    'Morlet波・幅/周期 3.2%',
    'Morlet波・幅/周期 3.3%',
    'Morlet波・幅/周期 3.4%',
    'Morlet波・幅/周期 3.5%',
    'Morlet波・幅/周期 3.6%',
    'Morlet波・幅/周期 3.7%',
    'Morlet波・幅/周期 3.8%',
    'Morlet波・幅/周期 3.9%',
    'Morlet波・幅/周期 4.0%',
    'Morlet波・幅/周期 4.1%',
    'Morlet波・幅/周期 4.2%',
    'Morlet波・幅/周期 4.3%',
    'Morlet波・幅/周期 4.4%',
    'Morlet波・幅/周期 4.5%',
    'Morlet波・幅/周期 4.6%',
    'Morlet波・幅/周期 4.7%',
    'Morlet波・幅/周期 4.8%',
    'Morlet波・幅/周期 4.9%',
    'Morlet波・幅/周期 5.0%',
    'Morlet波・幅/周期 5.1%',
    'Morlet波・幅/周期 5.2%',
    'Morlet波・幅/周期 5.3%',
    'Morlet波・幅/周期 5.4%',
    'Morlet波・幅/周期 5.5%',
    'Morlet波・幅/周期 5.6%',
    'Morlet波・幅/周期 5.7%',
    'Morlet波・幅/周期 5.8%',
    'Morlet波・幅/周期 5.9%',
    'Morlet波・幅/周期 6.0%',
    'Morlet波・幅/周期 6.1%',
    'Morlet波・幅/周期 6.2%',
    'Morlet波・幅/周期 6.3%',
    'Morlet波・幅/周期 6.4%',
    'Morlet波・幅/周期 6.5%',
    'Morlet波・幅/周期 6.6%',
    'Morlet波・幅/周期 6.7%',
    'Morlet波・幅/周期 6.8%',
    'Morlet波・幅/周期 6.9%',
    'Morlet波・幅/周期 7.0%',
    'Morlet波・幅/周期 7.1%',
    'Morlet波・幅/周期 7.2%',
    'Morlet波・幅/周期 7.3%',
    'Morlet波・幅/周期 7.4%',
    'Morlet波・幅/周期 7.5%',
    'Morlet波・幅/周期 7.6%',
    'Morlet波・幅/周期 7.7%',
    'Morlet波・幅/周期 7.8%',
    'Morlet波・幅/周期 7.9%',
    'Morlet波・幅/周期 8.0%',
    'Morlet波・幅/周期 8.1%',
    'Morlet波・幅/周期 8.2%',
    'Morlet波・幅/周期 8.3%',
    'Morlet波・幅/周期 8.4%',
    'Morlet波・幅/周期 8.5%',
    'Morlet波・幅/周期 8.6%',
    'Morlet波・幅/周期 8.7%',
    'Morlet波・幅/周期 8.8%',
    'Morlet波・幅/周期 8.9%',
    'Morlet波・幅/周期 9.0%',
    'Morlet波・幅/周期 9.1%',
    'Morlet波・幅/周期 9.2%',
    'Morlet波・幅/周期 9.3%',
    'Morlet波・幅/周期 9.4%',
    'Morlet波・幅/周期 9.5%',
    'Morlet波・幅/周期 9.6%',
    'Morlet波・幅/周期 9.7%',
    'Morlet波・幅/周期 9.8%',
    'Morlet波・幅/周期 9.9%',
    'Morlet波・幅/周期 10.0%',
    'Morlet波・幅/周期 10.1%',
    'Morlet波・幅/周期 10.2%',
    'Morlet波・幅/周期 10.3%',
    'Morlet波・幅/周期 10.4%',
    'Morlet波・幅/周期 10.5%',
    'Morlet波・幅/周期 10.6%',
    'Morlet波・幅/周期 10.7%',
    'Morlet波・幅/周期 10.8%',
    'Morlet波・幅/周期 10.9%',
    'Morlet波・幅/周期 11.0%',
    'Morlet波・幅/周期 11.1%',
    'Morlet波・幅/周期 11.2%',
    'Morlet波・幅/周期 11.3%',
    'Morlet波・幅/周期 11.4%',
    'Morlet波・幅/周期 11.5%',
    'Morlet波・幅/周期 11.6%',
    'Morlet波・幅/周期 11.7%',
    'Morlet波・幅/周期 11.8%',
    'Morlet波・幅/周期 11.9%',
    'Morlet波・幅/周期 12.0%',
    'Morlet波・幅/周期 12.1%',
    'Morlet波・幅/周期 12.2%',
    'Morlet波・幅/周期 12.3%',
    'Morlet波・幅/周期 12.4%',
    'Morlet波・幅/周期 12.5%',
    'Morlet波・幅/周期 12.6%',
    'Morlet波・幅/周期 12.7%',
    'Morlet波・幅/周期 12.8%',
    'Morlet波・幅/周期 12.9%',
    'Morlet波・幅/周期 13.0%',
    'Morlet波・幅/周期 13.1%',
    'Morlet波・幅/周期 13.2%',
    'Morlet波・幅/周期 13.3%',
    'Morlet波・幅/周期 13.4%',
    'Morlet波・幅/周期 13.5%',
    'Morlet波・幅/周期 13.6%',
    'Morlet波・幅/周期 13.7%',
    'Morlet波・幅/周期 13.8%',
    'Morlet波・幅/周期 13.9%',
    'Morlet波・幅/周期 14.0%',
    'Morlet波・幅/周期 14.1%',
    'Morlet波・幅/周期 14.2%',
    'Morlet波・幅/周期 14.3%',
    'Morlet波・幅/周期 14.4%',
    'Morlet波・幅/周期 14.5%',
    'Morlet波・幅/周期 14.6%',
    'Morlet波・幅/周期 14.7%',
    'Morlet波・幅/周期 14.8%',
    'Morlet波・幅/周期 14.9%',
    'Morlet波・幅/周期 15.0%',
    'Morlet波・幅/周期 15.1%',
    'Morlet波・幅/周期 15.2%',
    'Morlet波・幅/周期 15.3%',
    'Morlet波・幅/周期 15.4%',
    'Morlet波・幅/周期 15.5%',
    'Morlet波・幅/周期 15.6%',
    'Morlet波・幅/周期 15.7%',
    'Morlet波・幅/周期 15.8%',
    'Morlet波・幅/周期 15.9%',
    'Morlet波・幅/周期 16.0%',
    'Morlet波・幅/周期 16.1%',
    'Morlet波・幅/周期 16.2%',
    'Morlet波・幅/周期 16.3%',
    'Morlet波・幅/周期 16.4%',
    'Morlet波・幅/周期 16.5%',
    'Morlet波・幅/周期 16.6%',
    'Morlet波・幅/周期 16.7%',
    'Morlet波・幅/周期 16.8%',
    'Morlet波・幅/周期 16.9%',
    'Morlet波・幅/周期 17.0%',
    'Morlet波・幅/周期 17.1%',
    'Morlet波・幅/周期 17.2%',
    'Morlet波・幅/周期 17.3%',
    'Morlet波・幅/周期 17.4%',
    'Morlet波・幅/周期 17.5%',
    'Morlet波・幅/周期 17.6%',
    'Morlet波・幅/周期 17.7%',
    'Morlet波・幅/周期 17.8%',
    'Morlet波・幅/周期 17.9%',
    'Morlet波・幅/周期 18.0%',
    'Morlet波・幅/周期 18.1%',
    'Morlet波・幅/周期 18.2%',
    'Morlet波・幅/周期 18.3%',
    'Morlet波・幅/周期 18.4%',
    'Morlet波・幅/周期 18.5%',
    'Morlet波・幅/周期 18.6%',
    'Morlet波・幅/周期 18.7%',
    'Morlet波・幅/周期 18.8%',
    'Morlet波・幅/周期 18.9%',
    'Morlet波・幅/周期 19.0%',
    'Morlet波・幅/周期 19.1%',
    'Morlet波・幅/周期 19.2%',
    'Morlet波・幅/周期 19.3%',
    'Morlet波・幅/周期 19.4%',
    'Morlet波・幅/周期 19.5%',
    'Morlet波・幅/周期 19.6%',
    'Morlet波・幅/周期 19.7%',
    'Morlet波・幅/周期 19.8%',
    'Morlet波・幅/周期 19.9%',
    'Morlet波・幅/周期 20.0%',
    'Morlet波・幅/周期 20.1%',
    'Morlet波・幅/周期 20.2%',
    'Morlet波・幅/周期 20.3%',
    'Morlet波・幅/周期 20.4%',
    'Morlet波・幅/周期 20.5%',
    'Morlet波・幅/周期 20.6%',
    'Morlet波・幅/周期 20.7%',
    'Morlet波・幅/周期 20.8%',
    'Morlet波・幅/周期 20.9%',
    'Morlet波・幅/周期 21.0%',
    'Morlet波・幅/周期 21.1%',
    'Morlet波・幅/周期 21.2%',
    'Morlet波・幅/周期 21.3%',
    'Morlet波・幅/周期 21.4%',
    'Morlet波・幅/周期 21.5%',
    'Morlet波・幅/周期 21.6%',
    'Morlet波・幅/周期 21.7%',
    'Morlet波・幅/周期 21.8%',
    'Morlet波・幅/周期 21.9%',
    'Morlet波・幅/周期 22.0%',
    'Morlet波・幅/周期 22.1%',
    'Morlet波・幅/周期 22.2%',
    'Morlet波・幅/周期 22.3%',
    'Morlet波・幅/周期 22.4%',
    'Morlet波・幅/周期 22.5%',
    'Morlet波・幅/周期 22.6%',
    'Morlet波・幅/周期 22.7%',
    'Morlet波・幅/周期 22.8%',
    'Morlet波・幅/周期 22.9%',
    'Morlet波・幅/周期 23.0%',
    'Morlet波・幅/周期 23.1%',
    'Morlet波・幅/周期 23.2%',
    'Morlet波・幅/周期 23.3%',
    'Morlet波・幅/周期 23.4%',
    'Morlet波・幅/周期 23.5%',
    'Morlet波・幅/周期 23.6%',
    'Morlet波・幅/周期 23.7%',
    'Morlet波・幅/周期 23.8%',
    'Morlet波・幅/周期 23.9%',
    'Morlet波・幅/周期 24.0%',
    'Morlet波・幅/周期 24.1%',
    'Morlet波・幅/周期 24.2%',
    'Morlet波・幅/周期 24.3%',
    'Morlet波・幅/周期 24.4%',
    'Morlet波・幅/周期 24.5%',
    'Morlet波・幅/周期 24.6%',
    'Morlet波・幅/周期 24.7%',
    'Morlet波・幅/周期 24.8%',
    'Morlet波・幅/周期 24.9%',
    'Morlet波・幅/周期 25.0%',
    'Morlet波・幅/周期 25.1%',
    'Morlet波・幅/周期 25.2%',
    'Morlet波・幅/周期 25.3%',
    'Morlet波・幅/周期 25.4%',
    'Morlet波・幅/周期 25.5%',
    'Morlet波・幅/周期 25.6%',
    'Morlet波・幅/周期 25.7%',
    'Morlet波・幅/周期 25.8%',
    'Morlet波・幅/周期 25.9%',
    'Morlet波・幅/周期 26.0%',
    'Morlet波・幅/周期 26.1%',
    'Morlet波・幅/周期 26.2%',
    'Morlet波・幅/周期 26.3%',
    'Morlet波・幅/周期 26.4%',
    'Morlet波・幅/周期 26.5%',
    'Morlet波・幅/周期 26.6%',
    'Morlet波・幅/周期 26.7%',
    'Morlet波・幅/周期 26.8%',
    'Morlet波・幅/周期 26.9%',
    'Morlet波・幅/周期 27.0%',
    'Morlet波・幅/周期 27.1%',
    'Morlet波・幅/周期 27.2%',
    'Morlet波・幅/周期 27.3%',
    'Morlet波・幅/周期 27.4%',
    'Morlet波・幅/周期 27.5%',
    'Morlet波・幅/周期 27.6%',
    'Morlet波・幅/周期 27.7%',
    'Morlet波・幅/周期 27.8%',
    'Morlet波・幅/周期 27.9%',
    'Morlet波・幅/周期 28.0%',
    'Morlet波・幅/周期 28.1%',
    'Morlet波・幅/周期 28.2%',
    'Morlet波・幅/周期 28.3%',
    'Morlet波・幅/周期 28.4%',
    'Morlet波・幅/周期 28.5%',
    'Morlet波・幅/周期 28.6%',
    'Morlet波・幅/周期 28.7%',
    'Morlet波・幅/周期 28.8%',
    'Morlet波・幅/周期 28.9%',
    'Morlet波・幅/周期 29.0%',
    'Morlet波・幅/周期 29.1%',
    'Morlet波・幅/周期 29.2%',
    'Morlet波・幅/周期 29.3%',
    'Morlet波・幅/周期 29.4%',
    'Morlet波・幅/周期 29.5%',
    'Morlet波・幅/周期 29.6%',
    'Morlet波・幅/周期 29.7%',
    'Morlet波・幅/周期 29.8%',
    'Morlet波・幅/周期 29.9%',
    'Morlet波・幅/周期 30.0%',
    'Morlet波・幅/周期 30.1%',
    'Morlet波・幅/周期 30.2%',
    'Morlet波・幅/周期 30.3%',
    'Morlet波・幅/周期 30.4%',
    'Morlet波・幅/周期 30.5%',
    'Morlet波・幅/周期 30.6%',
    'Morlet波・幅/周期 30.7%',
    'Morlet波・幅/周期 30.8%',
    'Morlet波・幅/周期 30.9%',
    'Morlet波・幅/周期 31.0%',
    'Morlet波・幅/周期 31.1%',
    'Morlet波・幅/周期 31.2%',
    'Morlet波・幅/周期 31.3%',
    'Morlet波・幅/周期 31.4%',
    'Morlet波・幅/周期 31.5%',
    'Morlet波・幅/周期 31.6%',
    'Morlet波・幅/周期 31.7%',
    'Morlet波・幅/周期 31.8%',
    'Morlet波・幅/周期 31.9%',
    'Morlet波・幅/周期 32.0%',
    'Morlet波・幅/周期 32.1%',
    'Morlet波・幅/周期 32.2%',
    'Morlet波・幅/周期 32.3%',
    'Morlet波・幅/周期 32.4%',
    'Morlet波・幅/周期 32.5%',
    'Morlet波・幅/周期 32.6%',
    'Morlet波・幅/周期 32.7%',
    'Morlet波・幅/周期 32.8%',
    'Morlet波・幅/周期 32.9%',
    'Morlet波・幅/周期 33.0%',
    'Morlet波・幅/周期 33.1%',
    'Morlet波・幅/周期 33.2%',
    'Morlet波・幅/周期 33.3%',
    'Morlet波・幅/周期 33.4%',
    'Morlet波・幅/周期 33.5%',
    'Morlet波・幅/周期 33.6%',
    'Morlet波・幅/周期 33.7%',
    'Morlet波・幅/周期 33.8%',
    'Morlet波・幅/周期 33.9%',
    'Morlet波・幅/周期 34.0%',
    'Morlet波・幅/周期 34.1%',
    'Morlet波・幅/周期 34.2%',
    'Morlet波・幅/周期 34.3%',
    'Morlet波・幅/周期 34.4%',
    'Morlet波・幅/周期 34.5%',
    'Morlet波・幅/周期 34.6%',
    'Morlet波・幅/周期 34.7%',
    'Morlet波・幅/周期 34.8%',
    'Morlet波・幅/周期 34.9%',
    'Morlet波・幅/周期 35.0%',
    'Morlet波・幅/周期 35.1%',
    'Morlet波・幅/周期 35.2%',
    'Morlet波・幅/周期 35.3%',
    'Morlet波・幅/周期 35.4%',
    'Morlet波・幅/周期 35.5%',
    'Morlet波・幅/周期 35.6%',
    'Morlet波・幅/周期 35.7%',
    'Morlet波・幅/周期 35.8%',
    'Morlet波・幅/周期 35.9%',
    'Morlet波・幅/周期 36.0%',
    'Morlet波・幅/周期 36.1%',
    'Morlet波・幅/周期 36.2%',
    'Morlet波・幅/周期 36.3%',
    'Morlet波・幅/周期 36.4%',
    'Morlet波・幅/周期 36.5%',
    'Morlet波・幅/周期 36.6%',
    'Morlet波・幅/周期 36.7%',
    'Morlet波・幅/周期 36.8%',
    'Morlet波・幅/周期 36.9%',
    'Morlet波・幅/周期 37.0%',
    'Morlet波・幅/周期 37.1%',
    'Morlet波・幅/周期 37.2%',
    'Morlet波・幅/周期 37.3%',
    'Morlet波・幅/周期 37.4%',
    'Morlet波・幅/周期 37.5%',
    'Morlet波・幅/周期 37.6%',
    'Morlet波・幅/周期 37.7%',
    'Morlet波・幅/周期 37.8%',
    'Morlet波・幅/周期 37.9%',
    'Morlet波・幅/周期 38.0%',
    'Morlet波・幅/周期 38.1%',
    'Morlet波・幅/周期 38.2%',
    'Morlet波・幅/周期 38.3%',
    'Morlet波・幅/周期 38.4%',
    'Morlet波・幅/周期 38.5%',
    'Morlet波・幅/周期 38.6%',
    'Morlet波・幅/周期 38.7%',
    'Morlet波・幅/周期 38.8%',
    'Morlet波・幅/周期 38.9%',
    'Morlet波・幅/周期 39.0%',
    'Morlet波・幅/周期 39.1%',
    'Morlet波・幅/周期 39.2%',
    'Morlet波・幅/周期 39.3%',
    'Morlet波・幅/周期 39.4%',
    'Morlet波・幅/周期 39.5%',
    'Morlet波・幅/周期 39.6%',
    'Morlet波・幅/周期 39.7%',
    'Morlet波・幅/周期 39.8%',
    'Morlet波・幅/周期 39.9%',
    'Morlet波・幅/周期 40.0%',
    'Morlet波・幅/周期 40.1%',
    'Morlet波・幅/周期 40.2%',
    'Morlet波・幅/周期 40.3%',
    'Morlet波・幅/周期 40.4%',
    'Morlet波・幅/周期 40.5%',
    'Morlet波・幅/周期 40.6%',
    'Morlet波・幅/周期 40.7%',
    'Morlet波・幅/周期 40.8%',
    'Morlet波・幅/周期 40.9%',
    'Morlet波・幅/周期 41.0%',
    'Morlet波・幅/周期 41.1%',
    'Morlet波・幅/周期 41.2%',
    'Morlet波・幅/周期 41.3%',
    'Morlet波・幅/周期 41.4%',
    'Morlet波・幅/周期 41.5%',
    'Morlet波・幅/周期 41.6%',
    'Morlet波・幅/周期 41.7%',
    'Morlet波・幅/周期 41.8%',
    'Morlet波・幅/周期 41.9%',
    'Morlet波・幅/周期 42.0%',
    'Morlet波・幅/周期 42.1%',
    'Morlet波・幅/周期 42.2%',
    'Morlet波・幅/周期 42.3%',
    'Morlet波・幅/周期 42.4%',
    'Morlet波・幅/周期 42.5%',
    'Morlet波・幅/周期 42.6%',
    'Morlet波・幅/周期 42.7%',
    'Morlet波・幅/周期 42.8%',
    'Morlet波・幅/周期 42.9%',
    'Morlet波・幅/周期 43.0%',
    'Morlet波・幅/周期 43.1%',
    'Morlet波・幅/周期 43.2%',
    'Morlet波・幅/周期 43.3%',
    'Morlet波・幅/周期 43.4%',
    'Morlet波・幅/周期 43.5%',
    'Morlet波・幅/周期 43.6%',
    'Morlet波・幅/周期 43.7%',
    'Morlet波・幅/周期 43.8%',
    'Morlet波・幅/周期 43.9%',
    'Morlet波・幅/周期 44.0%',
    'Morlet波・幅/周期 44.1%',
    'Morlet波・幅/周期 44.2%',
    'Morlet波・幅/周期 44.3%',
    'Morlet波・幅/周期 44.4%',
    'Morlet波・幅/周期 44.5%',
    'Morlet波・幅/周期 44.6%',
    'Morlet波・幅/周期 44.7%',
    'Morlet波・幅/周期 44.8%',
    'Morlet波・幅/周期 44.9%',
    'Morlet波・幅/周期 45.0%',
    'Morlet波・幅/周期 45.1%',
    'Morlet波・幅/周期 45.2%',
    'Morlet波・幅/周期 45.3%',
    'Morlet波・幅/周期 45.4%',
    'Morlet波・幅/周期 45.5%',
    'Morlet波・幅/周期 45.6%',
    'Morlet波・幅/周期 45.7%',
    'Morlet波・幅/周期 45.8%',
    'Morlet波・幅/周期 45.9%',
    'Morlet波・幅/周期 46.0%',
    'Morlet波・幅/周期 46.1%',
    'Morlet波・幅/周期 46.2%',
    'Morlet波・幅/周期 46.3%',
    'Morlet波・幅/周期 46.4%',
    'Morlet波・幅/周期 46.5%',
    'Morlet波・幅/周期 46.6%',
    'Morlet波・幅/周期 46.7%',
    'Morlet波・幅/周期 46.8%',
    'Morlet波・幅/周期 46.9%',
    'Morlet波・幅/周期 47.0%',
    'Morlet波・幅/周期 47.1%',
    'Morlet波・幅/周期 47.2%',
    'Morlet波・幅/周期 47.3%',
    'Morlet波・幅/周期 47.4%',
    'Morlet波・幅/周期 47.5%',
    'Morlet波・幅/周期 47.6%',
    'Morlet波・幅/周期 47.7%',
    'Morlet波・幅/周期 47.8%',
    'Morlet波・幅/周期 47.9%',
    'Morlet波・幅/周期 48.0%',
    'Morlet波・幅/周期 48.1%',
    'Morlet波・幅/周期 48.2%',
    'Morlet波・幅/周期 48.3%',
    'Morlet波・幅/周期 48.4%',
    'Morlet波・幅/周期 48.5%',
    'Morlet波・幅/周期 48.6%',
    'Morlet波・幅/周期 48.7%',
    'Morlet波・幅/周期 48.8%',
    'Morlet波・幅/周期 48.9%',
    'Morlet波・幅/周期 49.0%',
    'ロジスティック波・傾斜係数 0.1',
    'ロジスティック波・傾斜係数 0.2',
    'ロジスティック波・傾斜係数 0.3',
    'ロジスティック波・傾斜係数 0.4',
    'ロジスティック波・傾斜係数 0.5',
    'ロジスティック波・傾斜係数 0.6',
    'ロジスティック波・傾斜係数 0.7',
    'ロジスティック波・傾斜係数 0.8',
    'ロジスティック波・傾斜係数 0.9',
    'ロジスティック波・傾斜係数 1.0',
    'ロジスティック波・傾斜係数 1.1',
    'ロジスティック波・傾斜係数 1.2',
    'ロジスティック波・傾斜係数 1.3',
    'ロジスティック波・傾斜係数 1.4',
    'ロジスティック波・傾斜係数 1.5',
    'ロジスティック波・傾斜係数 1.6',
    'ロジスティック波・傾斜係数 1.7',
    'ロジスティック波・傾斜係数 1.8',
    'ロジスティック波・傾斜係数 1.9',
    'ロジスティック波・傾斜係数 2.0',
    'ロジスティック波・傾斜係数 2.1',
    'ロジスティック波・傾斜係数 2.2',
    'ロジスティック波・傾斜係数 2.3',
    'ロジスティック波・傾斜係数 2.4',
    'ロジスティック波・傾斜係数 2.5',
    'ロジスティック波・傾斜係数 2.6',
    'ロジスティック波・傾斜係数 2.7',
    'ロジスティック波・傾斜係数 2.8',
    'ロジスティック波・傾斜係数 2.9',
    'ロジスティック波・傾斜係数 3.0',
    'ロジスティック波・傾斜係数 3.1',
    'ロジスティック波・傾斜係数 3.2',
    'ロジスティック波・傾斜係数 3.3',
    'ロジスティック波・傾斜係数 3.4',
    'ロジスティック波・傾斜係数 3.5',
    'ロジスティック波・傾斜係数 3.6',
    'ロジスティック波・傾斜係数 3.7',
    'ロジスティック波・傾斜係数 3.8',
    'ロジスティック波・傾斜係数 3.9',
    'ロジスティック波・傾斜係数 4.0',
    'ロジスティック波・傾斜係数 4.1',
    'ロジスティック波・傾斜係数 4.2',
    'ロジスティック波・傾斜係数 4.3',
    'ロジスティック波・傾斜係数 4.4',
    'ロジスティック波・傾斜係数 4.5',
    'ロジスティック波・傾斜係数 4.6',
    'ロジスティック波・傾斜係数 4.7',
    'ロジスティック波・傾斜係数 4.8',
    'ロジスティック波・傾斜係数 4.9',
    'ロジスティック波・傾斜係数 5.0',
    'ロジスティック波・傾斜係数 5.1',
    'ロジスティック波・傾斜係数 5.2',
    'ロジスティック波・傾斜係数 5.3',
    'ロジスティック波・傾斜係数 5.4',
    'ロジスティック波・傾斜係数 5.5',
    'ロジスティック波・傾斜係数 5.6',
    'ロジスティック波・傾斜係数 5.7',
    'ロジスティック波・傾斜係数 5.8',
    'ロジスティック波・傾斜係数 5.9',
    'ロジスティック波・傾斜係数 6.0',
    'ロジスティック波・傾斜係数 6.1',
    'ロジスティック波・傾斜係数 6.2',
    'ロジスティック波・傾斜係数 6.3',
    'ロジスティック波・傾斜係数 6.4',
    'ロジスティック波・傾斜係数 6.5',
    'ロジスティック波・傾斜係数 6.6',
    'ロジスティック波・傾斜係数 6.7',
    'ロジスティック波・傾斜係数 6.8',
    'ロジスティック波・傾斜係数 6.9',
    'ロジスティック波・傾斜係数 7.0',
    'ロジスティック波・傾斜係数 7.1',
    'ロジスティック波・傾斜係数 7.2',
    'ロジスティック波・傾斜係数 7.3',
    'ロジスティック波・傾斜係数 7.4',
    'ロジスティック波・傾斜係数 7.5',
    'ロジスティック波・傾斜係数 7.6',
    'ロジスティック波・傾斜係数 7.7',
    'ロジスティック波・傾斜係数 7.8',
    'ロジスティック波・傾斜係数 7.9',
    'ロジスティック波・傾斜係数 8.0',
    'ロジスティック波・傾斜係数 8.1',
    'ロジスティック波・傾斜係数 8.2',
    'ロジスティック波・傾斜係数 8.3',
    'ロジスティック波・傾斜係数 8.4',
    'ロジスティック波・傾斜係数 8.5',
    'ロジスティック波・傾斜係数 8.6',
    'ロジスティック波・傾斜係数 8.7',
    'ロジスティック波・傾斜係数 8.8',
    'ロジスティック波・傾斜係数 8.9',
    'ロジスティック波・傾斜係数 9.0',
    'ロジスティック波・傾斜係数 9.1',
    'ロジスティック波・傾斜係数 9.2',
    'ロジスティック波・傾斜係数 9.3',
    'ロジスティック波・傾斜係数 9.4',
    'ロジスティック波・傾斜係数 9.5',
    'ロジスティック波・傾斜係数 9.6',
    'ロジスティック波・傾斜係数 9.7',
    'ロジスティック波・傾斜係数 9.8',
    'ロジスティック波・傾斜係数 9.9',
    'ロジスティック波・傾斜係数 10.0',
    'ロジスティック波・傾斜係数 10.1',
    'ロジスティック波・傾斜係数 10.2',
    'ロジスティック波・傾斜係数 10.3',
    'ロジスティック波・傾斜係数 10.4',
    'ロジスティック波・傾斜係数 10.5',
    'ロジスティック波・傾斜係数 10.6',
    'ロジスティック波・傾斜係数 10.7',
    'ロジスティック波・傾斜係数 10.8',
    'ロジスティック波・傾斜係数 10.9',
    'ロジスティック波・傾斜係数 11.0',
    'ロジスティック波・傾斜係数 11.1',
    'ロジスティック波・傾斜係数 11.2',
    'ロジスティック波・傾斜係数 11.3',
    'ロジスティック波・傾斜係数 11.4',
    'ロジスティック波・傾斜係数 11.5',
    'ロジスティック波・傾斜係数 11.6',
    'ロジスティック波・傾斜係数 11.7',
    'ロジスティック波・傾斜係数 11.8',
    'ロジスティック波・傾斜係数 11.9',
    'ロジスティック波・傾斜係数 12.0',
    'ロジスティック波・傾斜係数 12.1',
    'ロジスティック波・傾斜係数 12.2',
    'ロジスティック波・傾斜係数 12.3',
    'ロジスティック波・傾斜係数 12.4',
    'ロジスティック波・傾斜係数 12.5',
    'ロジスティック波・傾斜係数 12.6',
    'ロジスティック波・傾斜係数 12.7',
    'ロジスティック波・傾斜係数 12.8',
    'ロジスティック波・傾斜係数 12.9',
    'ロジスティック波・傾斜係数 13.0',
    'ロジスティック波・傾斜係数 13.1',
    'ロジスティック波・傾斜係数 13.2',
    'ロジスティック波・傾斜係数 13.3',
    'ロジスティック波・傾斜係数 13.4',
    'ロジスティック波・傾斜係数 13.5',
    'ロジスティック波・傾斜係数 13.6',
    'ロジスティック波・傾斜係数 13.7',
    'ロジスティック波・傾斜係数 13.8',
    'ロジスティック波・傾斜係数 13.9',
    'ロジスティック波・傾斜係数 14.0',
    'ロジスティック波・傾斜係数 14.1',
    'ロジスティック波・傾斜係数 14.2',
    'ロジスティック波・傾斜係数 14.3',
    'ロジスティック波・傾斜係数 14.4',
    'ロジスティック波・傾斜係数 14.5',
    'ロジスティック波・傾斜係数 14.6',
    'ロジスティック波・傾斜係数 14.7',
    'ロジスティック波・傾斜係数 14.8',
    'ロジスティック波・傾斜係数 14.9',
    'ロジスティック波・傾斜係数 15.0',
    'ロジスティック波・傾斜係数 15.1',
    'ロジスティック波・傾斜係数 15.2',
    'ロジスティック波・傾斜係数 15.3',
    'ロジスティック波・傾斜係数 15.4',
    'ロジスティック波・傾斜係数 15.5',
    'ロジスティック波・傾斜係数 15.6',
    'ロジスティック波・傾斜係数 15.7',
    'ロジスティック波・傾斜係数 15.8',
    'ロジスティック波・傾斜係数 15.9',
    'ロジスティック波・傾斜係数 16.0',
    'ロジスティック波・傾斜係数 16.1',
    'ロジスティック波・傾斜係数 16.2',
    'ロジスティック波・傾斜係数 16.3',
    'ロジスティック波・傾斜係数 16.4',
    'ロジスティック波・傾斜係数 16.5',
    'ロジスティック波・傾斜係数 16.6',
    'ロジスティック波・傾斜係数 16.7',
    'ロジスティック波・傾斜係数 16.8',
    'ロジスティック波・傾斜係数 16.9',
    'ロジスティック波・傾斜係数 17.0',
    'ロジスティック波・傾斜係数 17.1',
    'ロジスティック波・傾斜係数 17.2',
    'ロジスティック波・傾斜係数 17.3',
    'ロジスティック波・傾斜係数 17.4',
    'ロジスティック波・傾斜係数 17.5',
    'ロジスティック波・傾斜係数 17.6',
    'ロジスティック波・傾斜係数 17.7',
    'ロジスティック波・傾斜係数 17.8',
    'ロジスティック波・傾斜係数 17.9',
    'ロジスティック波・傾斜係数 18.0',
    'ロジスティック波・傾斜係数 18.1',
    'ロジスティック波・傾斜係数 18.2',
    'ロジスティック波・傾斜係数 18.3',
    'ロジスティック波・傾斜係数 18.4',
    'ロジスティック波・傾斜係数 18.5',
    'ロジスティック波・傾斜係数 18.6',
    'ロジスティック波・傾斜係数 18.7',
    'ロジスティック波・傾斜係数 18.8',
    'ロジスティック波・傾斜係数 18.9',
    'ロジスティック波・傾斜係数 19.0',
    'ロジスティック波・傾斜係数 19.1',
    'ロジスティック波・傾斜係数 19.2',
    'ロジスティック波・傾斜係数 19.3',
    'ロジスティック波・傾斜係数 19.4',
    'ロジスティック波・傾斜係数 19.5',
    'ロジスティック波・傾斜係数 19.6',
    'ロジスティック波・傾斜係数 19.7',
    'ロジスティック波・傾斜係数 19.8',
    'ロジスティック波・傾斜係数 19.9',
    'ロジスティック波・傾斜係数 20.0',
    'ロジスティック波・傾斜係数 20.1',
    'ロジスティック波・傾斜係数 20.2',
    'ロジスティック波・傾斜係数 20.3',
    'ロジスティック波・傾斜係数 20.4',
    'ロジスティック波・傾斜係数 20.5',
    'ロジスティック波・傾斜係数 20.6',
    'ロジスティック波・傾斜係数 20.7',
    'ロジスティック波・傾斜係数 20.8',
    'ロジスティック波・傾斜係数 20.9',
    'ロジスティック波・傾斜係数 21.0',
    'ロジスティック波・傾斜係数 21.1',
    'ロジスティック波・傾斜係数 21.2',
    'ロジスティック波・傾斜係数 21.3',
    'ロジスティック波・傾斜係数 21.4',
    'ロジスティック波・傾斜係数 21.5',
    'ロジスティック波・傾斜係数 21.6',
    'ロジスティック波・傾斜係数 21.7',
    'ロジスティック波・傾斜係数 21.8',
    'ロジスティック波・傾斜係数 21.9',
    'ロジスティック波・傾斜係数 22.0',
    'ロジスティック波・傾斜係数 22.1',
    'ロジスティック波・傾斜係数 22.2',
    'ロジスティック波・傾斜係数 22.3',
    'ロジスティック波・傾斜係数 22.4',
    'ロジスティック波・傾斜係数 22.5',
    'ロジスティック波・傾斜係数 22.6',
    'ロジスティック波・傾斜係数 22.7',
    'ロジスティック波・傾斜係数 22.8',
    'ロジスティック波・傾斜係数 22.9',
    'ロジスティック波・傾斜係数 23.0',
    'ロジスティック波・傾斜係数 23.1',
    'ロジスティック波・傾斜係数 23.2',
    'ロジスティック波・傾斜係数 23.3',
    'ロジスティック波・傾斜係数 23.4',
    'ロジスティック波・傾斜係数 23.5',
    'ロジスティック波・傾斜係数 23.6',
    'ロジスティック波・傾斜係数 23.7',
    'ロジスティック波・傾斜係数 23.8',
    'ロジスティック波・傾斜係数 23.9',
    'ロジスティック波・傾斜係数 24.0',
    'ロジスティック波・傾斜係数 24.1',
    'ロジスティック波・傾斜係数 24.2',
    'ロジスティック波・傾斜係数 24.3',
    'ロジスティック波・傾斜係数 24.4',
    'ロジスティック波・傾斜係数 24.5',
    'ロジスティック波・傾斜係数 24.6',
    'ロジスティック波・傾斜係数 24.7',
    'ロジスティック波・傾斜係数 24.8',
    'ロジスティック波・傾斜係数 24.9',
    'ロジスティック波・傾斜係数 25.0',
    'ロジスティック波・傾斜係数 25.1',
    'ロジスティック波・傾斜係数 25.2',
    'ロジスティック波・傾斜係数 25.3',
    'ロジスティック波・傾斜係数 25.4',
    'ロジスティック波・傾斜係数 25.5',
    'ロジスティック波・傾斜係数 25.6',
    'ロジスティック波・傾斜係数 25.7',
    'ロジスティック波・傾斜係数 25.8',
    'ロジスティック波・傾斜係数 25.9',
    'ロジスティック波・傾斜係数 26.0',
    'ロジスティック波・傾斜係数 26.1',
    'ロジスティック波・傾斜係数 26.2',
    'ロジスティック波・傾斜係数 26.3',
    'ロジスティック波・傾斜係数 26.4',
    'ロジスティック波・傾斜係数 26.5',
    'ロジスティック波・傾斜係数 26.6',
    'ロジスティック波・傾斜係数 26.7',
    'ロジスティック波・傾斜係数 26.8',
    'ロジスティック波・傾斜係数 26.9',
    'ロジスティック波・傾斜係数 27.0',
    'ロジスティック波・傾斜係数 27.1',
    'ロジスティック波・傾斜係数 27.2',
    'ロジスティック波・傾斜係数 27.3',
    'ロジスティック波・傾斜係数 27.4',
    'ロジスティック波・傾斜係数 27.5',
    'ロジスティック波・傾斜係数 27.6',
    'ロジスティック波・傾斜係数 27.7',
    'ロジスティック波・傾斜係数 27.8',
    'ロジスティック波・傾斜係数 27.9',
    'ロジスティック波・傾斜係数 28.0',
    'ロジスティック波・傾斜係数 28.1',
    'ロジスティック波・傾斜係数 28.2',
    'ロジスティック波・傾斜係数 28.3',
    'ロジスティック波・傾斜係数 28.4',
    'ロジスティック波・傾斜係数 28.5',
    'ロジスティック波・傾斜係数 28.6',
    'ロジスティック波・傾斜係数 28.7',
    'ロジスティック波・傾斜係数 28.8',
    'ロジスティック波・傾斜係数 28.9',
    'ロジスティック波・傾斜係数 29.0',
    'ロジスティック波・傾斜係数 29.1',
    'ロジスティック波・傾斜係数 29.2',
    'ロジスティック波・傾斜係数 29.3',
    'ロジスティック波・傾斜係数 29.4',
    'ロジスティック波・傾斜係数 29.5',
    'ロジスティック波・傾斜係数 29.6',
    'ロジスティック波・傾斜係数 29.7',
    'ロジスティック波・傾斜係数 29.8',
    'ロジスティック波・傾斜係数 29.9',
    'ロジスティック波・傾斜係数 30.0',
    'ロジスティック波・傾斜係数 30.1',
    'ロジスティック波・傾斜係数 30.2',
    'ロジスティック波・傾斜係数 30.3',
    'ロジスティック波・傾斜係数 30.4',
    'ロジスティック波・傾斜係数 30.5',
    'ロジスティック波・傾斜係数 30.6',
    'ロジスティック波・傾斜係数 30.7',
    'ロジスティック波・傾斜係数 30.8',
    'ロジスティック波・傾斜係数 30.9',
    'ロジスティック波・傾斜係数 31.0',
    'ロジスティック波・傾斜係数 31.1',
    'ロジスティック波・傾斜係数 31.2',
    'ロジスティック波・傾斜係数 31.3',
    'ロジスティック波・傾斜係数 31.4',
    'ロジスティック波・傾斜係数 31.5',
    'ロジスティック波・傾斜係数 31.6',
    'ロジスティック波・傾斜係数 31.7',
    'ロジスティック波・傾斜係数 31.8',
    'ロジスティック波・傾斜係数 31.9',
    'ロジスティック波・傾斜係数 32.0',
    'ロジスティック波・傾斜係数 32.1',
    'ロジスティック波・傾斜係数 32.2',
    'ロジスティック波・傾斜係数 32.3',
    'ロジスティック波・傾斜係数 32.4',
    'ロジスティック波・傾斜係数 32.5',
    'ロジスティック波・傾斜係数 32.6',
    'ロジスティック波・傾斜係数 32.7',
    'ロジスティック波・傾斜係数 32.8',
    'ロジスティック波・傾斜係数 32.9',
    'ロジスティック波・傾斜係数 33.0',
    'ロジスティック波・傾斜係数 33.1',
    'ロジスティック波・傾斜係数 33.2',
    'ロジスティック波・傾斜係数 33.3',
    'ロジスティック波・傾斜係数 33.4',
    'ロジスティック波・傾斜係数 33.5',
    'ロジスティック波・傾斜係数 33.6',
    'ロジスティック波・傾斜係数 33.7',
    'ロジスティック波・傾斜係数 33.8',
    'ロジスティック波・傾斜係数 33.9',
    'ロジスティック波・傾斜係数 34.0',
    'ロジスティック波・傾斜係数 34.1',
    'ロジスティック波・傾斜係数 34.2',
    'ロジスティック波・傾斜係数 34.3',
    'ロジスティック波・傾斜係数 34.4',
    'ロジスティック波・傾斜係数 34.5',
    'ロジスティック波・傾斜係数 34.6',
    'ロジスティック波・傾斜係数 34.7',
    'ロジスティック波・傾斜係数 34.8',
    'ロジスティック波・傾斜係数 34.9',
    'ロジスティック波・傾斜係数 35.0',
    'ロジスティック波・傾斜係数 35.1',
    'ロジスティック波・傾斜係数 35.2',
    'ロジスティック波・傾斜係数 35.3',
    'ロジスティック波・傾斜係数 35.4',
    'ロジスティック波・傾斜係数 35.5',
    'ロジスティック波・傾斜係数 35.6',
    'ロジスティック波・傾斜係数 35.7',
    'ロジスティック波・傾斜係数 35.8',
    'ロジスティック波・傾斜係数 35.9',
    'ロジスティック波・傾斜係数 36.0',
    'ロジスティック波・傾斜係数 36.1',
    'ロジスティック波・傾斜係数 36.2',
    'ロジスティック波・傾斜係数 36.3',
    'ロジスティック波・傾斜係数 36.4',
    'ロジスティック波・傾斜係数 36.5',
    'ロジスティック波・傾斜係数 36.6',
    'ロジスティック波・傾斜係数 36.7',
    'ロジスティック波・傾斜係数 36.8',
    'ロジスティック波・傾斜係数 36.9',
    'ロジスティック波・傾斜係数 37.0',
    'ロジスティック波・傾斜係数 37.1',
    'ロジスティック波・傾斜係数 37.2',
    'ロジスティック波・傾斜係数 37.3',
    'ロジスティック波・傾斜係数 37.4',
    'ロジスティック波・傾斜係数 37.5',
    'ロジスティック波・傾斜係数 37.6',
    'ロジスティック波・傾斜係数 37.7',
    'ロジスティック波・傾斜係数 37.8',
    'ロジスティック波・傾斜係数 37.9',
    'ロジスティック波・傾斜係数 38.0',
    'ロジスティック波・傾斜係数 38.1',
    'ロジスティック波・傾斜係数 38.2',
    'ロジスティック波・傾斜係数 38.3',
    'ロジスティック波・傾斜係数 38.4',
    'ロジスティック波・傾斜係数 38.5',
    'ロジスティック波・傾斜係数 38.6',
    'ロジスティック波・傾斜係数 38.7',
    'ロジスティック波・傾斜係数 38.8',
    'ロジスティック波・傾斜係数 38.9',
    'ロジスティック波・傾斜係数 39.0',
    'ロジスティック波・傾斜係数 39.1',
    'ロジスティック波・傾斜係数 39.2',
    'ロジスティック波・傾斜係数 39.3',
    'ロジスティック波・傾斜係数 39.4',
    'ロジスティック波・傾斜係数 39.5',
    'ロジスティック波・傾斜係数 39.6',
    'ロジスティック波・傾斜係数 39.7',
    'ロジスティック波・傾斜係数 39.8',
    'ロジスティック波・傾斜係数 39.9',
    'ロジスティック波・傾斜係数 40.0',
    'ロジスティック波・傾斜係数 40.1',
    'ロジスティック波・傾斜係数 40.2',
    'ロジスティック波・傾斜係数 40.3',
    'ロジスティック波・傾斜係数 40.4',
    'ロジスティック波・傾斜係数 40.5',
    'ロジスティック波・傾斜係数 40.6',
    'ロジスティック波・傾斜係数 40.7',
    'ロジスティック波・傾斜係数 40.8',
    'ロジスティック波・傾斜係数 40.9',
    'ロジスティック波・傾斜係数 41.0',
    'ロジスティック波・傾斜係数 41.1',
    'ロジスティック波・傾斜係数 41.2',
    'ロジスティック波・傾斜係数 41.3',
    'ロジスティック波・傾斜係数 41.4',
    'ロジスティック波・傾斜係数 41.5',
    'ロジスティック波・傾斜係数 41.6',
    'ロジスティック波・傾斜係数 41.7',
    'ロジスティック波・傾斜係数 41.8',
    'ロジスティック波・傾斜係数 41.9',
    'ロジスティック波・傾斜係数 42.0',
    'ロジスティック波・傾斜係数 42.1',
    'ロジスティック波・傾斜係数 42.2',
    'ロジスティック波・傾斜係数 42.3',
    'ロジスティック波・傾斜係数 42.4',
    'ロジスティック波・傾斜係数 42.5',
    'ロジスティック波・傾斜係数 42.6',
    'ロジスティック波・傾斜係数 42.7',
    'ロジスティック波・傾斜係数 42.8',
    'ロジスティック波・傾斜係数 42.9',
    'ロジスティック波・傾斜係数 43.0',
    'ロジスティック波・傾斜係数 43.1',
    'ロジスティック波・傾斜係数 43.2',
    'ロジスティック波・傾斜係数 43.3',
    'ロジスティック波・傾斜係数 43.4',
    'ロジスティック波・傾斜係数 43.5',
    'ロジスティック波・傾斜係数 43.6',
    'ロジスティック波・傾斜係数 43.7',
    'ロジスティック波・傾斜係数 43.8',
    'ロジスティック波・傾斜係数 43.9',
    'ロジスティック波・傾斜係数 44.0',
    'ロジスティック波・傾斜係数 44.1',
    'ロジスティック波・傾斜係数 44.2',
    'ロジスティック波・傾斜係数 44.3',
    'ロジスティック波・傾斜係数 44.4',
    'ロジスティック波・傾斜係数 44.5',
    'ロジスティック波・傾斜係数 44.6',
    'ロジスティック波・傾斜係数 44.7',
    'ロジスティック波・傾斜係数 44.8',
    'ロジスティック波・傾斜係数 44.9',
    'ロジスティック波・傾斜係数 45.0',
    'ロジスティック波・傾斜係数 45.1',
    'ロジスティック波・傾斜係数 45.2',
    'ロジスティック波・傾斜係数 45.3',
    'ロジスティック波・傾斜係数 45.4',
    'ロジスティック波・傾斜係数 45.5',
    'ロジスティック波・傾斜係数 45.6',
    'ロジスティック波・傾斜係数 45.7',
    'ロジスティック波・傾斜係数 45.8',
    'ロジスティック波・傾斜係数 45.9',
    'ロジスティック波・傾斜係数 46.0',
    'ロジスティック波・傾斜係数 46.1',
    'ロジスティック波・傾斜係数 46.2',
    'ロジスティック波・傾斜係数 46.3',
    'ロジスティック波・傾斜係数 46.4',
    'ロジスティック波・傾斜係数 46.5',
    'ロジスティック波・傾斜係数 46.6',
    'ロジスティック波・傾斜係数 46.7',
    'ロジスティック波・傾斜係数 46.8',
    'ロジスティック波・傾斜係数 46.9',
    'ロジスティック波・傾斜係数 47.0',
    'ロジスティック波・傾斜係数 47.1',
    'ロジスティック波・傾斜係数 47.2',
    'ロジスティック波・傾斜係数 47.3',
    'ロジスティック波・傾斜係数 47.4',
    'ロジスティック波・傾斜係数 47.5',
    'ロジスティック波・傾斜係数 47.6',
    'ロジスティック波・傾斜係数 47.7',
    'ロジスティック波・傾斜係数 47.8',
    'ロジスティック波・傾斜係数 47.9',
    'ロジスティック波・傾斜係数 48.0',
    'ロジスティック波・傾斜係数 48.1',
    'ロジスティック波・傾斜係数 48.2',
    'ロジスティック波・傾斜係数 48.3',
    'ロジスティック波・傾斜係数 48.4',
    'ロジスティック波・傾斜係数 48.5',
    'ロジスティック波・傾斜係数 48.6',
    'ロジスティック波・傾斜係数 48.7',
    'ロジスティック波・傾斜係数 48.8',
    'ロジスティック波・傾斜係数 48.9',
    'ロジスティック波・傾斜係数 49.0',
    '双曲線正接波・傾斜係数 0.1',
    '双曲線正接波・傾斜係数 0.2',
    '双曲線正接波・傾斜係数 0.3',
    '双曲線正接波・傾斜係数 0.4',
    '双曲線正接波・傾斜係数 0.5',
    '双曲線正接波・傾斜係数 0.6',
    '双曲線正接波・傾斜係数 0.7',
    '双曲線正接波・傾斜係数 0.8',
    '双曲線正接波・傾斜係数 0.9',
    '双曲線正接波・傾斜係数 1.0',
    '双曲線正接波・傾斜係数 1.1',
    '双曲線正接波・傾斜係数 1.2',
    '双曲線正接波・傾斜係数 1.3',
    '双曲線正接波・傾斜係数 1.4',
    '双曲線正接波・傾斜係数 1.5',
    '双曲線正接波・傾斜係数 1.6',
    '双曲線正接波・傾斜係数 1.7',
    '双曲線正接波・傾斜係数 1.8',
    '双曲線正接波・傾斜係数 1.9',
    '双曲線正接波・傾斜係数 2.0',
    '双曲線正接波・傾斜係数 2.1',
    '双曲線正接波・傾斜係数 2.2',
    '双曲線正接波・傾斜係数 2.3',
    '双曲線正接波・傾斜係数 2.4',
    '双曲線正接波・傾斜係数 2.5',
    '双曲線正接波・傾斜係数 2.6',
    '双曲線正接波・傾斜係数 2.7',
    '双曲線正接波・傾斜係数 2.8',
    '双曲線正接波・傾斜係数 2.9',
    '双曲線正接波・傾斜係数 3.0',
    '双曲線正接波・傾斜係数 3.1',
    '双曲線正接波・傾斜係数 3.2',
    '双曲線正接波・傾斜係数 3.3',
    '双曲線正接波・傾斜係数 3.4',
    '双曲線正接波・傾斜係数 3.5',
    '双曲線正接波・傾斜係数 3.6',
    '双曲線正接波・傾斜係数 3.7',
    '双曲線正接波・傾斜係数 3.8',
    '双曲線正接波・傾斜係数 3.9',
    '双曲線正接波・傾斜係数 4.0',
    '双曲線正接波・傾斜係数 4.1',
    '双曲線正接波・傾斜係数 4.2',
    '双曲線正接波・傾斜係数 4.3',
    '双曲線正接波・傾斜係数 4.4',
    '双曲線正接波・傾斜係数 4.5',
    '双曲線正接波・傾斜係数 4.6',
    '双曲線正接波・傾斜係数 4.7',
    '双曲線正接波・傾斜係数 4.8',
    '双曲線正接波・傾斜係数 4.9',
    '双曲線正接波・傾斜係数 5.0',
    '双曲線正接波・傾斜係数 5.1',
    '双曲線正接波・傾斜係数 5.2',
    '双曲線正接波・傾斜係数 5.3',
    '双曲線正接波・傾斜係数 5.4',
    '双曲線正接波・傾斜係数 5.5',
    '双曲線正接波・傾斜係数 5.6',
    '双曲線正接波・傾斜係数 5.7',
    '双曲線正接波・傾斜係数 5.8',
    '双曲線正接波・傾斜係数 5.9',
    '双曲線正接波・傾斜係数 6.0',
    '双曲線正接波・傾斜係数 6.1',
    '双曲線正接波・傾斜係数 6.2',
    '双曲線正接波・傾斜係数 6.3',
    '双曲線正接波・傾斜係数 6.4',
    '双曲線正接波・傾斜係数 6.5',
    '双曲線正接波・傾斜係数 6.6',
    '双曲線正接波・傾斜係数 6.7',
    '双曲線正接波・傾斜係数 6.8',
    '双曲線正接波・傾斜係数 6.9',
    '双曲線正接波・傾斜係数 7.0',
    '双曲線正接波・傾斜係数 7.1',
    '双曲線正接波・傾斜係数 7.2',
    '双曲線正接波・傾斜係数 7.3',
    '双曲線正接波・傾斜係数 7.4',
    '双曲線正接波・傾斜係数 7.5',
    '双曲線正接波・傾斜係数 7.6',
    '双曲線正接波・傾斜係数 7.7',
    '双曲線正接波・傾斜係数 7.8',
    '双曲線正接波・傾斜係数 7.9',
    '双曲線正接波・傾斜係数 8.0',
    '双曲線正接波・傾斜係数 8.1',
    '双曲線正接波・傾斜係数 8.2',
    '双曲線正接波・傾斜係数 8.3',
    '双曲線正接波・傾斜係数 8.4',
    '双曲線正接波・傾斜係数 8.5',
    '双曲線正接波・傾斜係数 8.6',
    '双曲線正接波・傾斜係数 8.7',
    '双曲線正接波・傾斜係数 8.8',
    '双曲線正接波・傾斜係数 8.9',
    '双曲線正接波・傾斜係数 9.0',
    '双曲線正接波・傾斜係数 9.1',
    '双曲線正接波・傾斜係数 9.2',
    '双曲線正接波・傾斜係数 9.3',
    '双曲線正接波・傾斜係数 9.4',
    '双曲線正接波・傾斜係数 9.5',
    '双曲線正接波・傾斜係数 9.6',
    '双曲線正接波・傾斜係数 9.7',
    '双曲線正接波・傾斜係数 9.8',
    '双曲線正接波・傾斜係数 9.9',
    '双曲線正接波・傾斜係数 10.0',
    '双曲線正接波・傾斜係数 10.1',
    '双曲線正接波・傾斜係数 10.2',
    '双曲線正接波・傾斜係数 10.3',
    '双曲線正接波・傾斜係数 10.4',
    '双曲線正接波・傾斜係数 10.5',
    '双曲線正接波・傾斜係数 10.6',
    '双曲線正接波・傾斜係数 10.7',
    '双曲線正接波・傾斜係数 10.8',
    '双曲線正接波・傾斜係数 10.9',
    '双曲線正接波・傾斜係数 11.0',
    '双曲線正接波・傾斜係数 11.1',
    '双曲線正接波・傾斜係数 11.2',
    '双曲線正接波・傾斜係数 11.3',
    '双曲線正接波・傾斜係数 11.4',
    '双曲線正接波・傾斜係数 11.5',
    '双曲線正接波・傾斜係数 11.6',
    '双曲線正接波・傾斜係数 11.7',
    '双曲線正接波・傾斜係数 11.8',
    '双曲線正接波・傾斜係数 11.9',
    '双曲線正接波・傾斜係数 12.0',
    '双曲線正接波・傾斜係数 12.1',
    '双曲線正接波・傾斜係数 12.2',
    '双曲線正接波・傾斜係数 12.3',
    '双曲線正接波・傾斜係数 12.4',
    '双曲線正接波・傾斜係数 12.5',
    '双曲線正接波・傾斜係数 12.6',
    '双曲線正接波・傾斜係数 12.7',
    '双曲線正接波・傾斜係数 12.8',
    '双曲線正接波・傾斜係数 12.9',
    '双曲線正接波・傾斜係数 13.0',
    '双曲線正接波・傾斜係数 13.1',
    '双曲線正接波・傾斜係数 13.2',
    '双曲線正接波・傾斜係数 13.3',
    '双曲線正接波・傾斜係数 13.4',
    '双曲線正接波・傾斜係数 13.5',
    '双曲線正接波・傾斜係数 13.6',
    '双曲線正接波・傾斜係数 13.7',
    '双曲線正接波・傾斜係数 13.8',
    '双曲線正接波・傾斜係数 13.9',
    '双曲線正接波・傾斜係数 14.0',
    '双曲線正接波・傾斜係数 14.1',
    '双曲線正接波・傾斜係数 14.2',
    '双曲線正接波・傾斜係数 14.3',
    '双曲線正接波・傾斜係数 14.4',
    '双曲線正接波・傾斜係数 14.5',
    '双曲線正接波・傾斜係数 14.6',
    '双曲線正接波・傾斜係数 14.7',
    '双曲線正接波・傾斜係数 14.8',
    '双曲線正接波・傾斜係数 14.9',
    '双曲線正接波・傾斜係数 15.0',
    '双曲線正接波・傾斜係数 15.1',
    '双曲線正接波・傾斜係数 15.2',
    '双曲線正接波・傾斜係数 15.3',
    '双曲線正接波・傾斜係数 15.4',
    '双曲線正接波・傾斜係数 15.5',
    '双曲線正接波・傾斜係数 15.6',
    '双曲線正接波・傾斜係数 15.7',
    '双曲線正接波・傾斜係数 15.8',
    '双曲線正接波・傾斜係数 15.9',
    '双曲線正接波・傾斜係数 16.0',
    '双曲線正接波・傾斜係数 16.1',
    '双曲線正接波・傾斜係数 16.2',
    '双曲線正接波・傾斜係数 16.3',
    '双曲線正接波・傾斜係数 16.4',
    '双曲線正接波・傾斜係数 16.5',
    '双曲線正接波・傾斜係数 16.6',
    '双曲線正接波・傾斜係数 16.7',
    '双曲線正接波・傾斜係数 16.8',
    '双曲線正接波・傾斜係数 16.9',
    '双曲線正接波・傾斜係数 17.0',
    '双曲線正接波・傾斜係数 17.1',
    '双曲線正接波・傾斜係数 17.2',
    '双曲線正接波・傾斜係数 17.3',
    '双曲線正接波・傾斜係数 17.4',
    '双曲線正接波・傾斜係数 17.5',
    '双曲線正接波・傾斜係数 17.6',
    '双曲線正接波・傾斜係数 17.7',
    '双曲線正接波・傾斜係数 17.8',
    '双曲線正接波・傾斜係数 17.9',
    '双曲線正接波・傾斜係数 18.0',
    '双曲線正接波・傾斜係数 18.1',
    '双曲線正接波・傾斜係数 18.2',
    '双曲線正接波・傾斜係数 18.3',
    '双曲線正接波・傾斜係数 18.4',
    '双曲線正接波・傾斜係数 18.5',
    '双曲線正接波・傾斜係数 18.6',
    '双曲線正接波・傾斜係数 18.7',
    '双曲線正接波・傾斜係数 18.8',
    '双曲線正接波・傾斜係数 18.9',
    '双曲線正接波・傾斜係数 19.0',
    '双曲線正接波・傾斜係数 19.1',
    '双曲線正接波・傾斜係数 19.2',
    '双曲線正接波・傾斜係数 19.3',
    '双曲線正接波・傾斜係数 19.4',
    '双曲線正接波・傾斜係数 19.5',
    '双曲線正接波・傾斜係数 19.6',
    '双曲線正接波・傾斜係数 19.7',
    '双曲線正接波・傾斜係数 19.8',
    '双曲線正接波・傾斜係数 19.9',
    '双曲線正接波・傾斜係数 20.0',
    '双曲線正接波・傾斜係数 20.1',
    '双曲線正接波・傾斜係数 20.2',
    '双曲線正接波・傾斜係数 20.3',
    '双曲線正接波・傾斜係数 20.4',
    '双曲線正接波・傾斜係数 20.5',
    '双曲線正接波・傾斜係数 20.6',
    '双曲線正接波・傾斜係数 20.7',
    '双曲線正接波・傾斜係数 20.8',
    '双曲線正接波・傾斜係数 20.9',
    '双曲線正接波・傾斜係数 21.0',
    '双曲線正接波・傾斜係数 21.1',
    '双曲線正接波・傾斜係数 21.2',
    '双曲線正接波・傾斜係数 21.3',
    '双曲線正接波・傾斜係数 21.4',
    '双曲線正接波・傾斜係数 21.5',
    '双曲線正接波・傾斜係数 21.6',
    '双曲線正接波・傾斜係数 21.7',
    '双曲線正接波・傾斜係数 21.8',
    '双曲線正接波・傾斜係数 21.9',
    '双曲線正接波・傾斜係数 22.0',
    '双曲線正接波・傾斜係数 22.1',
    '双曲線正接波・傾斜係数 22.2',
    '双曲線正接波・傾斜係数 22.3',
    '双曲線正接波・傾斜係数 22.4',
    '双曲線正接波・傾斜係数 22.5',
    '双曲線正接波・傾斜係数 22.6',
    '双曲線正接波・傾斜係数 22.7',
    '双曲線正接波・傾斜係数 22.8',
    '双曲線正接波・傾斜係数 22.9',
    '双曲線正接波・傾斜係数 23.0',
    '双曲線正接波・傾斜係数 23.1',
    '双曲線正接波・傾斜係数 23.2',
    '双曲線正接波・傾斜係数 23.3',
    '双曲線正接波・傾斜係数 23.4',
    '双曲線正接波・傾斜係数 23.5',
    '双曲線正接波・傾斜係数 23.6',
    '双曲線正接波・傾斜係数 23.7',
    '双曲線正接波・傾斜係数 23.8',
    '双曲線正接波・傾斜係数 23.9',
    '双曲線正接波・傾斜係数 24.0',
    '双曲線正接波・傾斜係数 24.1',
    '双曲線正接波・傾斜係数 24.2',
    '双曲線正接波・傾斜係数 24.3',
    '双曲線正接波・傾斜係数 24.4',
    '双曲線正接波・傾斜係数 24.5',
    '双曲線正接波・傾斜係数 24.6',
    '双曲線正接波・傾斜係数 24.7',
    '双曲線正接波・傾斜係数 24.8',
    '双曲線正接波・傾斜係数 24.9',
    '双曲線正接波・傾斜係数 25.0',
    '双曲線正接波・傾斜係数 25.1',
    '双曲線正接波・傾斜係数 25.2',
    '双曲線正接波・傾斜係数 25.3',
    '双曲線正接波・傾斜係数 25.4',
    '双曲線正接波・傾斜係数 25.5',
    '双曲線正接波・傾斜係数 25.6',
    '双曲線正接波・傾斜係数 25.7',
    '双曲線正接波・傾斜係数 25.8',
    '双曲線正接波・傾斜係数 25.9',
    '双曲線正接波・傾斜係数 26.0',
    '双曲線正接波・傾斜係数 26.1',
    '双曲線正接波・傾斜係数 26.2',
    '双曲線正接波・傾斜係数 26.3',
    '双曲線正接波・傾斜係数 26.4',
    '双曲線正接波・傾斜係数 26.5',
    '双曲線正接波・傾斜係数 26.6',
    '双曲線正接波・傾斜係数 26.7',
    '双曲線正接波・傾斜係数 26.8',
    '双曲線正接波・傾斜係数 26.9',
    '双曲線正接波・傾斜係数 27.0',
    '双曲線正接波・傾斜係数 27.1',
    '双曲線正接波・傾斜係数 27.2',
    '双曲線正接波・傾斜係数 27.3',
    '双曲線正接波・傾斜係数 27.4',
    '双曲線正接波・傾斜係数 27.5',
    '双曲線正接波・傾斜係数 27.6',
    '双曲線正接波・傾斜係数 27.7',
    '双曲線正接波・傾斜係数 27.8',
    '双曲線正接波・傾斜係数 27.9',
    '双曲線正接波・傾斜係数 28.0',
    '双曲線正接波・傾斜係数 28.1',
    '双曲線正接波・傾斜係数 28.2',
    '双曲線正接波・傾斜係数 28.3',
    '双曲線正接波・傾斜係数 28.4',
    '双曲線正接波・傾斜係数 28.5',
    '双曲線正接波・傾斜係数 28.6',
    '双曲線正接波・傾斜係数 28.7',
    '双曲線正接波・傾斜係数 28.8',
    '双曲線正接波・傾斜係数 28.9',
    '双曲線正接波・傾斜係数 29.0',
    '双曲線正接波・傾斜係数 29.1',
    '双曲線正接波・傾斜係数 29.2',
    '双曲線正接波・傾斜係数 29.3',
    '双曲線正接波・傾斜係数 29.4',
    '双曲線正接波・傾斜係数 29.5',
    '双曲線正接波・傾斜係数 29.6',
    '双曲線正接波・傾斜係数 29.7',
    '双曲線正接波・傾斜係数 29.8',
    '双曲線正接波・傾斜係数 29.9',
    '双曲線正接波・傾斜係数 30.0',
    '双曲線正接波・傾斜係数 30.1',
    '双曲線正接波・傾斜係数 30.2',
    '双曲線正接波・傾斜係数 30.3',
    '双曲線正接波・傾斜係数 30.4',
    '双曲線正接波・傾斜係数 30.5',
    '双曲線正接波・傾斜係数 30.6',
    '双曲線正接波・傾斜係数 30.7',
    '双曲線正接波・傾斜係数 30.8',
    '双曲線正接波・傾斜係数 30.9',
    '双曲線正接波・傾斜係数 31.0',
    '双曲線正接波・傾斜係数 31.1',
    '双曲線正接波・傾斜係数 31.2',
    '双曲線正接波・傾斜係数 31.3',
    '双曲線正接波・傾斜係数 31.4',
    '双曲線正接波・傾斜係数 31.5',
    '双曲線正接波・傾斜係数 31.6',
    '双曲線正接波・傾斜係数 31.7',
    '双曲線正接波・傾斜係数 31.8',
    '双曲線正接波・傾斜係数 31.9',
    '双曲線正接波・傾斜係数 32.0',
    '双曲線正接波・傾斜係数 32.1',
    '双曲線正接波・傾斜係数 32.2',
    '双曲線正接波・傾斜係数 32.3',
    '双曲線正接波・傾斜係数 32.4',
    '双曲線正接波・傾斜係数 32.5',
    '双曲線正接波・傾斜係数 32.6',
    '双曲線正接波・傾斜係数 32.7',
    '双曲線正接波・傾斜係数 32.8',
    '双曲線正接波・傾斜係数 32.9',
    '双曲線正接波・傾斜係数 33.0',
    '双曲線正接波・傾斜係数 33.1',
    '双曲線正接波・傾斜係数 33.2',
    '双曲線正接波・傾斜係数 33.3',
    '双曲線正接波・傾斜係数 33.4',
    '双曲線正接波・傾斜係数 33.5',
    '双曲線正接波・傾斜係数 33.6',
    '双曲線正接波・傾斜係数 33.7',
    '双曲線正接波・傾斜係数 33.8',
    '双曲線正接波・傾斜係数 33.9',
    '双曲線正接波・傾斜係数 34.0',
    '双曲線正接波・傾斜係数 34.1',
    '双曲線正接波・傾斜係数 34.2',
    '双曲線正接波・傾斜係数 34.3',
    '双曲線正接波・傾斜係数 34.4',
    '双曲線正接波・傾斜係数 34.5',
    '双曲線正接波・傾斜係数 34.6',
    '双曲線正接波・傾斜係数 34.7',
    '双曲線正接波・傾斜係数 34.8',
    '双曲線正接波・傾斜係数 34.9',
    '双曲線正接波・傾斜係数 35.0',
    '双曲線正接波・傾斜係数 35.1',
    '双曲線正接波・傾斜係数 35.2',
    '双曲線正接波・傾斜係数 35.3',
    '双曲線正接波・傾斜係数 35.4',
    '双曲線正接波・傾斜係数 35.5',
    '双曲線正接波・傾斜係数 35.6',
    '双曲線正接波・傾斜係数 35.7',
    '双曲線正接波・傾斜係数 35.8',
    '双曲線正接波・傾斜係数 35.9',
    '双曲線正接波・傾斜係数 36.0',
    '双曲線正接波・傾斜係数 36.1',
    '双曲線正接波・傾斜係数 36.2',
    '双曲線正接波・傾斜係数 36.3',
    '双曲線正接波・傾斜係数 36.4',
    '双曲線正接波・傾斜係数 36.5',
    '双曲線正接波・傾斜係数 36.6',
    '双曲線正接波・傾斜係数 36.7',
    '双曲線正接波・傾斜係数 36.8',
    '双曲線正接波・傾斜係数 36.9',
    '双曲線正接波・傾斜係数 37.0',
    '双曲線正接波・傾斜係数 37.1',
    '双曲線正接波・傾斜係数 37.2',
    '双曲線正接波・傾斜係数 37.3',
    '双曲線正接波・傾斜係数 37.4',
    '双曲線正接波・傾斜係数 37.5',
    '双曲線正接波・傾斜係数 37.6',
    '双曲線正接波・傾斜係数 37.7',
    '双曲線正接波・傾斜係数 37.8',
    '双曲線正接波・傾斜係数 37.9',
    '双曲線正接波・傾斜係数 38.0',
    '双曲線正接波・傾斜係数 38.1',
    '双曲線正接波・傾斜係数 38.2',
    '双曲線正接波・傾斜係数 38.3',
    '双曲線正接波・傾斜係数 38.4',
    '双曲線正接波・傾斜係数 38.5',
    '双曲線正接波・傾斜係数 38.6',
    '双曲線正接波・傾斜係数 38.7',
    '双曲線正接波・傾斜係数 38.8',
    '双曲線正接波・傾斜係数 38.9',
    '双曲線正接波・傾斜係数 39.0',
    '双曲線正接波・傾斜係数 39.1',
    '双曲線正接波・傾斜係数 39.2',
    '双曲線正接波・傾斜係数 39.3',
    '双曲線正接波・傾斜係数 39.4',
    '双曲線正接波・傾斜係数 39.5',
    '双曲線正接波・傾斜係数 39.6',
    '双曲線正接波・傾斜係数 39.7',
    '双曲線正接波・傾斜係数 39.8',
    '双曲線正接波・傾斜係数 39.9',
    '双曲線正接波・傾斜係数 40.0',
    '双曲線正接波・傾斜係数 40.1',
    '双曲線正接波・傾斜係数 40.2',
    '双曲線正接波・傾斜係数 40.3',
    '双曲線正接波・傾斜係数 40.4',
    '双曲線正接波・傾斜係数 40.5',
    '双曲線正接波・傾斜係数 40.6',
    '双曲線正接波・傾斜係数 40.7',
    '双曲線正接波・傾斜係数 40.8',
    '双曲線正接波・傾斜係数 40.9',
    '双曲線正接波・傾斜係数 41.0',
    '双曲線正接波・傾斜係数 41.1',
    '双曲線正接波・傾斜係数 41.2',
    '双曲線正接波・傾斜係数 41.3',
    '双曲線正接波・傾斜係数 41.4',
    '双曲線正接波・傾斜係数 41.5',
    '双曲線正接波・傾斜係数 41.6',
    '双曲線正接波・傾斜係数 41.7',
    '双曲線正接波・傾斜係数 41.8',
    '双曲線正接波・傾斜係数 41.9',
    '双曲線正接波・傾斜係数 42.0',
    '双曲線正接波・傾斜係数 42.1',
    '双曲線正接波・傾斜係数 42.2',
    '双曲線正接波・傾斜係数 42.3',
    '双曲線正接波・傾斜係数 42.4',
    '双曲線正接波・傾斜係数 42.5',
    '双曲線正接波・傾斜係数 42.6',
    '双曲線正接波・傾斜係数 42.7',
    '双曲線正接波・傾斜係数 42.8',
    '双曲線正接波・傾斜係数 42.9',
    '双曲線正接波・傾斜係数 43.0',
    '双曲線正接波・傾斜係数 43.1',
    '双曲線正接波・傾斜係数 43.2',
    '双曲線正接波・傾斜係数 43.3',
    '双曲線正接波・傾斜係数 43.4',
    '双曲線正接波・傾斜係数 43.5',
    '双曲線正接波・傾斜係数 43.6',
    '双曲線正接波・傾斜係数 43.7',
    '双曲線正接波・傾斜係数 43.8',
    '双曲線正接波・傾斜係数 43.9',
    '双曲線正接波・傾斜係数 44.0',
    '双曲線正接波・傾斜係数 44.1',
    '双曲線正接波・傾斜係数 44.2',
    '双曲線正接波・傾斜係数 44.3',
    '双曲線正接波・傾斜係数 44.4',
    '双曲線正接波・傾斜係数 44.5',
    '双曲線正接波・傾斜係数 44.6',
    '双曲線正接波・傾斜係数 44.7',
    '双曲線正接波・傾斜係数 44.8',
    '双曲線正接波・傾斜係数 44.9',
    '双曲線正接波・傾斜係数 45.0',
    '双曲線正接波・傾斜係数 45.1',
    '双曲線正接波・傾斜係数 45.2',
    '双曲線正接波・傾斜係数 45.3',
    '双曲線正接波・傾斜係数 45.4',
    '双曲線正接波・傾斜係数 45.5',
    '双曲線正接波・傾斜係数 45.6',
    '双曲線正接波・傾斜係数 45.7',
    '双曲線正接波・傾斜係数 45.8',
    '双曲線正接波・傾斜係数 45.9',
    '双曲線正接波・傾斜係数 46.0',
    '双曲線正接波・傾斜係数 46.1',
    '双曲線正接波・傾斜係数 46.2',
    '双曲線正接波・傾斜係数 46.3',
    '双曲線正接波・傾斜係数 46.4',
    '双曲線正接波・傾斜係数 46.5',
    '双曲線正接波・傾斜係数 46.6',
    '双曲線正接波・傾斜係数 46.7',
    '双曲線正接波・傾斜係数 46.8',
    '双曲線正接波・傾斜係数 46.9',
    '双曲線正接波・傾斜係数 47.0',
    '双曲線正接波・傾斜係数 47.1',
    '双曲線正接波・傾斜係数 47.2',
    '双曲線正接波・傾斜係数 47.3',
    '双曲線正接波・傾斜係数 47.4',
    '双曲線正接波・傾斜係数 47.5',
    '双曲線正接波・傾斜係数 47.6',
    '双曲線正接波・傾斜係数 47.7',
    '双曲線正接波・傾斜係数 47.8',
    '双曲線正接波・傾斜係数 47.9',
    '双曲線正接波・傾斜係数 48.0',
    '双曲線正接波・傾斜係数 48.1',
    '双曲線正接波・傾斜係数 48.2',
    '双曲線正接波・傾斜係数 48.3',
    '双曲線正接波・傾斜係数 48.4',
    '双曲線正接波・傾斜係数 48.5',
    '双曲線正接波・傾斜係数 48.6',
    '双曲線正接波・傾斜係数 48.7',
    '双曲線正接波・傾斜係数 48.8',
    '双曲線正接波・傾斜係数 48.9',
    '双曲線正接波・傾斜係数 49.0',
)


# Additional symbolic presets: 10 families, 9000 parameter values each.
_EXTRA_WAVE_FAMILIES = (
    ('パルス波', 'デューティ比', '%'),
    ('非対称三角波', '上昇区間比', '%'),
    ('非対称台形波', '平坦部比', '%'),
    ('振幅変調', '変調度', '%'),
    ('周波数変調', '変調指数', ''),
    ('位相変調', '変調指数', ''),
    ('指数減衰正弦波', '減衰係数', ''),
    ('ガウスパルス列', '幅係数', ''),
    ('ローレンツパルス列', '幅係数', ''),
    ('双曲線正接波', '傾斜係数', ''),
)
WAVEFORM_NAMES += tuple(
    f'{family}・精密プリセット {parameter} {i//100}.{i%100:02d}{unit}'
    for family, parameter, unit in _EXTRA_WAVE_FAMILIES
    for i in range(1, 9001)
)


# Keep legacy names and indices stable; generate new presets only on demand.
_LEGACY_WAVES = WAVEFORM_NAMES
class WaveCatalog:
    def __init__(self): self.level = 0
    def count(self): return 10**68 if not self.level else 10**(100 + min(self.level-1, 900))  # finite preview ID window only
    def expression(self):
        return '10^68' if not self.level else f'DEPTHREPEAT[{self.level}×(10{{1000000}}10)](10^68)'
    def display(self):
        return '1無量大数（10^68）' if not self.level else self.expression()
    def __bool__(self): return True
    def __getitem__(self, i):
        if isinstance(i, slice): return [self[j] for j in range(*i.indices(self.count()))]
        if i < 0: i += self.count()
        if not 0 <= i < self.count(): raise IndexError(i)
        if i < len(_LEGACY_WAVES): return _LEGACY_WAVES[i]
        if i >= 10**68:
            family, n = divmod(i-10**68, 10)
            f,p,u = _EXTRA_WAVE_FAMILIES[n]
            return f'{f}・巨大化記号 {p} ID {i}'
        if i >= 10**32:
            family, n = divmod(i-10**32, (10**68-10**32)//10)
            f,p,u = _EXTRA_WAVE_FAMILIES[family]
            n += 1
            return f'{f}・無量大数精密 {p} {n//10**65}.{n%10**65:065d}{u}'
        if i >= 10**28:
            family, n = divmod(i-10**28, (10**32-10**28)//10)
            f,p,u = _EXTRA_WAVE_FAMILIES[family]
            n += 1
            return f'{f}・溝精密 {p} {n//10**29}.{n%10**29:029d}{u}'
        if i >= 10**24:
            family, n = divmod(i-10**24, (10**28-10**24)//10)
            f,p,u = _EXTRA_WAVE_FAMILIES[family]
            n += 1
            return f'{f}・穣精密 {p} {n//10**25}.{n%10**25:025d}{u}'
        if i >= 100_000_000_000_000_000_000:
            family, n = divmod(i-100_000_000_000_000_000_000, 99_990_000_000_000_000_000_000)
            f,p,u = _EXTRA_WAVE_FAMILIES[family]
            n += 1
            return f'{f}・秭精密 {p} {n//10**21}.{n%10**21:021d}{u}'
        if i >= 10_000_000_000_000_000:
            family, n = divmod(i-10_000_000_000_000_000, 9_999_000_000_000_000_000)
            f,p,u = _EXTRA_WAVE_FAMILIES[family]
            n += 1
            return f'{f}・垓精密 {p} {n//10**17}.{n%10**17:017d}{u}'
        if i >= 100_000_000:
            family, n = divmod(i-100_000_000, 999_999_990_000_000)
            f,p,u = _EXTRA_WAVE_FAMILIES[family]
            n += 1
            return f'{f}・京精密 {p} {n//10**13}.{n%10**13:013d}{u}'
        if i >= 10000000:
            family, n = divmod(i-10000000, 9000000)
            f,p,u = _EXTRA_WAVE_FAMILIES[family]
            n += 1
            return f'{f}・超極精密プリセット {p} {n//100000}.{n%100000:05d}{u}'
        if i >= 1000000:
            family, n = divmod(i-1000000, 900000)
            f,p,u = _EXTRA_WAVE_FAMILIES[family]
            n += 1
            return f'{f}・極精密プリセット {p} {n//10000}.{n%10000:04d}{u}'
        family, n = divmod(i-len(_LEGACY_WAVES), 90000)
        f,p,u = _EXTRA_WAVE_FAMILIES[family % len(_EXTRA_WAVE_FAMILIES)]
        n += 1
        return f'{f}・超精密プリセット {p} {n//1000}.{n%1000:03d}{u}'
class FixedWaveCatalog(tuple):
    level = 0
    def count(self): return len(self)

WAVEFORM_NAMES = FixedWaveCatalog(('正弦波','矩形波','三角波','余弦波','上昇のこぎり波','下降のこぎり波','パルス波','インパルス波（近似）','階段波','台形波','半波整流波','全波整流波','指数上昇波','指数減衰波','放物線波','ガウス波','シンク波','減衰振動波','複合波','振幅変調波','周波数変調波','位相変調波','ノイズ波','カオス波'))

class SelectedWaves:
    groups = ()
    def __init__(self, all_mode=False, indices=(), composite=False, individual=True):
        self.individual = bool(individual)
        self.composite = bool(composite)
        self.indices = set(range(24)) if all_mode else {i for i in indices if isinstance(i,int) and 0<=i<24}
    unspecified = False
    symbolic_models = ()
    def count(self): return (len(self.indices) if self.individual else 0) + int(self.composite and len(self.indices) >= 2) + int(self.unspecified) + len(self.symbolic_models)
    def expression(self): return str(self.count())
    def __bool__(self): return bool(self.count())
    def __contains__(self,i): return i in self.indices
    def __getitem__(self,k):
        if self.symbolic_models and k >= self.count()-len(self.symbolic_models): return self.symbolic_models[k-(self.count()-len(self.symbolic_models))]
        if self.unspecified and k == self.count()-len(self.symbolic_models)-1: return '波形指定なし'
        if self.composite and len(self.indices) >= 2 and k == (len(self.indices) if self.individual else 0):
            return "合成波（" + "＋".join(WAVEFORM_NAMES[i] for i in sorted(self.indices)) + "）"
        return WAVEFORM_NAMES[sorted(self.indices)[k]]
    def serialize(self): return {'fixed24':True,'indices':sorted(self.indices)}


def spatial_direction_expression(spatial):
    # Count only sampled poles, not an endpoint missed by the step.
    def count(key):
        a,b,d = spatial[key]
        return f'(floor(({b}−({a}))/({d}))+1)'
    a,b,d = spatial['elevation']
    start,end = Fraction(a),Fraction(b)
    poles = int(start == -90)
    if end == 90:
        if start == 90 or symbolic_tiny_step(d):
            poles += 1
        else:
            step = Fraction(validate_angle_step(d), ANGLE_SCALE)
            poles += int((Fraction(90)-start) % step == 0)
    az,el,pol = (count(k) for k in ('azimuth','elevation','polarization'))
    direction = f'({az}×({el}−{poles})+{poles})' if poles else f'({az}×{el})'
    return direction + '×' + pol

class App(ttk.Frame):
    def __init__(self, master, group, state, coordinator):
        super().__init__(master)
        self.group = group
        self.coordinator = coordinator
        # self.title('XWAV DEPTH・可変分割・基本24波形・仮想待機')
        self.state_data = state
        self.state_data.pop('wave_growth_level', None)
        saved_active = set(self.state_data.get('active', []))
        self.band_parts = self.state_data.get('band_parts', {})
        build_bands(self.band_parts)
        self.parent_members = {b[1]: [] for b in ORIGINAL_BANDS}
        for b in BANDS:
            self.parent_members[BAND_PARENT[b[1]]].append(b[1])
        match_active = remap_labels(saved_active)
        self.active = {b[1] for b in BANDS if match_active(b[1])}
        old_mode = '両方'
        saved_signs = self.state_data.get('band_signs', {})
        match_signs = remap_labels(saved_signs)
        self.band_signs = {b[1]: saved_signs.get(match_signs(b[1]), old_mode) for b in BANDS}
        self.band_signs['静的 0Hz'] = '両方'
        self.page = 0
        self.symbolic_step = symbolic_tiny_step(self.state_data.get('frequency_step_hz', ''))
        self.symbolic_angle = symbolic_tiny_step(self.state_data.get('angle_step_degrees', ''))
        self.step = DEFAULT_STEP * SCALE
        try:
            self.step = validate_step(str(self.state_data.get('frequency_step_hz', DEFAULT_STEP)))
        except ValueError:
            pass
        self.symbolic_step = None
        self.step = SCALE
        self.step_var = tk.StringVar(value='1')
        try:
            self.angle_step = validate_angle_step(str(self.state_data.get('angle_step_degrees', '1')))
        except ValueError:
            self.angle_step = ANGLE_SCALE
        self.harmonic_enabled = tk.BooleanVar(value=False)
        self.harmonic_count_var = tk.StringVar(value='1')
        self.harmonic_step_var = tk.StringVar(value='1')
        self.harmonic_count = '1'
        self.harmonic_step = '1'
        self.spatial = {'enabled':False}
        self.angle_enabled = tk.BooleanVar(value=False)
        self.angle_var = tk.StringVar(value=self.symbolic_angle or storage_fixed(self.angle_step))
        self.phase_count, self.az_count, self.elev_interior, self.direction_count = angle_counts(self.angle_step)
        self.combinations = self.phase_count if self.angle_enabled.get() else 1
        # 各非ゼロ周波数に360位相と64,442方向を象徴的に登録。0Hzは位相・方向なし。
        self.visible = []
        self.scope = tk.StringVar(value='すべて')
        self.goto_var = tk.StringVar()
        self.status = tk.StringVar()
        self.page_info = tk.StringVar()
        # Never overwrite an existing saved multiplier on startup.
        # A legacy value that cannot be validated remains in the state file
        # for manual recovery, rather than being silently destroyed.
        stored = self.state_data.get('registration_multiplier', DEFAULT_MULTIPLIER)
        self.registration_multiplier = '1'  # 旧登録倍率は保存データに保持し、計算には使わない
        # 仮想待機に含める波形（実音声のテスト波形とは独立）
        saved_wait = self.state_data.get('waiting_waveforms', ['正弦波', '矩形波', '三角波'])
        if isinstance(saved_wait, dict) and saved_wait.get('fixed24'):
            self._wave_selected = SelectedWaves(False, saved_wait.get('indices', []))
        elif isinstance(saved_wait, dict):
            if saved_wait.get('all'):
                self._wave_selected = SelectedWaves(True)
            else:
                names = {_LEGACY_WAVES[i] for i in saved_wait.get('indices', []) if isinstance(i,int) and 0<=i<len(_LEGACY_WAVES)}
                self._wave_selected = SelectedWaves(False, [i for i,n in enumerate(WAVEFORM_NAMES) if n in names])
        else:
            self._wave_selected = SelectedWaves(False, [i for i,n in enumerate(WAVEFORM_NAMES) if n in saved_wait])
        self._wave_page = 0
        self._wave_page_vars = {}
        saved_bit_index = str(self.state_data.get('bit_index_expression', 'DEPTH[1000000000000](10{1000000}10)'))
        if saved_bit_index == 'DEPTH[1000000000000](10{1000000}10)':
            saved_bit_index = 'DEPTH[DEPTH[DEPTH[DEPTH[DEPTH[1000000000000](10{1000000}10)](10{1000000}10)](10{1000000}10)](10{1000000}10)](10{1000000}10)'
        try:
            saved_bit_index = validate_bit_index(compact_depthrepeat(saved_bit_index))
        except ValueError:
            pass
        self.bit_index_var = coordinator.groups[0].bit_index_var if coordinator.groups else tk.StringVar(value=saved_bit_index)
        self._audio_callback_status = ''
        self._wobble_phase = 0.0
        self._make_ui()
        self._settings_save_job = None
        self.refresh()


    def _make_ui(self):
        root = ttk.Frame(self, padding=5)
        root.pack(fill='both', expand=True)
        if self.group == 1:
            bit_bar = ttk.Frame(self.coordinator.common_bit_frame)
            bit_bar.pack(fill='x', pady=1)
            bit_entry = ttk.Entry(bit_bar, textvariable=self.bit_index_var, width=20)
            bit_entry.pack(side='left', fill='x', expand=True, padx=3)
            bit_entry.bind('<Return>', lambda event: self.apply_bit_index())
            ttk.Button(bit_bar, text='bit指数保存', command=self.apply_bit_index).pack(side='left', padx=3)
            self.growth_count_var = tk.StringVar(value='1')
        else:
            self.growth_count_var = self.coordinator.groups[0].growth_count_var
        wait_bar = ttk.LabelFrame(root, text='仮想待機する波形', padding=3)
        wait_bar.pack(fill='x', pady=2)
        growth_bar = ttk.Frame(wait_bar)
        growth_bar.pack(fill='x')
        self.wave_growth_text = tk.StringVar(value=self._wave_selected.expression())
        ttk.Label(growth_bar,text='選択数：').pack(side='left')
        ttk.Label(growth_bar,textvariable=self.wave_growth_text).pack(side='left')
        ttk.Label(growth_bar,text=' / 24種類').pack(side='left')

        self.angle_summary = tk.StringVar()

        stepbar = ttk.Frame(root)
        stepbar.pack(fill='x', pady=1)
        ttk.Label(stepbar, text='周波数登録方式：上部で選択').pack(side='left')
        self.step_info = tk.StringVar(value='1 Hz')

        info = ttk.LabelFrame(root, text='現在の設定情報', padding=2)
        info.pack(fill='x', pady=1)
        ttk.Button(info, text='仮想登録総数の全式をコピー', command=self.copy_symbolic_total).pack(anchor='w')
        info_body = ttk.Frame(info)
        info_body.pack(fill='x')
        status_text = tk.Text(info_body, height=3, wrap='char', font=('', 9), relief='flat', state='disabled')
        info_scroll = ttk.Scrollbar(info_body, orient='vertical', command=status_text.yview)
        info_scroll.pack(side='right', fill='y')
        status_text.pack(side='left', fill='x', expand=True)
        status_text.configure(yscrollcommand=info_scroll.set)
        def update_status(*args):
            position = status_text.yview()[0]
            status_text.configure(state='normal')
            status_text.delete('1.0', 'end')
            status_text.insert('1.0', self.status.get())
            status_text.configure(state='disabled')
            status_text.yview_moveto(position)
        self.status.trace_add('write', update_status)
        update_status()
        split = ttk.Panedwindow(root, orient='vertical')
        split.pack(fill='both', expand=True)
        bottom = ttk.LabelFrame(split, text='待機周波数一覧（仮想表示・新しい帯域を優先）', padding=2)
        split.add(bottom, weight=1)
        controls = ttk.Frame(bottom)
        controls.pack(fill='x', pady=1)
        ttk.Label(controls, text='表示範囲').pack(side='left')
        scope_values = ['すべて'] + GROUPS + [b[1] for b in BANDS]
        scope_box = ttk.Combobox(controls, textvariable=self.scope, values=scope_values, state='readonly', width=15)
        self.scope_box = scope_box
        scope_box.pack(side='left', padx=5)
        scope_box.bind('<<ComboboxSelected>>', lambda e: self.reset_page())
        ttk.Button(controls, text='選択行コピー', command=self.copy_selected).pack(side='left', padx=4)
        listing = ttk.Frame(bottom)
        listing.pack(fill='both', expand=True)
        self.tree = ttk.Treeview(listing, displaycolumns=('number','band','hz','wave','state'), columns=('number','band','hz','wave','phase','azimuth','elevation','polarization','surface','state'), show='headings', selectmode='browse', height=4)
        for col, label, width in [('number','番号',90),('band','分類・帯域',125),('hz','周波数（Hz）',155),('wave','波形',70),('phase','位相',65),('azimuth','方位角',65),('elevation','仰角',65),('polarization','偏波角',110),('surface','波面形状',140),('state','状態',65)]:
            self.tree.heading(col, text=label)
            self.tree.column(col, width=width, anchor='w', stretch=col=='hz')
        self.tree.tag_configure('pos', background='#e7f2ff')
        tree_x = ttk.Scrollbar(listing, orient='horizontal', command=self.tree.xview)
        tree_x.pack(side='bottom', fill='x')
        ybar = ttk.Scrollbar(listing, orient='vertical', command=self.tree.yview)
        ybar.pack(side='right', fill='y')
        self.tree.pack(side='left', fill='both', expand=True)
        self.tree.configure(xscrollcommand=tree_x.set, yscrollcommand=ybar.set)
        nav = ttk.Frame(bottom)
        nav.pack(fill='x', pady=1)
        ttk.Button(nav, text='先頭', command=lambda: self.set_page(0)).pack(side='left', padx=2)
        ttk.Button(nav, text='前へ', command=lambda: self.set_page(self.page-1)).pack(side='left', padx=2)
        ttk.Button(nav, text='次へ', command=lambda: self.set_page(self.page+1)).pack(side='left', padx=2)
        ttk.Label(nav, textvariable=self.page_info, width=38).pack(side='left', fill='x', expand=True)

    @staticmethod
    def _read_multiplier(value):
        try:
            return validate_registration_multiplier(value)
        except ValueError:
            return DEFAULT_MULTIPLIER

    def _select_all_multiplier(self, event):
        # マウスの通常のカーソル移動処理より後に全選択する。
        event.widget.after_idle(lambda w=event.widget: w.selection_range(0, 'end'))

    def grow_bit_digit(self, mode='digit'):
        old = self.bit_index_var.get()
        try:
            self.bit_index_var.set(grow_bit_index_digit(old, mode))
            self.save()
            self.coordinator.refresh_common_bit()
        except (ValueError, OSError) as exc:
            self.bit_index_var.set(old)
            messagebox.showerror('bit指数エラー', str(exc))

    def increase_growth_digits(self):
        try:
            self.growth_count_var.set(growth_count_times_ten(self.growth_count_var.get()))
        except ValueError as exc:
            messagebox.showerror('巨大化回数', str(exc))

    def enlarge_bit_index(self):
        try:
            old = validate_bit_index(self.bit_index_var.get())
            sign = '-' if old.startswith('-') else ''
            old = old.lstrip('-')
            # Zero and fractional values are not positive integer operands.
            if not valid_operand(old, MAX_BIT_INDEX_CHARS):
                old = '1000000000000'
            count = self.growth_count_var.get().strip().replace(',', '').replace('，', '').replace('＾', '^')
            if not valid_operand(count, MAX_MULTIPLIER_CHARS):
                raise ValueError('巨大化回数は正の整数または10^Nなどの記号式で入力してください。')
            if count.isdecimal():
                new = validate_bit_index(compact_depthrepeat(old, int(count)))
            else:
                new = validate_bit_index(f'DEPTHREPEAT[{count}]({old})')
            self.bit_index_var.set(sign + new)
            self.apply_bit_index()
        except (ValueError, OSError) as exc:
            messagebox.showerror('bit指数エラー', str(exc))

    def apply_bit_index(self):
        try:
            expression = validate_bit_index(self.bit_index_var.get())
            if expression.startswith("DEPTHREPEAT["):
                expression = compact_depthrepeat(expression)
            self.bit_index_var.set(expression)
            self.state_data['bit_index_expression'] = expression
            self.save()
            self.coordinator.refresh_common_bit()  # 設定情報を維持・再表示
        except (ValueError, OSError) as exc:
            messagebox.showerror('bit指数エラー', str(exc))

    def schedule_settings_save(self, *_args):
        """Save changed audio settings after a short idle period."""
        if self._settings_save_job is not None:
            self.after_cancel(self._settings_save_job)
        self._settings_save_job = self.after(600, self._save_settings_debounced)

    def _save_settings_debounced(self):
        self._settings_save_job = None
        try:
            self.save()
        except (OSError, ValueError) as exc:
            self.status.set(f'設定保存エラー: {exc}')

    def save(self):
        self.state_data['band_parts'] = self.band_parts
        self.state_data = {**self.state_data, 'version':1, 'angle_enabled':self.angle_enabled.get(), 'waiting_waveforms':self._wave_selected.serialize(), 'active': [b[1] for b in BANDS if b[1] in self.active], 'band_signs':self.band_signs, 'frequency_step_hz':self.symbolic_step or storage_fixed(self.step), 'angle_step_degrees':self.symbolic_angle or storage_fixed(self.angle_step), 'bit_index_expression':validate_bit_index(self.bit_index_var.get()), 'harmonic_enabled':self.harmonic_enabled.get(), 'harmonic_count':self.harmonic_count, 'harmonic_step':self.harmonic_step, 'compact_multiplier_initialized':True, 'phase_degrees':{'start':0,'end_exclusive':360,'step':self.symbolic_angle or storage_fixed(self.angle_step),'per_frequency':self.angle_enabled.get()}, 'magnetic_direction':{'enabled':bool(self.spatial.get('enabled')), 'azimuth':self.spatial.get('azimuth'), 'elevation':self.spatial.get('elevation')}}
        self.state_data['spatial_settings'] = self.spatial
        for obsolete in ('remote_key','custom_wave_components','bit_audio_enabled','tone_peak_percent','output_gain_db','output_gain_unit','wobble_enabled','wobble_rate_hz','wobble_depth_percent'):
            self.state_data.pop(obsolete, None)
        self.coordinator.sync_common_settings()
        self.coordinator.persist()


    def grow_setting(self, kind):
        var = {'count':self.harmonic_count_var, 'harmonic':self.harmonic_step_var, 'hz':self.step_var}[kind]
        old = var.get().strip()
        try:
            new = grow_symbolic_setting(old, kind != 'count')
            if kind == 'count': validate_registration_multiplier(new)
            elif kind == 'harmonic': validate_harmonic_step(new)
            elif not symbolic_tiny_step(new): raise ValueError('Hz刻みの記号式が無効です')
            var.set(new)
            if kind == 'hz': self.apply_step()
            else: self.apply_harmonics()
        except (ValueError, OSError) as exc:
            messagebox.showerror('巨大化エラー', str(exc))

    def apply_harmonics(self):
        try:
            count = validate_registration_multiplier(self.harmonic_count_var.get())
            step = validate_harmonic_step(self.harmonic_step_var.get())
            # For concrete integers, require a meaningful range. Symbolic values
            # are stored as expressions and are never evaluated or expanded.
            if count.isdecimal() and step.isdecimal() and int(count) < 1:
                raise ValueError('最大次数は1以上にしてください。')
            self.harmonic_count, self.harmonic_step = count, step
            self.save()
            self.reset_page()
        except (ValueError, OSError) as exc:
            messagebox.showerror('高調波設定エラー', str(exc))

    def harmonic_description(self):
        if not self.harmonic_enabled.get():
            return '高調波OFF'
        return '倍数成分 1～' + operand_hint(self.harmonic_count) + '倍 / 刻み ' + operand_hint(self.harmonic_step)

    def make_spatial_panel(self, parent):
        win = ttk.LabelFrame(parent, text='空間設定（仮想待機）', padding=1)
        win.pack(fill='x', pady=0)
        enabled = tk.BooleanVar(value=bool(self.spatial.get('enabled', False)))
        top = ttk.Frame(win)
        top.pack(fill='x')
        ttk.Checkbutton(top, text='全周波数に空間設定を適用', variable=enabled).pack(side='left')
        angles = ttk.Frame(win)
        angles.pack(anchor='w')
        fields = {}
        for j, label in enumerate(('開始°','終了°','刻み°'), 1):
            ttk.Label(angles, text=label).grid(row=0,column=j,sticky='w',padx=2)
        for row, (key, label, lo, hi) in enumerate((('azimuth','方位角','0','359'),('elevation','仰角','-90','90'),('polarization','偏波角','0','179')), 1):
            ttk.Label(angles,text=label).grid(row=row,column=0,padx=2,sticky='w')
            fields[key] = [tk.StringVar(value=v) for v in self.spatial.get(key,[lo,hi,'1'])]
            for col,var in enumerate(fields[key],1):
                ttk.Entry(angles,textvariable=var,width=8).grid(row=row,column=col,padx=2,sticky='w')
        shapes = ('平面波','球面波（発散）','球面波（収束）','円筒波（発散）','円筒波（収束）','任意波面（未定義）')
        flags = {name:tk.BooleanVar(value=name in self.spatial.get('shapes',['平面波'])) for name in shapes}
        shape_frame = ttk.Frame(angles)
        shape_frame.grid(row=0,column=4,rowspan=4,sticky='nw',padx=(8,0))
        ttk.Label(shape_frame,text='波面形状').grid(row=0,column=0,columnspan=2,sticky='w')
        for i,(name,var) in enumerate(flags.items()):
            ttk.Checkbutton(shape_frame,text=name,variable=var).grid(row=1+i//2,column=i%2,sticky='w')
        def apply():
            try:
                result = {'enabled':enabled.get()}
                for key,low,high,exclusive in (('azimuth',0,360,True),('elevation',-90,90,False),('polarization',0,180,True)):
                    a,b,step = [v.get().strip() for v in fields[key]]
                    x,y = Decimal(a),Decimal(b)
                    if not x.is_finite() or not y.is_finite() or not low <= x <= y <= high or (exclusive and y == high):
                        raise ValueError(key+' の角度範囲が不正です。')
                    if not symbolic_tiny_step(step):
                        validate_angle_step(step)
                    result[key] = [a,b,step]
                result['shapes'] = [name for name,var in flags.items() if var.get()]
                if not result['shapes']:
                    raise ValueError('波面形状を1つ以上選択してください。')
                old = self.spatial
                self.spatial = result
                try: self.save()
                except Exception:
                    self.spatial = old
                    raise
                self.coordinator.refresh_common_bit()
            except (ValueError, InvalidOperation, OSError) as exc:
                messagebox.showerror('空間設定エラー',str(exc),parent=self)
        ttk.Button(top,text='保存・適用',command=apply).pack(side='right',padx=2)

    def spatial_label(self, key):
        a,b,step = self.spatial[key]
        return a+'°' if a == b else a+'～'+b+'° / '+step

    def update_angle_controls(self):
        state = "normal" if self.angle_enabled.get() else "disabled"
        self.angle_entry.configure(state=state)
        self.angle_apply_button.configure(state=state)

    def toggle_angle(self):
        self.update_angle_controls()
        self.save()
        self.coordinator.refresh_common_bit()

    def apply_angle_step(self):
        if not self.angle_enabled.get():
            return
        symbolic = symbolic_tiny_step(self.angle_var.get())
        if symbolic:
            self.symbolic_angle = symbolic
            self.angle_var.set(symbolic)
            self.save()
            self.coordinator.refresh_common_bit()
            return
        try:
            value = validate_angle_step(self.angle_var.get())
        except ValueError as exc:
            messagebox.showerror('位相刻みエラー', str(exc))
            return
        self.symbolic_angle = None
        self.angle_step = value
        self.angle_var.set(storage_fixed(value))
        self.save()
        self.coordinator.refresh_common_bit()

    def apply_step(self):
        symbolic = symbolic_tiny_step(self.step_var.get())
        if symbolic:
            self.symbolic_step = symbolic
            self.step_var.set(symbolic)
            self.step_info.set(symbolic + ' Hz')
            self.save()
            self.reset_page()
            return
        try:
            value = validate_step(self.step_var.get())
        except ValueError as exc:
            messagebox.showerror('刻み間隔エラー', str(exc))
            return
        self.symbolic_step = None
        self.step = value
        self.step_var.set(storage_fixed(value))
        self.step_info.set(f'{format_hz(value)} Hz')
        self.save()
        self.reset_page()

    def reset_step(self):
        self.step_var.set(str(DEFAULT_STEP))
        self.apply_step()

    def register_group(self, group):
        for b in BANDS:
            if group is None or b[0] == group:
                self.active.add(b[1])
        self.save()
        self.reset_page()




    def clear_all(self):
        if messagebox.askyesno('確認', '全帯域の待機登録をすべて解除しますか？\n元のXWAV登録データには影響しません。'):
            self.active.clear()
            self.save()
            self.reset_page()

    def edit_band_parts(self):
        win = tk.Toplevel(self); win.title('帯域別分割数設定'); win.transient(self.winfo_toplevel()); win.grab_set()
        variables = {}
        for i, (_, name, _, _) in enumerate(ORIGINAL_BANDS):
            col = (i//17)*2; row = i%17+1
            ttk.Label(win,text=name).grid(row=row,column=col,sticky='w',padx=4)
            v = tk.StringVar(value=str(1 if i==0 else self.band_parts.get(name,13)))
            variables[name]=v
            ttk.Spinbox(win,from_=1,to=10000,textvariable=v,width=6,state='disabled' if i==0 else 'normal').grid(row=row,column=col+1,padx=4)
        all_v=tk.StringVar(value='13')
        bar=ttk.Frame(win); bar.grid(row=0,column=0,columnspan=4,sticky='w')
        ttk.Label(bar,text='一括分割数 (1～10000)').pack(side='left')
        ttk.Entry(bar,textvariable=all_v,width=6).pack(side='left')
        def fill():
            for name,v in variables.items():
                if name!='静的 0Hz': v.set(all_v.get())
        ttk.Button(bar,text='一括入力',command=fill).pack(side='left')
        def apply():
            try:
                parts={name:int(v.get()) for name,v in variables.items()}
                if any(not 1<=n<=10000 for n in parts.values()): raise ValueError()
            except ValueError:
                messagebox.showerror('入力エラー','1～10000の整数を入力してください。',parent=win); return
            self.coordinator.change_parts(parts)
            win.destroy()
        ttk.Button(win,text='決定',command=apply).grid(row=18,column=2,sticky='e')
        ttk.Button(win,text='キャンセル',command=win.destroy).grid(row=18,column=3)

    def sync_parts(self, parts):
        old_active=self.active.copy(); old_signs=self.band_signs.copy()
        self.band_parts=dict(parts)
        match_active=remap_labels(old_active); match_signs=remap_labels(old_signs)
        self.active={b[1] for b in BANDS if match_active(b[1])}
        self.band_signs={b[1]:old_signs.get(match_signs(b[1]),'両方') for b in BANDS}
        self.parent_members = {b[1]: [] for b in ORIGINAL_BANDS}
        for b in BANDS:
            self.parent_members[BAND_PARENT[b[1]]].append(b[1])
        self._parts_dirty=True
        self.page=0
        self.scope.set('すべて')

    def rebuild_detail_parts(self):
        self._parts_dirty=False
        self.scope_box.configure(values=['すべて']+GROUPS+[b[1] for b in BANDS])
        self.scope.set('すべて'); self.reset_page()





    def open_wave_selector(self, common=False):
        if common:
            return self.open_dual_wave_selector()
        win = tk.Toplevel(self)
        win.title('G1 共通波形選択' if common else '基本24波形の選択')
        win.transient(self.winfo_toplevel())
        win.grab_set()
        frame = ttk.Frame(win,padding=12)
        frame.pack(fill='both',expand=True)
        summary = tk.StringVar()
        ttk.Label(frame,textvariable=summary).pack(anchor='w')
        listing = ttk.Frame(frame)
        listing.pack(fill='both',expand=True,pady=8)
        if common: ttk.Label(frame,text='G1の選択を初期表示し、決定時に両方へ適用します。').pack(anchor='w')
        variables = [tk.BooleanVar(value=i in self._wave_selected) for i in range(24)]
        def update(): summary.set(f'選択数：{sum(v.get() for v in variables)} / 24')
        for i,name in enumerate(WAVEFORM_NAMES):
            ttk.Checkbutton(listing,text=name,variable=variables[i],command=update).grid(row=i//3,column=i%3,sticky='w',padx=8,pady=5)
        for c in range(3): listing.columnconfigure(c,weight=1)
        actions = ttk.Frame(frame)
        actions.pack(fill='x')
        def choose(mode):
            for i,v in enumerate(variables): v.set(mode=='all' or (mode=='basic' and i<3))
            update()
        def confirm():
            selected = [i for i,v in enumerate(variables) if v.get()]
            if common:
                for g in self.coordinator.groups:
                    g._wave_selected = SelectedWaves(False,selected)
                    g.wave_growth_text.set(g._wave_selected.expression())
                    g.state_data['waiting_waveforms'] = g._wave_selected.serialize()
                    self.coordinator._dirty_groups.add(g.group)
                try: self.coordinator.persist()
                except OSError as exc:
                    messagebox.showerror('保存エラー',str(exc),parent=win)
                    return
                win.destroy()
                self.coordinator.refresh_visible_group()
            else:
                self._wave_selected = SelectedWaves(False,selected)
                win.destroy()
                self.update_wait_waveforms()
        for label,mode in [('全選択','all'),('選択解除','none'),('基本3波形','basic')]:
            ttk.Button(actions,text=label,command=lambda m=mode:choose(m)).pack(side='left',padx=2)
        ttk.Button(actions,text='決定',command=confirm).pack(side='right',padx=2)
        ttk.Button(actions,text='キャンセル',command=win.destroy).pack(side='right',padx=2)
        update()
        win.update_idletasks()
        win.minsize(win.winfo_reqwidth(),win.winfo_reqheight())

    def open_dual_wave_selector(self, embedded=None):
        win = embedded if embedded is not None else tk.Toplevel(self)
        if embedded is None:
            win.title('G1 個別波形選択')
            win.transient(self.winfo_toplevel())
            win.grab_set()
        frame = ttk.Frame(win, padding=2)
        frame.pack(fill='both', expand=True)
        groups = self.coordinator.groups
        variables = [[tk.BooleanVar(master=win, value=i in g._wave_selected) for i in range(24)] for g in groups]
        composite_vars = [tk.BooleanVar(master=win, value=bool(g.state_data.get("composite_wave", False))) for g in groups]
        individual_vars = [tk.BooleanVar(master=win, value=bool(g.state_data.get("individual_wave", True))) for g in groups]
        summary = ttk.Label(frame)
        summary.pack(anchor='w')
        listing = ttk.Frame(frame)
        listing.pack(fill='both', expand=True, pady=4)
        labels = []
        for block in range(3):
            for c, text in enumerate(('波形名', '選択')):
                ttk.Label(listing, text=text).grid(row=0, column=block*2+c, padx=3)
        def update():
            summary.configure(text='  /  '.join(f'G{j+1}: 選択 {sum(v.get() for v in vs)}/24・個別登録 {sum(v.get() for v in vs) if individual_vars[j].get() else 0}' + (" ＋合成波1" if composite_vars[j].get() and sum(v.get() for v in vs)>=2 else "") for j,vs in enumerate(variables)))
            for i, label in enumerate(labels):
                a = variables[0][i].get()
                label.configure(fg='#2563eb' if a else '#64748b')
        for i,name in enumerate(WAVEFORM_NAMES):
            row, col = i%8+1, (i//8)*2
            label = tk.Label(listing, text=name, anchor='w')
            label.grid(row=row,column=col,sticky='w',padx=3,pady=0)
            labels.append(label)
            for j,vs in enumerate(variables):
                ttk.Checkbutton(listing,variable=vs[i],command=lambda j=j: apply_wave(j)).grid(row=row,column=col+j+1,padx=3,pady=0)
        individual_bar = ttk.Frame(frame)
        individual_bar.pack(fill="x")
        ttk.Label(individual_bar, text="個別波形").pack(side="left")
        for j,v in enumerate(individual_vars):
            ttk.Checkbutton(individual_bar, text='登録', variable=v, command=lambda j=j: apply_wave(j)).pack(side="left", padx=8)
        composite_bar = ttk.Frame(frame)
        composite_bar.pack(fill="x")
        ttk.Label(composite_bar, text="合成波（選択波形の等重み平均・2種類以上）").pack(side="left")
        for j,v in enumerate(composite_vars):
            ttk.Checkbutton(composite_bar, text='登録', variable=v, command=lambda j=j: apply_wave(j)).pack(side="left", padx=8)
        def apply_wave(j):
            g, vs = groups[j], variables[j]
            old = g._wave_selected
            old_state = g.state_data.get('waiting_waveforms')
            old_individual = bool(g.state_data.get("individual_wave", True))
            g.state_data["individual_wave"] = individual_vars[j].get()
            old_composite = bool(g.state_data.get("composite_wave", False))
            g.state_data["composite_wave"] = composite_vars[j].get()
            g._wave_selected = SelectedWaves(False, [i for i,v in enumerate(vs) if v.get()])
            g.wave_growth_text.set(g._wave_selected.expression())
            g.state_data['waiting_waveforms'] = g._wave_selected.serialize()
            try:
                self.coordinator.persist()
            except OSError as exc:
                g.state_data["individual_wave"] = old_individual
                individual_vars[j].set(old_individual)
                g.state_data["composite_wave"] = old_composite
                composite_vars[j].set(old_composite)
                g._wave_selected = old
                g.wave_growth_text.set(old.expression())
                g.state_data['waiting_waveforms'] = old_state
                for i,v in enumerate(vs): v.set(i in old)
                update()
                messagebox.showerror('保存エラー', str(exc), parent=win)
                return
            update()
            self.coordinator._dirty_groups.add(g.group)
            self.coordinator.refresh_visible_group()
        update()
        win.update_idletasks()
        if embedded is None: win.minsize(win.winfo_reqwidth(),win.winfo_reqheight())

    def wait_waveforms(self):
        return self._wave_selected

    def update_wait_waveforms(self):
        self.wave_growth_text.set(self._wave_selected.expression())
        self.save()
        self.reset_page()

    def effective_waves(self):
        indices = set(self._wave_selected.indices)
        if False and self.angle_enabled.get() and {0, 3} <= indices:
            # A complete quarter-turn-aligned phase grid makes cosine redundant.
            if (self.symbolic_angle and re.fullmatch(r'10\^-\d+', self.symbolic_angle)) or (not self.symbolic_angle and (90 * ANGLE_SCALE) % self.angle_step == 0):
                indices.remove(3)
        result = SelectedWaves(False, [], False, False)
        result.unspecified = self.coordinator.special_wave_vars["波形指定なし"].get()
        result.symbolic_models = tuple(n for n,v in self.coordinator.special_wave_vars.items() if n not in ("波形なし","波形指定なし") and v.get())
        return result

    def ranges(self):
        selected = self.scope.get()
        return [(b, band_count(b, self.step), (1 if b[1] == '静的 0Hz' else self.combinations * self.effective_waves().count()))
                for b in reversed(BANDS)
                if b[3] is not None and b[1] in self.active and (self.effective_waves().count() or b[1] == '静的 0Hz') and selected in ('すべて', b[0], b[1])]

    def copy_symbolic_total(self):
        value = self.symbolic_total([b for b in BANDS if b[1] in self.active and self.scope.get() in ('すべて', b[0], b[1])])
        self.clipboard_clear()
        self.clipboard_append(value)

    def symbolic_total(self, bands):
        if self.coordinator.continuous_var.get() and self.effective_waves().count() and any(b[1]!='静的 0Hz' for b in bands): return '𝔠 = 2^ℵ₀（非可算無限）'
        """Formal cardinality expression; preview limits never enter this total."""
        if not self.effective_waves().count(): return '1' if any(b[1] == '静的 0Hz' for b in bands) else '0'
        w = '(' + self.effective_waves().expression() + ')'
        step = self.symbolic_step or storage_fixed(self.step)
        if self.spatial.get('enabled'):
            angle = spatial_direction_expression(self.spatial) + '×' + str(len(self.spatial['shapes']))
            if self.angle_enabled.get():
                angle += '×ceil(360/(' + (self.symbolic_angle or storage_fixed(self.angle_step)) + '))'
        elif self.angle_enabled.get():
            d = self.symbolic_angle or storage_fixed(self.angle_step)
            angle = f'ceil(360/({d}))'
        else:
            angle = '1'
        terms = []
        for b in bands:
            if b[1] == '静的 0Hz': terms.append('1'); continue
            if b[3] is None: return '上限なし（有限総数なし）'
            if self.symbolic_step:
                lo = '1' if b[2] == 0 else f'ceil({band_text(b[2])}/({step}))'
                n = f'(ceil({band_text(b[3])}/({step}))−{lo})'
            else:
                n = str(band_count(b, self.step))
            terms.append(n)
        static = '静的 0Hz' in [b[1] for b in bands]
        dynamic = [t for b,t in zip(bands,terms) if b[1] != '静的 0Hz']
        parts = (['1'] if static else []) + ([w+'×('+ '+'.join(dynamic)+')×('+angle+')'] if dynamic else [])
        return ' + '.join(parts) or '0'

    def waiting_status(self, mode):
        angle = (self.symbolic_angle or storage_fixed(self.angle_step)) + '°' if self.angle_enabled.get() else 'OFF'
        wave_label = self._wave_selected.expression() + '（合成波を含む登録種類数 ' + self.effective_waves().expression() + '）'

        lines = [f'{mode} | 波形 {wave_label}種類 | 登録帯域 {len(self.active)}/{len(BANDS)}',
                 '1Hz刻みの周波数登録']
        if self.spatial.get('enabled'):
            for key, name in (('azimuth','方位角'),('elevation','仰角'),('polarization','偏波角')):
                a,b,step = self.spatial[key]
                lines.append(f'{name}：{a}～{b}° | 刻み {step}°')
            lines.append('波面形状：' + ' / '.join(self.spatial['shapes']))
            lines.append('方向の重複除外：仰角±90°では方位角を1件として計算')
        else:
            pass
        return '\n'.join(lines)

    def refresh(self):
        self.coordinator.refresh_shared()
        if self.coordinator.continuous_var.get():
            bands=[b for b in BANDS if b[1] in self.active and self.scope.get() in ('すべて',b[0],b[1]) and (b[1]=='静的 0Hz' or self.effective_waves().count())]
            self.tree.delete(*self.tree.get_children())
            for i,b in enumerate(bands,1):
                hz='0' if b[1]=='静的 0Hz' else ('(' if b[2]==0 else '[')+band_text(b[2])+', '+('∞' if b[3] is None else band_text(b[3]))+') Hz'
                self.tree.insert('', 'end', values=(str(i),b[1],hz,'静的成分' if b[1]=='静的 0Hz' else ' / '.join(self.effective_waves()[k] for k in range(self.effective_waves().count())),'なし','なし','なし','なし','なし','連続区間'),tags=('pos',))
            self.status.set('完全連続（Δf→0・仮想）｜登録総数：'+self.symbolic_total(bands))
            self.page_info.set(f'連続区間：{len(bands)}件'); self.page=0
            return
        if not self.effective_waves().count() and '静的 0Hz' not in self.active:
            self.status.set(self.waiting_status('波形未選択') + '\n仮想登録総数：0')
            self.tree.delete(*self.tree.get_children())
            self.page_info.set('波形未選択（表示 0件）')
            self.page = 0
            return
        unbounded = [b for b in BANDS if b[3] is None and b[1] in self.active and self.scope.get() in ('すべて', b[0], b[1])]
        unbounded_active = bool(unbounded)
        if (WAVEFORM_NAMES.level and self._wave_selected.groups) or self.spatial.get('enabled') or self.symbolic_step or (self.angle_enabled.get() and self.symbolic_angle) or unbounded_active or self.harmonic_enabled.get():
            # Only render 150 symbolic frequency samples. Never expand 10^-N,
            # enumerate phase/direction products, or allocate a giant power of 10.
            self.status.set(self.waiting_status('記号待機') + '\n仮想登録総数：' + strength_preview(self.symbolic_total([b for b in BANDS if b[1] in self.active and self.scope.get() in ('すべて', b[0], b[1])]), 180))
            self.angle_summary.set('全周波数への空間設定ON' if self.spatial.get('enabled') else '位相は記号管理' if self.angle_enabled.get() else '位相OFF：周波数のみ')
            self.tree.delete(*self.tree.get_children())
            selected = self.scope.get()
            bands = [b for b in reversed(BANDS) if b[1] in self.active and (self.effective_waves().count() or b[1] == '静的 0Hz') and
                     selected in ('すべて', b[0], b[1])]
            if not bands:
                self.page = 0
                self.page_info.set('登録帯域なし（表示 0件）')
                return
            # This is a bounded preview, NOT a claim that all frequency/angle
            # combinations have been enumerated or even counted.
            b = unbounded[-1] if unbounded_active and self.effective_waves().count() else bands[0]
            begin = self.page * PAGE_SIZE
            step_text = self.symbolic_step or storage_fixed(self.step)
            wave_names = self.effective_waves()
            for local in range(PAGE_SIZE):
                index = begin + local
                wave = '静的成分' if b[1] == '静的 0Hz' else wave_names[index % wave_names.count()]
                freq_index = index if b[1] == '静的 0Hz' else index // wave_names.count()
                if b[1] == '静的 0Hz':
                    if freq_index: break
                    hz, phase, azimuth, elevation = '0', 'なし', 'なし', 'なし'
                elif b[3] is None:
                    hz = ('10^1000' if b[2] == 10**1000 else band_text(b[2])) + ' + ' + str(freq_index) + '×(' + step_text + ') Hz（記号）'
                    phase, azimuth, elevation = '0°（代表）', 'なし', 'なし'
                elif self.symbolic_step:
                    base = band_text(b[2])
                    # The band starting above 0 Hz begins at the first step.
                    hz = (str(freq_index + 1) + '×' + step_text if b[2] == 0 else
                          base + ' + ' + str(freq_index) + '×' + step_text)
                    phase, azimuth, elevation = '0°（代表）', 'なし', 'なし'
                else:
                    first = band_first(b, self.step)
                    tick = first + freq_index * self.step
                    if tick >= band_ticks(b[3]): break
                    hz = format_hz(tick)
                    phase, azimuth, elevation = '0°（代表）', 'なし', 'なし'
                if not self.angle_enabled.get() or b[1] == '静的 0Hz':
                    phase, azimuth, elevation = 'なし', 'なし', 'なし'
                pol, surface = 'なし', 'なし'
                if self.spatial.get('enabled') and b[1] != '静的 0Hz':
                    azimuth = self.spatial_label('azimuth')
                    elevation = self.spatial_label('elevation')
                    pol = self.spatial_label('polarization')
                    surface = ' / '.join(self.spatial['shapes'])
                harmonic_label = 'なし（0Hz）' if b[1] == '静的 0Hz' else (self.harmonic_description() if self.harmonic_enabled.get() else '基本波のみ')
                self.tree.insert('', 'end', values=(str(index + 1),
                    b[0] + ' / ' + b[1], hz, wave, phase, azimuth, elevation, pol, surface,
                    '静的成分' if b[1] == '静的 0Hz' else '1Hz刻み'), tags=('pos',))
            self.page_info.set('記号プレビュー：' + b[1] + ' | ページ ' +
                str(self.page + 1) + (' | 150件ずつ（位相は代表値のみ）' if self.angle_enabled.get() else ' | 150件ずつ（位相OFF）'))
            return
        self.phase_count, self.az_count, self.elev_interior, self.direction_count = angle_counts(self.angle_step)
        self.combinations = self.phase_count if self.angle_enabled.get() else 1
        self.angle_summary.set(f'{compact_number(self.phase_count)}位相' if self.angle_enabled.get() else '位相OFF：周波数のみ')
        all_n = sum(band_count(b, self.step) for b in BANDS if b[1] in self.active)
        total_phases = sum(n * combinations for _, n, combinations in self.ranges())
        self.status.set(self.waiting_status('待機中') + f'\n周波数：{compact_number(all_n)}種 | 波形・位相の組合せ：{compact_number(total_phases)}件')
        self.tree.delete(*self.tree.get_children())
        ranges = self.ranges()
        total = sum(n * phases for _, n, phases in ranges)
        pages = max(1, (total + PAGE_SIZE - 1) // PAGE_SIZE)
        self.page = min(max(0, self.page), pages-1)
        begin = self.page * PAGE_SIZE
        end = min(total, begin + PAGE_SIZE)
        self.page_info.set(f'ページ {compact_number(self.page+1)}/{compact_number(pages)}　（表示 {compact_number(begin+1 if total else 0)}〜{compact_number(end)} / {compact_number(total)}件）')
        offset = 0
        wave_names = self.effective_waves()
        wave_count = wave_names.count()
        for b, n, combinations in ranges:
            block = n * combinations
            lo = max(0, begin - offset)
            hi = min(block, end - offset)
            if lo < hi:
                first = 0 if b[1] == '静的 0Hz' else band_first(b, self.step)
                for idx in range(lo, hi):
                    hz = first + self.step * (idx // combinations)
                    wave = '静的成分' if b[1] == '静的 0Hz' else wave_names[idx % wave_count]
                    angle_combinations = combinations // max(1, wave_count)
                    azimuth, elevation = 'なし', 'なし'
                    if b[1] == '静的 0Hz' or not self.angle_enabled.get():
                        phase = 'なし'
                    else:
                        sub = (idx // wave_count) % angle_combinations
                        phase = f'{format_angle((sub * self.angle_step * (hz // SCALE)) % (360 * ANGLE_SCALE))}°'
                    self.tree.insert('', 'end', values=(f'{offset+idx+1:,}', f'{b[0]} / {b[1]}', format_hz(hz), wave, phase, azimuth, elevation, 'なし', 'なし', '1Hz刻み' if hz else '静的成分'), tags=('pos',))
            offset += block
            if offset >= end: break

    def reset_page(self):
        self.page = 0
        self.refresh()

    def set_page(self, page):
        if page < 0: return
        if (WAVEFORM_NAMES.level and self._wave_selected.groups) or self.spatial.get('enabled') or self.symbolic_step or (self.angle_enabled.get() and self.symbolic_angle) or any(b[3] is None and b[1] in self.active and self.scope.get() in ('すべて',b[0],b[1]) for b in BANDS) or self.harmonic_enabled.get():
            selected = self.scope.get()
            shown = [b for b in reversed(BANDS) if b[1] in self.active and selected in ('すべて', b[0], b[1])]
            if not shown or (shown[0][1] == '静的 0Hz' and page > 0): return
        self.page = page
        self.refresh()

    def goto_frequency(self):
        if not self._wave_selected: return
        if (WAVEFORM_NAMES.level and self._wave_selected.groups) or self.spatial.get('enabled') or self.symbolic_step or (self.angle_enabled.get() and self.symbolic_angle) or any(b[3] is None and b[1] in self.active and self.scope.get() in ('すべて',b[0],b[1]) for b in BANDS) or self.harmonic_enabled.get():
            messagebox.showinfo('記号待機モード', '周波数の直接ジャンプは記号モードでは未対応です。ページ移動をご利用ください。')
            return
        raw = self.goto_var.get().strip().replace(',', '').replace('，', '')
        try:
            target = parse_fixed(raw)
        except (ValueError, InvalidOperation):
            messagebox.showerror('入力エラー', f'0以上の周波数を小数第{PRECISION}位までのHzで入力してください。')
            return
        if target != 0 and target % self.step:
            messagebox.showinfo('刻み間隔', f'入力周波数は{format_hz(self.step)}Hzの整数倍ではありません。')
            return
        offset = 0
        for b, n, combinations in self.ranges():
            first = 0 if b[1] == '静的 0Hz' else band_first(b, self.step)
            if first <= target < band_ticks(b[3]) and (target == 0) == (b[1] == '静的 0Hz'):
                delta = target - first
                if (combinations == 1 or delta % self.step == 0) and 0 <= delta // self.step < n:
                    global_index = offset + (delta // self.step) * combinations
                    self.page = global_index // PAGE_SIZE
                    self.refresh()
                    row_index = global_index % PAGE_SIZE
                    children = self.tree.get_children()
                    if row_index < len(children):
                        iid = children[row_index]
                        self.tree.selection_set(iid)
                        self.tree.see(iid)
                    return
            offset += n * combinations
        messagebox.showinfo('対象外', '現在の表示範囲に、この周波数の待機登録はありません。')

    def copy_selected(self):
        selection = self.tree.selection()
        if not selection: return
        value = '\t'.join(self.tree.set(selection[0], col) for col in ('hz', 'wave'))
        self.clipboard_clear()
        self.clipboard_append(value)
        self.update_idletasks()

    def close(self):
        if self._settings_save_job is not None:
            self.after_cancel(self._settings_save_job)
            self._settings_save_job = None
        try: self.save()
        except OSError as exc:
            messagebox.showerror('保存エラー', str(exc))
            return
        self.destroy()

BODY_TISSUES = ('全身（簡易）','皮膚','皮下脂肪','筋肉','血液','骨','内臓')

def body_model(depth, reflection, attenuation):
    # User-defined toy energy balance, not a human exposure or safety model.
    d,r,a=map(float,(depth,reflection,attenuation))
    if not all(map(math.isfinite,(d,r,a))) or d<0 or not 0<=r<=100 or a<0:
        raise ValueError('距離・減衰係数は0以上、反射率は0〜100%の有限値にしてください。')
    t=(1-r/100)*math.exp(-a*d)
    return 100*t, max(0,100-r-100*t),r

def derived_material_rates(t, a):
    try:
        t, a = Decimal(str(t)), Decimal(str(a))
        if not (t.is_finite() and a.is_finite() and 0 <= t <= 100 and 0 <= a <= 100 and t+a <= 100):
            return None
        return dict(transmission=str(t), absorption=str(a), reflection=str(100-t-a))
    except (InvalidOperation, ValueError):
        return None


class MaterialGroupPanel(ttk.Frame):
    def __init__(self, parent, owner, index, settings):
        super().__init__(parent, padding=2)
        self.owner=owner
        self.index=index
        self.body_settings=settings
        self.build_body_panel(self)

    def persist(self):
        self.owner.material_group_states[self.index]=self.body_settings
        self.owner.body_settings={'model':'three_material_override','material_groups':self.owner.material_group_states,'full_transmission':self.owner.full_transmission.get(),'anatomy22_initialized':self.owner.anatomy22_initialized,'world_catalog_v2':True,'materials_catalog_v3':True}
        if len(self.owner.material_panels)==4:
            self.owner.refresh_linked_rates()
            self.owner.persist()

    def build_body_panel(self, parent):
        groups=(
            ('気象・液体・動植物',('空気','雲（水滴）','雲（氷晶）','霧','雨','雨水','雪','水','海水','油','氷','動物','猫','昆虫','植物')),
            ('一般物質',('土','砂','粘土','岩石','コンクリート','レンガ','石膏','木材','鉄','銅','アルミニウム','ステンレス','プラスチック','ゴム','シリコン','綿','ポリエステル','ガラス','セラミック','紙')),
            ('人体・頭部・上肢',('人体','頭皮','頭蓋骨','脳','顔','耳','鼻','目','歯','頸部','喉','胸部','腹部','背中','腰','肩','上腕','前腕','手','指')),
            ('下肢・内臓・組織',('太もも','膝','ふくらはぎ','足','足の裏','足指','内臓','心臓','肺','胃','肝臓','腎臓','小腸','大腸','膀胱','皮膚','毛穴','炎症部位','脂肪','皮下脂肪','筋肉','骨','血液','軟骨','血管','神経','脊髄','脳脊髄液','リンパ液','滑液','腱')),
        )
        # Balance columns while retaining category order; all names are unique.
        organ_additions=('食道', '十二指腸', '空腸', '回腸', '盲腸', '虫垂', '結腸', '上行結腸', '横行結腸', '下行結腸', 'S状結腸', '直腸', '肛門', '胆嚢', '膵臓', '胆管', '咽頭', '喉頭', '気管', '気管支', '細気管支', '肺胞', '動脈', '静脈', '毛細血管', '腎盂', '尿管', '尿道', '下垂体', '松果体', '甲状腺', '副甲状腺', '副腎', '脾臓', '胸腺', '扁桃', 'リンパ節', 'リンパ管', '大脳', '小脳', '脳幹', '精巣', '精巣上体', '精管', '精嚢', '前立腺', '尿道球腺', '卵巣', '卵管', '子宮', '子宮頸部', '膣', '横隔膜', '腹膜', '胸膜', '心膜', '腸間膜', '唾液腺', '耳下腺', '顎下腺', '舌下腺', '舌', '骨髄', '視床', '視床下部', '延髄', '橋', '中脳', '膵管', '総胆管', '腎皮質', '腎髄質', '子宮内膜')
        defaults=tuple(n for _,names in groups for n in names)+organ_additions
        self.material_names=list(dict.fromkeys(self.body_settings.get('materials',defaults)))
        if not self.body_settings.get('organ_expansion_v1',False):
            self.material_names.extend(n for n in organ_additions if n not in self.material_names)
        material_set=set(self.material_names)
        self.material_registration=list(dict.fromkeys(n for n in self.body_settings.get("registration_order",self.material_names) if n in material_set))
        registered=set(self.material_registration)
        self.material_registration.extend(n for n in self.material_names if n not in registered)
        materials=self.material_names
        self.folders=list(dict.fromkeys(['未分類']+[x for x in self.body_settings.get('folders',[]) if isinstance(x,str) and x]))
        self.folder_map=dict(self.body_settings.get('folder_map',{}))
        self.closed_folders=set(self.body_settings.get('closed_folders',[]))
        self.human_rows=[]
        old=self.body_settings
        self.body_enabled=tk.BooleanVar(value=True)
        self.rate_defaults={'transmission':'100','absorption':'0','reflection':'0'}
        self.rate_defaults.update({k:str(v) for k,v in old.get('common_rates',{}).items() if k in self.rate_defaults})
        self.common_rates=dict(self.rate_defaults)
        try:
            vals=[Decimal(v) for v in self.rate_defaults.values()]
            if not all(v.is_finite() and 0<=v<=100 for v in vals) or sum(vals)!=100: raise ValueError()
        except (InvalidOperation,ValueError):
            self.rate_defaults={'transmission':'100','absorption':'0','reflection':'0'}
        self.rate_defaults=derived_material_rates(self.rate_defaults['transmission'],self.rate_defaults['absorption']) or {'transmission':'100','absorption':'0','reflection':'0'}
        self.common_rates=dict(self.rate_defaults)
        ttk.Label(parent,text='グループ共通設定'+'：透過・吸収を入力、反射は自動計算').pack(anchor='w',pady=1)
        controls=ttk.Frame(parent); controls.pack(fill='x',pady=1)
        self.material_count=tk.StringVar()
        ttk.Label(controls,textvariable=self.material_count).pack(side='left',padx=8)
        self.body_result=tk.StringVar()
        ttk.Label(parent,text='実測・周波数依存なし。実際の透過・安全性は予測不可。').pack(side='bottom',anchor='w')
        ttk.Label(parent,textvariable=self.body_result,justify='left').pack(side='bottom',anchor='w',pady=1)
        outer=ttk.Frame(parent); outer.pack(fill='both',expand=True)
        self.material_frame=outer
        self.material_tree=ttk.Treeview(outer,columns=('name','t','a','r'),show='headings',selectmode='extended',height=3)
        for key,label,width in (('name','物質・部位',120),('t','透過%',48),('a','吸収%',48),('r','反射%',48)):
            self.material_tree.heading(key,text=label); self.material_tree.column(key,width=width,minwidth=35,stretch=key=='name')
        scroll=ttk.Scrollbar(outer,orient='vertical',command=self.material_tree.yview)
        scroll.pack(side='right',fill='y'); self.material_tree.pack(fill='both',expand=True)
        self.material_tree.configure(yscrollcommand=scroll.set)
        if True:
            self.material_tree.configure(show='tree' if True else 'tree headings',displaycolumns=() if True else ('t','a','r'))
            self.material_tree.heading('#0',text='物質・分類')
            self.material_tree.column('#0',width=130,minwidth=65,stretch=True)
            self.material_tree.bind('<<TreeviewOpen>>',lambda e:self.folder_open(True))
            self.material_tree.bind('<<TreeviewClose>>',lambda e:self.folder_open(False))
        editor=ttk.Frame(parent); editor.pack(fill='x',before=outer)
        self.edit_name=tk.StringVar(value='物質を選択')
        ttk.Label(editor,textvariable=self.edit_name).grid(row=0,column=0,columnspan=3,sticky='w')
        self.edit_rates={}
        for j,(k,label) in enumerate(zip(('transmission','absorption','reflection'),('透過%','吸収%','反射%'))):
            ttk.Label(editor,text=label).grid(row=1,column=j)
            v=tk.StringVar(); self.edit_rates[k]=v
            spin=ttk.Entry(editor,textvariable=v,width=12,state='readonly' if k=='reflection' else 'normal')
            spin.grid(row=2,column=j,sticky='ew'); spin.bind('<Up>',lambda e:self.navigate_material(-1)); spin.bind('<Down>',lambda e:self.navigate_material(1))
            if k=='transmission': self.transmission_entry=spin
            if k!='reflection': v.trace_add('write',self.edit_rate_changed)
        self.editing=None; self.loading_editor=False
        for j in range(3): editor.columnconfigure(j,weight=1)
        self.material_tree.bind('<<TreeviewSelect>>',self.select_material)
        self.material_rows=[]
        saved={}
        for layer in old.get('layers',[]):
            name=layer.get('material')
            if name not in materials: continue
            flags=layer.get('groups')
            enabled=any(flags.values()) if isinstance(flags,dict) else bool(layer.get('enabled',True))
            saved[name]={'enabled':enabled or saved.get(name,{}).get('enabled',False),'rates':layer.get('rates',self.rate_defaults)}
        self._body_job=None
        for v in (self.body_enabled,): v.trace_add('write',self.schedule_body)
        self.render_materials(saved)
        self.apply_body()

    def material_snapshot(self):
        return {n:{'enabled':True,'rates':dict(self.common_rates if True else self.material_data[n]['rates'] if self.index==1 else {'transmission':'100','absorption':'0','reflection':'0'})} for n in self.material_names if n in self.material_data}

    def render_materials(self,saved):
        tree=self.material_tree
        previous=self.editing
        self.editing=None
        tree.delete(*tree.get_children())
        self.material_data={n:{'enabled':True,'rates':{k:str(saved.get(n,{}).get('rates',{}).get(k,v)) for k,v in self.rate_defaults.items()}} for n in self.material_names}
        for item in self.material_data.values():
            rates=item['rates']
            item['rates']=derived_material_rates(rates['transmission'],rates['absorption']) or dict(self.rate_defaults)
        self.filter_materials()

    def filter_materials(self, query=''):
        tree=self.material_tree
        tree.delete(*tree.get_children())
        self.row_names={}
        self.folder_rows={}
        self.pending_material_rows={}
        q=query.strip().casefold()
        self.search_active=bool(q)
        visible=0
        grouped = {}
        for n in self.material_names:
            f = self.folder_map.get(n, '未分類')
            if not q or q in n.casefold() or q in f.casefold():
                grouped.setdefault(f, []).append(n)
        for f in self.folders:
            names = grouped.get(f, [])
            if not names: continue
            # Large categories start collapsed and populate only when opened.
            expanded=(bool(q) or f not in self.closed_folders) and len(names)<=500
            parent=tree.insert('', 'end',text=f+' ('+str(len(names))+')',open=expanded)
            self.folder_rows[parent]=f
            if len(names)>500:
                self.pending_material_rows[parent]=names
                tree.insert(parent,'end',text='展開して表示')
            else:
                for n in names:
                    iid=tree.insert(parent,'end',text=n,values=(n,*self.material_data[n]['rates'].values()))
                    self.row_names[iid]=n
            visible+=len(names)
        self.select_material()
        self.material_count.set(f'{visible}/{len(self.material_names)}項目・仮想計算')

    def select_material(self,event=None):
        sel=self.material_tree.selection(); self.editing=self.row_names.get(sel[0]) if sel else None
        self.loading_editor=True
        try:
            self.edit_name.set('グループ共通係数' if True else self.editing or '物質を選択')
            for k,v in self.edit_rates.items(): v.set(self.common_rates[k] if True else self.material_data[self.editing]['rates'][k] if self.editing else '')
        finally: self.loading_editor=False

    def edit_rate_changed(self,*args):
        if self.loading_editor or (False and not self.editing): return
        try:
            full_transmission = Decimal(self.edit_rates['transmission'].get()) == 100
        except (InvalidOperation, ValueError):
            full_transmission = False
        if full_transmission and self.edit_rates['absorption'].get() != '0':
            self.loading_editor = True
            try:
                self.edit_rates['absorption'].set('0')
            finally:
                self.loading_editor = False
        rates=derived_material_rates(self.edit_rates['transmission'].get(),self.edit_rates['absorption'].get())
        if rates is None:
            self.edit_rates['reflection'].set('入力確認')
            return
        self.edit_rates['reflection'].set(rates['reflection'])
        if True:
            self.common_rates=rates
            self.schedule_body()
            return
        self.material_data[self.editing]['rates']=rates
        sel=self.material_tree.selection()
        if sel and self.row_names.get(sel[0])==self.editing: self.material_tree.item(sel[0],values=(self.editing,*rates.values()))
        self.schedule_body()

    def visible_rows(self):
        tree=self.material_tree
        rows=[]
        for iid in tree.get_children():
            rows.append(iid)
            if tree.item(iid,'open'): rows.extend(tree.get_children(iid))
        return rows

    def selected_folder(self):
        sel=self.material_tree.selection()
        if not sel: return None
        return self.folder_rows.get(sel[0]) or self.folder_map.get(self.row_names.get(sel[0]))

    def folder_open(self,opened):
        tree=self.material_tree
        parent=tree.focus()
        if opened and parent in self.pending_material_rows:
            names=self.pending_material_rows.pop(parent)
            tree.delete(*tree.get_children(parent))
            for n in names:
                iid=tree.insert(parent,'end',text=n,values=(n,*self.material_data[n]['rates'].values()))
                self.row_names[iid]=n
        if getattr(self,'search_active',False): return
        f=self.folder_rows.get(self.material_tree.focus())
        if f:
            if opened: self.closed_folders.discard(f)
            else: self.closed_folders.add(f)
            self.schedule_body()

    def folder_refresh(self):
        self.render_materials(self.material_snapshot()); self.schedule_body()

    def folder_add(self):
        from tkinter import simpledialog
        f=(simpledialog.askstring('分類追加','分類名',parent=self) or '').strip()
        if f and f not in self.folders:
            self.folders.append(f); self.folder_refresh()

    def folder_rename(self):
        from tkinter import simpledialog
        old=self.selected_folder()
        if not old or old=='未分類': return
        f=(simpledialog.askstring('名前変更','分類名',initialvalue=old,parent=self) or '').strip()
        if not f or f in self.folders: return
        self.folders[self.folders.index(old)]=f
        self.folder_map={n:f if v==old else v for n,v in self.folder_map.items()}
        if old in self.closed_folders: self.closed_folders.remove(old); self.closed_folders.add(f)
        self.folder_refresh()

    def folder_delete(self):
        f=self.selected_folder()
        if not f or f=='未分類': return
        if not messagebox.askyesno('分類削除',f'「{f}」を削除し、物質を未分類へ戻しますか？',parent=self): return
        self.folders.remove(f); self.closed_folders.discard(f)
        self.folder_map={n:'未分類' if v==f else v for n,v in self.folder_map.items()}; self.folder_refresh()

    def selected_names(self):
        selected=set(self.material_tree.selection())
        folders={self.folder_rows[i] for i in selected if i in self.folder_rows}
        names={self.row_names[i] for i in selected if i in self.row_names}
        return [n for n in self.material_names if n in names or self.folder_map.get(n) in folders] if True else [n for n in self.material_names if n in names]

    def restore_names(self,names):
        tree=self.material_tree
        ids=[i for i,n in self.row_names.items() if n in names]
        if ids:
            tree.selection_set(ids); tree.focus(ids[0]); tree.see(ids[0])
        self.select_material()

    def refresh_folder_choices(self):
        self.folder_move_combo.configure(values=tuple(self.folders))

    def folder_move(self,event=None):
        dest=self.folder_move_choice.get()
        self.folder_move_choice.set('分類移動')
        names=self.selected_names()
        if not names or dest not in self.folders: return
        for name in names: self.folder_map[name]=dest
        self.closed_folders.discard(dest)
        self.folder_refresh()
        self.restore_names(names)
        self.material_tree.focus_set()

    def drag_start(self,e):
        tree=self.material_tree; iid=tree.identify_row(e.y)
        self.drag_info=None
        if not iid or e.state & 5 or 'indicator' in tree.identify_element(e.x,e.y): return
        ids=list(tree.selection()) if iid in tree.selection() else [iid]
        self.drag_info=(e.x,e.y,ids,False)
        if iid in tree.selection() and len(ids)>1:
            tree.focus(iid); tree.focus_set(); return 'break'

    def drag_motion(self,e):
        if not getattr(self,'drag_info',None): return
        x,y,ids,active=self.drag_info
        if abs(e.y-y)+abs(e.x-x)>6: active=True
        self.drag_info=(x,y,ids,active)
        if active:
            tree=self.material_tree
            if e.y<12: tree.yview_scroll(-1,'units')
            elif e.y>tree.winfo_height()-12: tree.yview_scroll(1,'units')
            return 'break'

    def drag_end(self,e):
        info=getattr(self,'drag_info',None); self.drag_info=None
        if not info: return
        tree=self.material_tree; target=tree.identify_row(e.y)
        if not info[3]:
            if target and len(info[2])>1: tree.selection_set(target)
            return
        ids=info[2]
        if not target or target in ids: return 'break'
        box=tree.bbox(target); after=bool(box and e.y>box[1]+box[3]/2)
        if True and all(i in self.folder_rows for i in ids):
            dest=self.folder_rows.get(target)
            if not dest: return 'break'
            names=[f for f in self.folders if f in {self.folder_rows[i] for i in ids}]
            rest=[f for f in self.folders if f not in names]; pos=rest.index(dest)+int(after)
            self.folders[:]=rest[:pos]+names+rest[pos:]; self.folder_refresh()
            tree.selection_set([i for i,f in self.folder_rows.items() if f in names]); return 'break'
        if any(i not in self.row_names for i in ids): return 'break'
        names=[n for n in self.material_names if n in {self.row_names[i] for i in ids}]
        rest=[n for n in self.material_names if n not in names]
        dest=self.row_names.get(target)
        if dest in rest: pos=rest.index(dest)+int(after)
        elif target in self.folder_rows: pos=len(rest)
        else: return 'break'
        if True:
            f=self.folder_rows.get(target) or self.folder_map[dest]
            for n in names: self.folder_map[n]=f
            self.closed_folders.discard(f)
        saved=self.material_snapshot(); self.material_names[:]=rest[:pos]+names+rest[pos:]
        self.render_materials(saved); self.restore_names(names); self.schedule_body(); return 'break'

    def navigate_material(self,delta):
        tree=self.material_tree
        rows=self.visible_rows()
        if rows:
            sel=tree.selection()
            i=rows.index(sel[0]) if sel and sel[0] in rows else (-1 if delta>0 else len(rows))
            iid=rows[max(0,min(len(rows)-1,i+delta))]
            tree.selection_set(iid); tree.focus(iid); tree.see(iid); tree.focus_set()
            self.select_material()
            if self.index==1:
                self.transmission_entry.focus_set()
                self.transmission_entry.selection_range(0, 'end')
                self.transmission_entry.icursor('end')
        return 'break'

    def move_selected(self,target):
        if target==self.index: return
        names=self.selected_names()
        if len(names)>1 and not messagebox.askyesno('一括移動',f'{len(names)}項目をG{target+1}へ移動しますか？',parent=self): return
        for n in names: self.owner.transfer_material(self.index,n,target,tk.StringVar(value=f'G{self.index+1}'))

    def sort_materials(self):
        saved=self.material_snapshot(); mode=self.material_sort.get()
        if mode=='名前順': self.material_names.sort(key=str.casefold)
        elif mode=='登録順': self.material_names[:]=self.material_registration
        else:
            key={'透過率':'transmission','吸収率':'absorption','反射率':'reflection'}[mode.split()[0]]
            def rate(n):
                try:
                    v=Decimal(saved[n]['rates'][key])
                    if v.is_finite() and 0<=v<=100: return (0,-v if '高い' in mode else v)
                except (InvalidOperation,ValueError): pass
                return (1,Decimal(0))
            self.material_names.sort(key=rate)
        self.render_materials(saved); self.schedule_body()

    def reorder_selected(self,delta):
        tree=self.material_tree
        selected=set(tree.selection())
        if not selected: return
        parents={tree.parent(i) for i in selected}
        for parent in parents:
            rows=list(tree.get_children(parent))
            indexes=range(1,len(rows)) if delta<0 else range(len(rows)-2,-1,-1)
            for i in indexes:
                j=i+delta
                if rows[i] in selected and rows[j] not in selected:
                    rows[i],rows[j]=rows[j],rows[i]
            for j,iid in enumerate(rows): tree.move(iid,parent,j)
        if True:
            ordered_folders=[self.folder_rows[i] for i in tree.get_children()]
            visible_folders=set(ordered_folders)
            reordered_folders=iter(ordered_folders)
            self.folders[:]=[next(reordered_folders) if f in visible_folders else f for f in self.folders]
            ordered=[self.row_names[i] for f in tree.get_children() for i in tree.get_children(f) if i in self.row_names]
            visible=set(ordered)
            # Keep filtered-out materials in their original slots.
            reordered=iter(ordered)
            self.material_names[:]=[next(reordered) if n in visible else n for n in self.material_names]
        else:
            self.material_names[:]=[self.row_names[i] for i in tree.get_children()]
        focus=tree.focus()
        if focus in selected: tree.see(focus)
        tree.focus_set()
        self.schedule_body()

    def move_materials(self):
        dialog=tk.Toplevel(self); dialog.title('手動並べ替え'); dialog.geometry('480x600'); dialog.transient(self.winfo_toplevel())
        names=list(self.material_names)
        ttk.Label(dialog,text='物質を選択して上下に移動（複数選択可）').pack(pady=8)
        frame=ttk.Frame(dialog); frame.pack(fill='both',expand=True,padx=10)
        lb=tk.Listbox(frame,selectmode='extended',exportselection=False)
        bar=ttk.Scrollbar(frame,command=lb.yview); bar.pack(side='right',fill='y'); lb.pack(side='left',fill='both',expand=True); lb.configure(yscrollcommand=bar.set)
        for n in names: lb.insert('end',n)
        def move(delta):
            selected=set(lb.curselection())
            for i in sorted(selected,reverse=delta>0):
                j=i+delta
                if 0<=j<len(names) and j not in selected:
                    names[i],names[j]=names[j],names[i]; selected.remove(i); selected.add(j)
            lb.delete(0,'end')
            for n in names: lb.insert('end',n)
            for i in selected: lb.selection_set(i)
            if selected: lb.see(min(selected))
            return 'break'
        lb.bind('<Alt-Up>',lambda e:move(-1)); lb.bind('<Alt-Down>',lambda e:move(1))
        buttons=ttk.Frame(dialog); buttons.pack(fill='x',pady=8)
        ttk.Button(buttons,text='↑ 上へ',command=lambda:move(-1)).pack(side='left',padx=4)
        ttk.Button(buttons,text='↓ 下へ',command=lambda:move(1)).pack(side='left',padx=4)
        def commit():
            saved=self.material_snapshot(); self.material_names[:]=names
            self.render_materials(saved); self.schedule_body(); dialog.destroy()
        ttk.Button(buttons,text='確定',command=commit).pack(side='right',padx=4)
        ttk.Button(buttons,text='取消',command=dialog.destroy).pack(side='right',padx=4)
        dialog.grab_set(); lb.focus_set()

    def step_material_rate(self,var,delta):
        try:
            value=Decimal(var.get())
            if not value.is_finite(): return 'break'
            value=max(Decimal(0),min(Decimal(100),value+delta))
            var.set(format(value,'f'))
        except (InvalidOperation,ValueError):
            pass
        return 'break'

    def add_material(self):
        name=self.new_material.get().strip()
        if not name: return
        for panel in self.owner.material_panels:
            if name not in panel.material_names:
                continue
            for iid, registered in panel.row_names.items():
                if registered == name:
                    tree = panel.material_tree
                    tree.selection_set(iid)
                    tree.focus(iid)
                    tree.see(iid)
                    panel.select_material()
                    self.new_material.set('')
                    tree.focus_set()
                    return
            return
        saved=self.material_snapshot(); self.material_names.append(name); self.material_registration.append(name)
        self.render_materials(saved); self.new_material.set('')
        self.schedule_body()

    def rename_material(self,event=None):
        from tkinter import simpledialog
        tree=self.material_tree
        selected=tree.selection()
        if len(selected)!=1 or selected[0] not in self.row_names:
            messagebox.showinfo('物質名変更','物質を1件選択してください。',parent=self)
            return 'break'
        old=self.row_names[selected[0]]
        value=simpledialog.askstring('物質名変更','新しい物質名',initialvalue=old,parent=self)
        if value is None: return 'break'
        new=value.strip()
        if not new or new==old: return 'break'
        if any(new in p.material_names for p in self.owner.material_panels):
            messagebox.showwarning('物質名変更','同じ名前の物質が登録されています。',parent=self)
            return 'break'
        saved=self.material_snapshot()
        saved[new]=saved.pop(old)
        self.material_names[:]=[new if n==old else n for n in self.material_names]
        self.material_registration[:]=[new if n==old else n for n in self.material_registration]
        if old in self.folder_map: self.folder_map[new]=self.folder_map.pop(old)
        self.editing=new
        self.render_materials(saved)
        self.restore_names([new])
        if self._body_job is not None:
            self.after_cancel(self._body_job); self._body_job=None
        self.apply_body()
        tree.focus_set()
        return 'break'

    def delete_material(self):
        tree=self.material_tree
        selected={self.row_names[i] for i in tree.selection() if i in self.row_names}
        selected.intersection_update(self.material_names)
        if not selected: return
        prompt=f'「{next(iter(selected))}」を削除しますか？' if len(selected)==1 else f'G{self.index+1}の選択した{len(selected)}項目を削除しますか？'
        if not messagebox.askyesno('物質削除',prompt,parent=self): return
        rows=self.visible_rows()
        pos=min((i for i,iid in enumerate(rows) if self.row_names.get(iid) in selected),default=0)
        saved=self.material_snapshot()
        self.material_names[:]=[n for n in self.material_names if n not in selected]
        self.material_registration[:]=[n for n in self.material_registration if n not in selected]
        for n in selected: self.folder_map.pop(n,None)
        self.editing=None
        self.render_materials({n:v for n,v in saved.items() if n not in selected})
        rows=self.visible_rows()
        if rows:
            iid=rows[min(pos,len(rows)-1)]
            tree.selection_set(iid); tree.focus(iid); tree.see(iid)
        self.select_material(); tree.focus_set()
        if self._body_job is not None: self.after_cancel(self._body_job); self._body_job=None
        self.apply_body()

    def bulk_delete_materials(self):
        names=list(self.material_names)
        if not names: return
        dialog=tk.Toplevel(self)
        dialog.title(f'G{self.index+1} 一括削除')
        dialog.geometry('400x520')
        dialog.transient(self.winfo_toplevel())
        ttk.Label(dialog,text='削除する物質を選択（クリックで選択・解除）').pack(pady=8)
        frame=ttk.Frame(dialog); frame.pack(fill='both',expand=True,padx=10)
        lb=tk.Listbox(frame,selectmode='multiple',exportselection=False)
        bar=ttk.Scrollbar(frame,command=lb.yview)
        bar.pack(side='right',fill='y'); lb.pack(side='left',fill='both',expand=True)
        lb.configure(yscrollcommand=bar.set)
        for name in names: lb.insert('end',name)
        buttons=ttk.Frame(dialog); buttons.pack(fill='x',padx=10,pady=8)
        ttk.Button(buttons,text='全選択',command=lambda:lb.selection_set(0,'end')).pack(side='left')
        ttk.Button(buttons,text='全解除',command=lambda:lb.selection_clear(0,'end')).pack(side='left')
        def commit():
            selected={names[i] for i in lb.curselection()} & set(self.material_names)
            if not selected: return
            if not messagebox.askyesno('一括削除',f'G{self.index+1}の{len(selected)}項目を削除しますか？',parent=dialog): return
            saved=self.material_snapshot()
            pos=min(i for i,n in enumerate(self.material_names) if n in selected)
            self.material_names[:]=[n for n in self.material_names if n not in selected]
            self.material_registration[:]=[n for n in self.material_registration if n not in selected]
            self.editing=None
            self.render_materials({n:v for n,v in saved.items() if n not in selected})
            rows=self.visible_rows()
            if rows:
                iid=rows[min(pos,len(rows)-1)]
                self.material_tree.selection_set(iid); self.material_tree.focus(iid); self.material_tree.see(iid)
            self.select_material()
            if self._body_job is not None:
                self.after_cancel(self._body_job); self._body_job=None
            self.apply_body()
            dialog.destroy(); self.material_tree.focus_set()
        ttk.Button(buttons,text='取消',command=dialog.destroy).pack(side='right')
        ttk.Button(buttons,text='削除',command=commit).pack(side='right')
        dialog.grab_set(); lb.focus_set()

    def set_material_checks(self, enabled, rows=None):
        for name,v,rates in (self.material_rows if rows is None else rows): v.set(enabled)

    def schedule_body(self,*args):
        if self._body_job is not None: self.after_cancel(self._body_job)
        self._body_job=self.after(400,self.apply_body)

    def apply_body(self):
        self._body_job=None
        try:
            names=[name for name in self.material_names if name in self.material_data]
            self.body_settings={'enabled':True,'layers':[],'materials':list(self.material_names),'registration_order':list(self.material_registration),'model':'individual_rates','organ_expansion_v1':True,'common_rates':dict(self.common_rates) if True else {}}
            if True: self.body_settings.update(folders=self.folders,folder_map=self.folder_map,closed_folders=list(self.closed_folders))
            self.persist()
            invalid=[]; t=1.; a=r=0.; count=0
            # All material_snapshot entries use the same group coefficients.
            if names:
                try:
                    vals=[Decimal(self.common_rates[k]) for k in ('transmission','absorption','reflection')]
                    if not all(v.is_finite() and 0<=v<=100 for v in vals) or sum(vals)!=100: raise ValueError()
                except (InvalidOperation,ValueError):
                    invalid=names
                else:
                    count=len(names)
                    if count:
                        lt,la,lr=(float(v)/100 for v in vals)
                        t=lt**count
                        loss=la+lr
                        if loss:
                            import math
                            removed=1.0 if lt==0 else -math.expm1(count*math.log(lt))
                            a=removed*la/loss
                            r=removed*lr/loss
            if invalid:
                self.body_result.set('係数を確認（各0〜100%、合計100%）：'+ '、'.join(invalid[:5])+ (f' ほか{len(invalid)-5}件' if len(invalid)>5 else '')); return
            self.body_result.set(f'仮想合計（{count}件・一覧順）: 透過 {100*t:.5g}% / 吸収 {100*a:.5g}% / 反射 {100*r:.5g}%' if self.body_enabled.get() else '無効')
        except (ValueError,TypeError,OSError,OverflowError): self.body_result.set('設定または保存を確認してください')


class DualApp(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title('XWAV｜周波数登録 試験版（仮想）')
        screen_width = self.winfo_screenwidth()
        self.geometry(f'{max(480,screen_width//2-20)}x{max(500,self.winfo_screenheight()-100)}+{screen_width//2}+0')
        self.minsize(480,500)
        self.groups=[]
        self.path=DATA / 'em_material_world_catalog_materials_v3.json'
        old_path=DATA / 'em_material_world_catalog_search_v2.json'
        if not old_path.exists(): old_path=DATA / 'em_material_world_catalog.json'
        if not old_path.exists(): old_path=DATA / 'em_material_three_override.json'
        if not old_path.exists(): old_path=DATA / 'em_material_six_mixed_rates.json'
        if not old_path.exists(): old_path=DATA / 'em_material_four_mixed_rates.json'
        if not old_path.exists(): old_path=DATA / 'em_material_three_mixed_rates.json'
        if not old_path.exists(): old_path=DATA / 'em_material_three_independent_groups.json'
        if not old_path.exists(): old_path=DATA / 'em_single_material_fixed_bands.json'
        if not old_path.exists(): old_path=DATA / 'em_single_material_waiting.json'
        prior=DATA / 'em_harmonic_trial_basic34_waiting.json'
        original=DATA / 'em_dual_group_waiting.json'
        first_trial=not self.path.exists() and not old_path.exists() and not prior.exists()
        try:
            previous=DATA / 'em_harmonic_trial_waiting.json'
            source=(previous if previous.exists() else original) if first_trial else (self.path if self.path.exists() else old_path if old_path.exists() else prior)
            data=json.loads(source.read_text(encoding='utf-8'))
        except (OSError,ValueError):
            data={'groups':[load_state(), {'version':1,'active':[],'band_signs':{}}]}
        if first_trial:
            data['band_parts']={b[1]:1 for b in BASE_PARENTS}
            data['parent_splits']={}
            data['split_history']={}
            for state in data['groups']:
                state['active']=[]
                state['band_signs']={}
                state['frequency_step_hz']='1'
            PARENT_SPLITS.clear()
        self.continuous_var = tk.BooleanVar(value=bool(data.get('continuous',False)))
        self.special_wave_vars = {n:tk.BooleanVar(value=n in data.get('special_waves',['波形指定なし'])) for n in ('波形指定なし','正弦波')}
        self.sound_modes_saved = data.get("sound_modes", [])
        self.sound_mode_vars = {}
        self.body_settings = dict(data.get('body_settings', {}))
        if not self.body_settings.get('world_catalog_v2'): self.body_settings = {}
        self.band_memos = dict(data.get('band_memos', {}))
        self.split_history = dict(data.get('split_history', {}))
        states=data['groups']
        states=states[:1] or [{'version':1,'active':[],'band_signs':{}}]
        states[0].update(angle_enabled=False,angle_step_degrees='1',spatial_settings={'enabled':False})
        # Preserve any registered sub-band by promoting it to its basic band.
        def base_name(name):
            return re.sub(r' \[\d+/\d+\]$', '', name).split(' / ')[0]
        states[0]['active']=list({base_name(x) for x in states[0].get('active',[])})
        states[0]['band_signs']={base_name(k):v for k,v in states[0].get('band_signs',{}).items()}
        old_ultrasound = ["音波：超音波（20kHz超〜1MHz未満）","音波：高周波超音波（1MHz〜1GHz未満）","音波：極超音波（1GHz〜1THz未満）","音波：テラヘルツ音響波（1〜10THz）","音波：高周波フォノン（THz帯・仮想）","音波：極超音波（1GHz以上）"]
        new_ultrasound = '音波：超音波（20kHz超・上限なし）'
        active=states[0]['active']
        if any(n in active for n in old_ultrasound):
            states[0]['active']=list(dict.fromkeys([n for n in active if n not in old_ultrasound]+[new_ultrasound]))
        signs=states[0]['band_signs']
        previous=[signs.pop(n) for n in old_ultrasound if n in signs]
        if previous: signs.setdefault(new_ultrasound,previous[0] if len(set(previous))==1 else '両方')
        notes=[v for k,v in self.band_memos.items() if v and any(n in k for n in old_ultrasound)]
        if notes: self.band_memos.setdefault(self.memo_key(SOUND_BANDS[-1]),' / '.join(dict.fromkeys(notes)))
        PARENT_SPLITS.clear(); rebuild_parents()
        parts={b[1]:1 for b in BASE_PARENTS}
        self.parts=dict(parts); self.split_history={}
        self._dirty_groups=set()
        tabs=ttk.Notebook(self); tabs.pack(fill='both',expand=True,padx=3,pady=3)
        frequency_tab=ttk.Frame(tabs); body_tab=ttk.Frame(tabs,padding=8)
        tabs.add(frequency_tab,text='周波数・波形設定'); tabs.add(body_tab,text='透過設定')
        top=ttk.Frame(frequency_tab,padding=3); top.pack(fill='x')
        self.common_bit_frame=ttk.LabelFrame(top,text='bit指数',padding=2); self.common_bit_frame.pack(fill='x')
        main=ttk.Panedwindow(frequency_tab,orient='horizontal'); main.pack(fill='both',expand=True)
        shared=ttk.Frame(main,padding=2); main.add(shared,weight=2)
        side=ttk.Frame(main,padding=2); main.add(side,weight=3)
        detail=ttk.Frame(side); self.detail=detail
        wave_frame=ttk.LabelFrame(side,text='特殊波形設定',padding=2)
        wave_frame.pack(side='top',fill='x')
        detail.pack(fill='both',expand=True)
        panels=ttk.Frame(detail); panels.pack(fill='both',expand=True)
        for i,state in enumerate(states[:1],1):
            state['band_parts']=dict(parts)
            panel=App(panels,i,state,self); self.groups.append(panel); panel.grid(row=0,column=i-1,sticky='nsew'); panels.columnconfigure(i-1,weight=1,uniform='groups')
        panels.rowconfigure(0,weight=1)
        step_options=ttk.Frame(wave_frame); step_options.pack(fill='x')
        for label,value in [('1Hz刻み（標準）',False),('完全連続（Δf→0）',True)]:
            ttk.Radiobutton(step_options,text=label,variable=self.continuous_var,value=value,command=self.special_wave_changed).pack(side='left')
        special=ttk.Frame(wave_frame); special.pack(fill='x')
        for n,v in self.special_wave_vars.items():
            ttk.Checkbutton(special,text=n,variable=v,command=self.special_wave_changed).pack(side='left',padx=3)
        ttk.Label(wave_frame,text='波形指定なし：変動形状を限定しない仮想登録。\n電磁波の例：太陽光・熱放射・電磁ノイズ\n音波の例：風・雨・流水・環境音',justify='left').pack(anchor='w')
        bar=ttk.Frame(shared); bar.pack(fill='x',pady=(0,4))
        connection=ttk.Frame(top); connection.pack(fill='x')
        ttk.Button(connection,text='スマホ接続開始・URL',command=self.start_phone).pack(side='left',padx=3)
        ttk.Button(connection,text='外部接続開始・URL',command=self.start_external_phone).pack(side='left',padx=3)
        ttk.Button(connection,text='接続停止',command=self.stop_phone).pack(side='left',padx=3)
        self.part_name_var=tk.StringVar(value=ORIGINAL_BANDS[1][1])
        for g in self.groups:
            ttk.Button(bar,text='全登録',command=lambda g=g:g.register_group(None)).pack(side='left',padx=3)
            ttk.Button(bar,text='全解除',command=g.clear_all).pack(side='left',padx=3)
        self.filter_var=tk.StringVar(value='すべて')
        self.summary_var=tk.StringVar(); ttk.Label(shared,textvariable=self.summary_var).pack(anchor='w',pady=1)
        ttk.Label(shared,text='1Hz基本波・仮想登録（重複含む）').pack(anchor='w')
        ttk.Label(shared,text='↑↓ 移動 / ←→・Space 登録解除').pack(anchor='w')
        left=ttk.LabelFrame(shared,text='基本帯域｜メモはF2',padding=4)
        left.pack(fill='both',expand=True)
        em=ttk.LabelFrame(left,text='電磁波',padding=2)
        em.pack(fill='both',expand=True)
        sound=ttk.LabelFrame(left,text='音波',padding=2)
        sound.pack(fill='both',expand=True)
        other=ttk.LabelFrame(left,text='その他の波（仮想）',padding=2)
        other.pack(fill='both',expand=True)
        self.shared_other=self.make_shared_table(other,True)
        self.shared_other.configure(height=5)
        self.shared_parent=self.make_shared_table(em,True)
        self.shared_sound=self.make_shared_table(sound,True)
        self.shared_sound.configure(height=7)
        self.shared_parent.configure(height=10)
        hidden=ttk.Frame(self)
        self.shared_bands=self.make_shared_table(hidden,False)
        self.rebuild_shared()
        self.build_body_panel(body_tab)
        self.linked_rates_label=tk.StringVar()
        ttk.Label(top,textvariable=self.linked_rates_label,wraplength=480).pack(fill='x')
        self.refresh_linked_rates()
        def initial_band_layout():
            self.shared_parent.focus_set()
        self.after(100,initial_band_layout)
        self.protocol('WM_DELETE_WINDOW',self.close)
        for g in self.groups: g.save()

    def build_body_panel(self, parent):
        old=self.body_settings
        catalogs = [{"全筋肉":["筋肉","骨格筋","平滑筋","心筋","前頭筋","後頭筋","眼輪筋","口輪筋","頬筋","大頬骨筋","小頬骨筋","咬筋","側頭筋","内側翼突筋","外側翼突筋","胸鎖乳突筋","斜角筋","広頸筋","僧帽筋","広背筋","大菱形筋","小菱形筋","肩甲挙筋","大胸筋","小胸筋","前鋸筋","鎖骨下筋","三角筋","棘上筋","棘下筋","小円筋","大円筋","肩甲下筋","上腕二頭筋","上腕三頭筋","上腕筋","烏口腕筋","腕橈骨筋","円回内筋","方形回内筋","回外筋","橈側手根屈筋","尺側手根屈筋","長掌筋","浅指屈筋","深指屈筋","長母指屈筋","総指伸筋","示指伸筋","小指伸筋","長橈側手根伸筋","短橈側手根伸筋","尺側手根伸筋","長母指伸筋","短母指伸筋","長母指外転筋","短母指外転筋","短母指屈筋","母指対立筋","母指内転筋","小指外転筋","小指対立筋","短小指屈筋","虫様筋","背側骨間筋","掌側骨間筋","横隔膜","外肋間筋","内肋間筋","最内肋間筋","腹直筋","外腹斜筋","内腹斜筋","腹横筋","腰方形筋","脊柱起立筋","腸肋筋","最長筋","棘筋","多裂筋","回旋筋","半棘筋","頭板状筋","頸板状筋","大腰筋","小腰筋","腸骨筋","大殿筋","中殿筋","小殿筋","梨状筋","内閉鎖筋","外閉鎖筋","上双子筋","下双子筋","大腿方形筋","大腿筋膜張筋","縫工筋","大腿直筋","外側広筋","内側広筋","中間広筋","大腿二頭筋","半腱様筋","半膜様筋","長内転筋","短内転筋","大内転筋","薄筋","恥骨筋","前脛骨筋","後脛骨筋","長腓骨筋","短腓骨筋","第三腓骨筋","腓腹筋","ヒラメ筋","足底筋","膝窩筋","長趾屈筋","長母趾屈筋","長趾伸筋","長母趾伸筋","短趾伸筋","短母趾伸筋","短趾屈筋","短母趾屈筋","母趾外転筋","母趾内転筋","足底方形筋","足底骨間筋","肛門挙筋","尾骨筋","外肛門括約筋","外尿道括約筋","上直筋","下直筋","内直筋","外直筋","上斜筋","下斜筋","上眼瞼挙筋","オトガイ舌筋","茎突舌筋","舌骨舌筋","顎舌骨筋","顎二腹筋","茎突舌骨筋","オトガイ舌骨筋","胸骨舌骨筋","肩甲舌骨筋","胸骨甲状筋","甲状舌骨筋"],"全骨":["骨","頭蓋骨","前頭骨","頭頂骨","側頭骨","後頭骨","蝶形骨","篩骨","鼻骨","涙骨","頬骨","上顎骨","下顎骨","口蓋骨","鋤骨","下鼻甲介","舌骨","ツチ骨","キヌタ骨","アブミ骨","頸椎","環椎","軸椎","胸椎","腰椎","仙骨","尾骨","胸骨","肋骨","鎖骨","肩甲骨","上腕骨","橈骨","尺骨","舟状骨","月状骨","三角骨","豆状骨","大菱形骨","小菱形骨","有頭骨","有鉤骨","中手骨","手指基節骨","手指中節骨","手指末節骨","寛骨","腸骨","坐骨","恥骨","大腿骨","膝蓋骨","脛骨","腓骨","距骨","踵骨","足舟状骨","立方骨","内側楔状骨","中間楔状骨","外側楔状骨","中足骨","足趾基節骨","足趾中節骨","足趾末節骨","種子骨","第1頸椎","第2頸椎","第3頸椎","第4頸椎","第5頸椎","第6頸椎","第7頸椎","第1胸椎","第2胸椎","第3胸椎","第4胸椎","第5胸椎","第6胸椎","第7胸椎","第8胸椎","第9胸椎","第10胸椎","第11胸椎","第12胸椎","第1腰椎","第2腰椎","第3腰椎","第4腰椎","第5腰椎","第1肋骨","第2肋骨","第3肋骨","第4肋骨","第5肋骨","第6肋骨","第7肋骨","第8肋骨","第9肋骨","第10肋骨","第11肋骨","第12肋骨","第1中手骨","第2中手骨","第3中手骨","第4中手骨","第5中手骨","第1中足骨","第2中足骨","第3中足骨","第4中足骨","第5中足骨"],"全靭帯":["靭帯","前十字靭帯","後十字靭帯","内側側副靭帯","外側側副靭帯","膝蓋靭帯","前距腓靭帯","後距腓靭帯","踵腓靭帯","三角靭帯","前脛腓靭帯","後脛腓靭帯","足底踵舟靭帯","長足底靭帯","短足底靭帯","腸骨大腿靭帯","恥骨大腿靭帯","坐骨大腿靭帯","大腿骨頭靭帯","仙結節靭帯","仙棘靭帯","腸腰靭帯","前仙腸靭帯","後仙腸靭帯","骨間仙腸靭帯","前縦靭帯","後縦靭帯","黄色靭帯","棘上靭帯","棘間靭帯","横突間靭帯","項靭帯","翼状靭帯","環椎横靭帯","歯尖靭帯","烏口肩峰靭帯","烏口鎖骨靭帯","円錐靭帯","菱形靭帯","肩鎖靭帯","烏口上腕靭帯","関節上腕靭帯","橈骨輪状靭帯","尺側側副靭帯","橈側側副靭帯","手根間靭帯","掌側橈骨手根靭帯","背側橈骨手根靭帯","横手根靭帯","胸鎖靭帯","肋鎖靭帯","肋骨頭放射状靭帯","肋横突靭帯"],"全内臓":["内臓","心臓","肺","胃","肝臓","腎臓","小腸","大腸","膀胱","食道","十二指腸","空腸","回腸","盲腸","虫垂","結腸","上行結腸","横行結腸","下行結腸","S状結腸","直腸","肛門","胆嚢","膵臓","胆管","咽頭","喉頭","気管","気管支","細気管支","肺胞","腎盂","尿管","尿道","下垂体","松果体","甲状腺","副甲状腺","副腎","脾臓","胸腺","扁桃","リンパ節","精巣","精巣上体","精管","精嚢","前立腺","尿道球腺","卵巣","卵管","子宮","子宮頸部","膣","膵管","総胆管","腎皮質","腎髄質","子宮内膜","脳","大脳","小脳","脳幹","視床","視床下部","延髄","橋","中脳","脊髄"],"全組織":["組織","上皮組織","単層扁平上皮","単層立方上皮","単層円柱上皮","多列上皮","重層扁平上皮","移行上皮","腺上皮","結合組織","疎性結合組織","密性結合組織","細網組織","脂肪組織","白色脂肪組織","褐色脂肪組織","骨組織","緻密骨","海綿骨","骨膜","骨髄","赤色骨髄","黄色骨髄","筋組織","神経組織","脂肪","筋膜","関節包","滑膜","粘膜","漿膜","腹膜","胸膜","心膜","腸間膜","髄膜","硬膜","くも膜","軟膜"],"全血球":["赤血球","白血球","血小板","網赤血球","顆粒球","好中球","好酸球","好塩基球","リンパ球","単球","T細胞","B細胞","NK細胞","ヘルパーT細胞","細胞傷害性T細胞","制御性T細胞","記憶T細胞","記憶B細胞"],"全人体細胞":["細胞","造血幹細胞","間葉系幹細胞","神経幹細胞","上皮幹細胞","神経細胞","星状膠細胞","希突起膠細胞","ミクログリア","シュワン細胞","上衣細胞","脂肪細胞","白色脂肪細胞","褐色脂肪細胞","骨細胞","骨芽細胞","破骨細胞","軟骨細胞","線維芽細胞","筋線維","筋衛星細胞","心筋細胞","平滑筋細胞","血管内皮細胞","周皮細胞","上皮細胞","角化細胞","メラノサイト","ランゲルハンス細胞","メルケル細胞","マクロファージ","樹状細胞","肥満細胞","形質細胞","巨核球","肝細胞","クッパー細胞","肝星細胞","胆管上皮細胞","膵腺房細胞","膵島α細胞","膵島β細胞","膵島δ細胞","胃壁細胞","胃主細胞","杯細胞","パネート細胞","腸管吸収上皮細胞","腸内分泌細胞","M細胞","肺胞I型細胞","肺胞II型細胞","肺胞マクロファージ","線毛上皮細胞","クラブ細胞","足細胞","メサンギウム細胞","尿細管上皮細胞","甲状腺濾胞細胞","傍濾胞細胞","副甲状腺主細胞","クロム親和性細胞","精子","卵母細胞","セルトリ細胞","ライディッヒ細胞","顆粒膜細胞","莢膜細胞","桿体細胞","錐体細胞","網膜色素上皮細胞","有毛細胞","嗅細胞","味細胞","乳腺上皮細胞"],"全細胞小器官":["核","核小体","ミトコンドリア","リボソーム","粗面小胞体","滑面小胞体","小胞体","ゴルジ体","リソソーム","ペルオキシソーム","エンドソーム","初期エンドソーム","後期エンドソーム","中心体","中心小体","分泌小胞","輸送小胞","オートファゴソーム","プロテアソーム","メラノソーム","脂肪滴"],"全細胞構造":["細胞膜","細胞質","細胞質基質","細胞骨格","微小管","アクチンフィラメント","中間径フィラメント","核膜","核膜孔","核ラミナ","核質","クロマチン","染色体","テロメア","セントロメア","ミトコンドリア外膜","ミトコンドリア内膜","クリステ","ミトコンドリア基質","微絨毛","線毛","鞭毛","基底小体","密着結合","接着結合","デスモソーム","ヘミデスモソーム","ギャップ結合"],"全体液":["体液","血液","血漿","血清","リンパ液","組織液","細胞内液","細胞外液","脳脊髄液","滑液","唾液","涙液","汗","胃液","腸液","膵液","胆汁","尿","房水","硝子体液","内リンパ液","外リンパ液","胸水","腹水","心嚢液","精液","羊水","乳汁","粘液","鼻汁（鼻水）","皮脂"],"全血管":["血管","動脈","静脈","毛細血管","細動脈","細静脈","大動脈","上行大動脈","大動脈弓","胸大動脈","腹大動脈","冠状動脈","総頸動脈","内頸動脈","外頸動脈","椎骨動脈","脳底動脈","前大脳動脈","中大脳動脈","後大脳動脈","鎖骨下動脈","腋窩動脈","上腕動脈","橈骨動脈","尺骨動脈","腹腔動脈","肝動脈","脾動脈","腎動脈","上腸間膜動脈","下腸間膜動脈","総腸骨動脈","内腸骨動脈","外腸骨動脈","大腿動脈","膝窩動脈","前脛骨動脈","後脛骨動脈","肺動脈","肺静脈","上大静脈","下大静脈","門脈","肝静脈","腎静脈","内頸静脈","外頸静脈","鎖骨下静脈","腕頭静脈","奇静脈","大伏在静脈","小伏在静脈","大腿静脈","膝窩静脈","リンパ管","毛細リンパ管","胸管"],"全神経":["神経","末梢神経","脳神経","脊髄神経","自律神経","交感神経","副交感神経","感覚神経","運動神経","嗅神経","視神経","動眼神経","滑車神経","三叉神経","外転神経","顔面神経","内耳神経","舌咽神経","迷走神経","副神経","舌下神経","頸神経","胸神経","腰神経","仙骨神経","尾骨神経","横隔神経","腋窩神経","筋皮神経","正中神経","尺骨神経","橈骨神経","大腿神経","閉鎖神経","坐骨神経","脛骨神経","総腓骨神経","浅腓骨神経","深腓骨神経","陰部神経","肋間神経"],"全腱":["腱","アキレス腱","膝蓋腱","大腿四頭筋腱","上腕二頭筋腱","上腕三頭筋腱","棘上筋腱","棘下筋腱","肩甲下筋腱","小円筋腱","長母指屈筋腱","深指屈筋腱","浅指屈筋腱","総指伸筋腱","前脛骨筋腱","後脛骨筋腱","長腓骨筋腱","短腓骨筋腱","長母趾屈筋腱","長趾屈筋腱","長母趾伸筋腱","長趾伸筋腱","腱膜","腱鞘"],"全軟骨":["軟骨","硝子軟骨","弾性軟骨","線維軟骨","関節軟骨","肋軟骨","鼻中隔軟骨","耳介軟骨","甲状軟骨","輪状軟骨","披裂軟骨","喉頭蓋軟骨","気管軟骨","気管支軟骨","半月板","椎間板","関節唇"],"全生体分子":["DNA","RNA","mRNA","tRNA","rRNA","miRNA","タンパク質","アミノ酸","ペプチド","酵素","抗体","ヘモグロビン","ミオグロビン","アルブミン","コラーゲン","エラスチン","ケラチン","アクチン","ミオシン","チューブリン","脂質","リン脂質","コレステロール","中性脂肪","脂肪酸","糖質","グルコース","グリコーゲン","ヒアルロン酸","プロテオグリカン","ATP","ADP","NADH","FAD","ホルモン","インスリン","グルカゴン","アドレナリン","セロトニン","ドーパミン","アセチルコリン","ビタミン","グリシン","アラニン","バリン","ロイシン","イソロイシン","セリン","トレオニン","システイン","メチオニン","アスパラギン酸","グルタミン酸","アスパラギン","グルタミン","リシン","アルギニン","ヒスチジン","フェニルアラニン","チロシン","トリプトファン","プロリン","フィブリン","フィブリノゲン","トロンビン","トロポニン","トロポミオシン","デスミン","ビメンチン","ラミニン","フィブロネクチン","ヘパラン硫酸","コンドロイチン硫酸","ケラタン硫酸","スフィンゴミエリン","セラミド","テストステロン","エストラジオール","プロゲステロン","コルチゾール","メラトニン","オキシトシン","バソプレシン","ヒスタミン","ノルアドレナリン","GABA","クレアチン","クレアチニン","尿素","尿酸","ビリルビン","乳酸","ピルビン酸"],"全関節":["関節","線維性関節","軟骨性関節","滑膜関節","頭蓋縫合","冠状縫合","矢状縫合","ラムダ縫合","鱗状縫合","顎関節","歯槽関節","環椎後頭関節","正中環軸関節","外側環軸関節","椎間関節","椎体間結合","鈎椎関節","肋椎関節","肋骨頭関節","肋横突関節","胸肋関節","肋軟骨結合","胸鎖関節","肩鎖関節","肩関節","肩甲上腕関節","肘関節","腕尺関節","腕橈関節","近位橈尺関節","遠位橈尺関節","橈骨手根関節","手根中央関節","手根間関節","手根中手関節","母指手根中手関節","中手間関節","中手指節関節","手指近位指節間関節","手指遠位指節間関節","母指指節間関節","仙腸関節","恥骨結合","腰仙関節","仙尾関節","股関節","膝関節","大腿脛骨関節","膝蓋大腿関節","近位脛腓関節","遠位脛腓結合","足関節","距腿関節","距骨下関節","距踵舟関節","踵立方関節","横足根関節","楔舟関節","楔間関節","足根中足関節","中足間関節","中足趾節関節","足趾近位趾節間関節","足趾遠位趾節間関節","母趾趾節間関節"],"修復・変性組織":["瘢痕組織","線維性瘢痕","肥厚性瘢痕","ケロイド","肉芽組織","線維化組織","癒着組織","変性組織","壊死組織","炎症組織","石灰化組織","仮骨","線維軟骨性仮骨","骨性仮骨"],"全皮膚・皮膚付属器":["皮膚","表皮","真皮","皮下組織","皮下脂肪","頭皮","角質層","透明層","顆粒層","有棘層","基底層","真皮乳頭層","真皮網状層","毛髪","体毛","産毛","終毛","毛穴","毛包","毛根","毛幹","毛球","毛乳頭","毛母細胞","毛小皮","毛皮質","毛髄質","内毛根鞘","外毛根鞘","立毛筋","皮脂腺","汗腺","エクリン汗腺","アポクリン汗腺","汗管","汗孔","爪","爪甲","爪母","爪床","爪郭","爪半月","爪上皮"],"全眼・視覚器":["目","眼球","眼窩","眼瞼","上眼瞼","下眼瞼","睫毛","眉毛","結膜","眼瞼結膜","眼球結膜","角膜","角膜上皮","角膜実質","角膜内皮","ボーマン膜","デスメ膜","強膜","脈絡膜","虹彩","瞳孔","毛様体","毛様体突起","毛様体筋","水晶体","水晶体嚢","水晶体線維","チン小帯","硝子体","網膜","網膜色素上皮","黄斑","中心窩","視神経乳頭","前房","後房","隅角","線維柱帯","シュレム管","涙腺","涙点","涙小管","涙嚢","鼻涙管","マイボーム腺"],"全鼻・嗅覚器":["鼻","外鼻","鼻尖","鼻翼","鼻背","鼻孔","鼻前庭","鼻毛","鼻腔","鼻中隔","鼻中隔粘膜","鼻粘膜","呼吸上皮","嗅上皮","嗅腺","嗅球","嗅索","上鼻甲介","中鼻甲介","上鼻道","中鼻道","下鼻道","総鼻道","後鼻孔","副鼻腔","上顎洞","前頭洞","篩骨洞","蝶形骨洞","鼻涙管開口部","鼻咽腔"],"全耳・聴覚器・平衡器":["耳","外耳","耳介","耳輪","対耳輪","耳珠","対珠","耳垂","耳甲介","外耳道","耳垢腺","鼓膜","鼓膜緊張部","鼓膜弛緩部","中耳","鼓室","耳小骨","耳管","乳突蜂巣","内耳","骨迷路","膜迷路","蝸牛","蝸牛管","前庭階","鼓室階","基底膜","前庭膜","コルチ器","蓋膜","血管条","らせん神経節","前庭","卵形嚢","球形嚢","半規管","前半規管","後半規管","外側半規管","膨大部","膨大部稜","耳石膜","平衡斑","蝸牛神経","前庭神経"],"全口腔・味覚器":["口","口腔","口唇","上唇","下唇","口角","頬粘膜","口腔粘膜","口腔前庭","口腔底","硬口蓋","軟口蓋","口蓋垂","口蓋弓","舌","舌尖","舌体","舌根","舌背","舌下面","舌小帯","糸状乳頭","茸状乳頭","葉状乳頭","有郭乳頭","味蕾","歯","乳歯","永久歯","切歯","犬歯","小臼歯","大臼歯","智歯","歯冠","歯頸","歯根","歯髄","歯髄腔","根管","根尖","エナメル質","象牙質","セメント質","歯根膜","歯肉","歯肉溝","歯槽骨","唾液腺","耳下腺","顎下腺","舌下腺","小唾液腺","耳下腺管","顎下腺管","舌下腺管"],"全身・体表部位":["人体","頭部","顔","額","こめかみ","頬","顎","頸部","首","肩","胸部","腹部","背中","腰","骨盤部","臀部","会陰","上腕","前腕","手","手掌","手背","指","母指","示指","中指","環指","小指","大腿","太もも","膝","下腿","ふくらはぎ","足","足背","足の裏","足指","踵","腋窩","鼠径部","臍","乳房","乳頭","乳輪"],"全脳・中枢神経構造":["大脳皮質","前頭葉","頭頂葉","側頭葉","後頭葉","島皮質","海馬","扁桃体","基底核","尾状核","被殻","淡蒼球","黒質","赤核","歯状核","脳梁","内包","外包","脳弓","側脳室","第三脳室","第四脳室","脈絡叢","脊髄前角","脊髄後角","白質","灰白質"],"全細胞外基質・膜":["細胞外基質","間質","深筋膜","浅筋膜","軟骨膜","粘膜下層","筋層","外膜","内膜","弾性線維","膠原線維","細網線維"],"全免疫・造血構造":["パイエル板","胸腺皮質","胸腺髄質","脾白髄","脾赤髄","リンパ濾胞","胚中心"],"良性腫瘍":["良性腫瘍","脂肪腫","線維腫","腺腫","乳頭腫","血管腫","リンパ管腫","平滑筋腫","横紋筋腫","骨腫","軟骨腫","神経鞘腫","神経線維腫","髄膜腫","皮膚線維腫","血管脂肪腫","骨軟骨腫","線維腺腫","下垂体腺腫","多形腺腫"],"悪性腫瘍":["悪性腫瘍","癌腫","腺癌","扁平上皮癌","基底細胞癌","尿路上皮癌","小細胞癌","肝細胞癌","腎細胞癌","胃癌","大腸癌","膵癌","肺癌","乳癌","前立腺癌","甲状腺癌","子宮頸癌","子宮体癌","卵巣癌","食道癌","胆管癌","胆嚢癌","膀胱癌","悪性黒色腫","骨肉腫","軟骨肉腫","脂肪肉腫","平滑筋肉腫","横紋筋肉腫","血管肉腫","線維肉腫","滑膜肉腫","ユーイング肉腫","悪性リンパ腫","ホジキンリンパ腫","白血病","急性骨髄性白血病","急性リンパ性白血病","慢性骨髄性白血病","慢性リンパ性白血病","多発性骨髄腫","膠芽腫","神経芽腫","悪性中皮腫","胚細胞腫瘍"],"嚢胞・結節・病変":["粉瘤","表皮嚢腫","ガングリオン","脂腺嚢腫","腎嚢胞","肝嚢胞","卵巣嚢胞","歯根嚢胞","粘液嚢胞","ポリープ","過形成","異形成","結節","肉芽腫","膿瘍","潰瘍","びらん","水疱","血腫","血栓","動脈硬化性プラーク","石灰化物","尿酸結晶","歯石","アミロイド","胆石","尿路結石","壊死巣","梗塞巣"],"疾患・病態（名称分類）":["急性炎症","慢性炎症","関節炎","関節リウマチ","変形性関節症","骨粗鬆症","椎間板ヘルニア","腱炎","腱鞘炎","滑液包炎","筋炎","皮膚炎","アトピー性皮膚炎","接触皮膚炎","乾癬","蕁麻疹","毛包炎","痤瘡","歯周炎","歯肉炎","う蝕","歯髄炎","鼻炎","副鼻腔炎","中耳炎","外耳炎","結膜炎","角膜炎","白内障","緑内障","肺炎","気管支炎","喘息","肺線維症","胃炎","胃潰瘍","十二指腸潰瘍","腸炎","潰瘍性大腸炎","クローン病","肝炎","肝硬変","脂肪肝","膵炎","胆嚢炎","腎炎","膀胱炎","心筋炎","心筋梗塞","心不全","高血圧","糖尿病","脂質異常症","貧血","痛風","甲状腺機能亢進症","甲状腺機能低下症","多発性硬化症","パーキンソン病","アルツハイマー病","末梢神経障害"],"鼻汁・呼吸器分泌物":["水様性鼻汁","漿液性鼻汁","粘性鼻汁","粘膿性鼻汁","膿性鼻汁","血性鼻汁","鼻腔粘液","乾燥鼻汁（鼻くそ）","後鼻漏","気道粘液","気管支分泌液","痰（喀痰）","漿液性痰","粘液性痰","膿性痰","血性痰","肺サーファクタント"],"皮膚・眼・耳の分泌物":["エクリン汗","アポクリン汗","皮脂膜","角栓","耳垢（耳あか）","乾性耳垢","湿性耳垢","眼脂（目やに）","基礎涙液","反射性涙液","マイボーム腺分泌物","涙液脂質層","涙液ムチン層","初乳"],"口腔・消化器分泌物":["漿液性唾液","粘液性唾液","混合唾液","歯肉溝滲出液","胃粘液","胃酸","十二指腸液","小腸粘液","大腸粘液","直腸粘液"],"排泄物・生殖器分泌物":["便（糞便）","硬便","軟便","水様便","胎便","腸内ガス","精漿","前立腺液","精嚢分泌液","尿道球腺液","膣分泌液","頸管粘液","月経血","悪露"],"滲出液・病的分泌物":["漿液性滲出液","線維素性滲出液","膿性滲出液","出血性滲出液","膿","漏出液","創傷滲出液","水疱液","浮腫液","嚢胞内容液","壊死組織液"],"粘液・分泌物構成成分":["ムチン","MUC1","MUC2","MUC5AC","MUC5B","MUC6","MUC7","MUC16","分泌型IgA","リゾチーム","ラクトフェリン","デフェンシン","スクアレン","皮脂ワックスエステル","胆汁酸","ステルコビリン","ウロビリン"]},{"哺乳類":["動物","哺乳類","犬","猫","馬","牛","豚","羊","山羊","鹿","猿","ゴリラ","チンパンジー","ウサギ","ネズミ","ハムスター","リス","モグラ","コウモリ","キツネ","タヌキ","クマ","ライオン","トラ","ヒョウ","ゾウ","キリン","カバ","サイ","クジラ","イルカ","アザラシ","ラッコ","カンガルー","コアラ"],"鳥類":["鳥類","スズメ","ハト","カラス","ツバメ","ニワトリ","アヒル","カモ","ガチョウ","ウズラ","フクロウ","ワシ","タカ","ペンギン","ダチョウ","インコ","オウム"],"爬虫類・両生類":["爬虫類","両生類","ヘビ","トカゲ","ヤモリ","イグアナ","カメ","ワニ","カエル","イモリ","サンショウウオ"],"魚類・水生動物":["魚類","サメ","エイ","マグロ","サケ","イワシ","アジ","サバ","タイ","コイ","フナ","メダカ","ウナギ","タコ","イカ","貝類","アサリ","カキ","ホタテ","クラゲ","イソギンチャク","サンゴ","ヒトデ","ウニ","ナマコ","カイメン"],"昆虫・節足動物":["昆虫","節足動物","クモ","サソリ","ムカデ","ヤスデ","ダンゴムシ","エビ","カニ","ミジンコ","アリ","ハチ","チョウ","ガ","トンボ","セミ","バッタ","コオロギ","カマキリ","カブトムシ","クワガタ","テントウムシ","ゴキブリ","シロアリ","ハエ","ダニ"],"吸血性生物":["吸血性昆虫類","吸血性ダニ類","吸血性蚊類","吸血性ブユ類","吸血性ヌカカ類","吸血性アブ類","吸血性ハエ類","吸血性サシチョウバエ類","吸血性シラミ類","ノミ類","トコジラミ類","吸血性サシガメ類","吸血性シラミバエ類","吸血性蛾類","マダニ類","ヒメダニ類","吸血性イエダニ類","吸血性ワクモ類","吸血性トリサシダニ類","吸血性ヒル類","吸血性甲殻類","ヒトスジシマカ","アカイエカ","ハマダラカ","ネコノミ","イヌノミ","ヒトノミ","アタマジラミ","コロモジラミ","ケジラミ","トコジラミ","フタトゲチマダニ","ヤマトマダニ","イエダニ","ワクモ","ヤマビル"],"その他無脊椎動物":["ミミズ","ヒル","プラナリア","線虫","回虫","条虫","吸虫","カタツムリ","ナメクジ"],"植物・藻類":["植物","被子植物","裸子植物","シダ植物","コケ植物","藻類","樹木","草本","根","茎","葉","花","果実","種子","花粉","樹皮","木部","師部","イネ","コムギ","トウモロコシ","ダイズ","ジャガイモ","サツマイモ","トマト","キャベツ","レタス","ニンジン","ダイコン","タマネギ","リンゴ","ミカン","バナナ","ブドウ","サクラ","マツ","スギ","ヒノキ","タケ","バラ","タンポポ","ヒマワリ","ワカメ","コンブ","ノリ"],"微生物・真菌・ウイルス":["細菌","古細菌","真菌","酵母","カビ","乳酸菌","納豆菌","枯草菌","大腸菌","ミュータンス菌","ブドウ球菌","ビフィズス菌","ペニシリウム","アスペルギルス","キノコ","原生生物","アメーバ","ゾウリムシ","ウイルス","インフルエンザウイルス","コロナウイルス","RSウイルス","ライノウイルス","アデノウイルス"],"哺乳類・追加":["ニホンザル","オランウータン","ボノボ","テナガザル","マンドリル","キツネザル","スローロリス","ツパイ","ハリネズミ","トガリネズミ","オオコウモリ","カピバラ","ビーバー","ヤマアラシ","チンチラ","モルモット","ムササビ","モモンガ","ナキウサギ","ノウサギ","オオカミ","コヨーテ","ジャッカル","アライグマ","イタチ","テン","オコジョ","フェレット","カワウソ","アナグマ","スカンク","マングース","ハイエナ","ジャガー","チーター","ピューマ","オオヤマネコ","サーバル","マヌルネコ","ホッキョクグマ","ツキノワグマ","ヒグマ","ジャイアントパンダ","レッサーパンダ","アシカ","セイウチ","ジュゴン","マナティー","シャチ","マッコウクジラ","シロナガスクジラ","ザトウクジラ","スナメリ","バンドウイルカ","オカピ","バク","シマウマ","ロバ","ラクダ","アルパカ","リャマ","ヤク","バイソン","スイギュウ","トナカイ","ヘラジカ","カモシカ","ガゼル","ヌー","インパラ","イノシシ","ワラビー","ウォンバット","タスマニアデビル","オポッサム","カモノハシ","ハリモグラ","アルマジロ","ナマケモノ","アリクイ","センザンコウ"],"鳥類・追加":["ハクセキレイ","ヒヨドリ","ムクドリ","メジロ","ウグイス","シジュウカラ","カワラヒワ","ホオジロ","カケス","ハシブトガラス","ハシボソガラス","キジ","ヤマドリ","七面鳥","ホロホロチョウ","マガモ","カルガモ","オシドリ","ハクチョウ","ガン","カイツブリ","ウ","カワセミ","ヤマセミ","アオサギ","コサギ","ゴイサギ","コウノトリ","トキ","ツル","フラミンゴ","ペリカン","カモメ","ウミネコ","アホウドリ","ミズナギドリ","ウミスズメ","エミュー","ヒクイドリ","キーウィ","ミミズク","ハヤブサ","チョウゲンボウ","トビ","オオタカ","イヌワシ","オオワシ","コンドル","カナリア","文鳥","ハチドリ","キツツキ","アカゲラ","コゲラ","カッコウ","ホトトギス"],"爬虫類・両生類・追加":["アオダイショウ","シマヘビ","ヤマカガシ","マムシ","ハブ","コブラ","ニシキヘビ","ボア","ガラガラヘビ","ウミヘビ","ニホントカゲ","カナヘビ","カメレオン","オオトカゲ","アリゲーター","イリエワニ","イシガメ","クサガメ","ミドリガメ","スッポン","ウミガメ","リクガメ","アマガエル","トノサマガエル","ヒキガエル","ウシガエル","アカガエル","モリアオガエル","オオサンショウウオ","ウーパールーパー","アシナシイモリ"],"魚類・水生動物・追加":["カツオ","サンマ","ブリ","カンパチ","ヒラマサ","スズキ","ヒラメ","カレイ","フグ","アンコウ","タラ","ホッケ","キンメダイ","メバル","カサゴ","ハゼ","ボラ","アユ","イワナ","ヤマメ","ニジマス","マス","ドジョウ","ナマズ","キンギョ","グッピー","ベタ","ネオンテトラ","ピラニア","アロワナ","チョウザメ","シーラカンス","ハイギョ","ジンベエザメ","ホホジロザメ","マンタ","タツノオトシゴ","クマノミ","チョウチョウウオ","ハリセンボン","ウツボ","アナゴ","デンキウナギ","オウムガイ","アワビ","サザエ","シジミ","ハマグリ","ムール貝","ホヤ","フジツボ","オキアミ","ザリガニ","ロブスター","シャコ","カブトガニ"],"昆虫・ダニ・その他節足動物追加":["アゲハ","モンシロチョウ","モンキチョウ","オオムラサキ","アサギマダラ","カイコ","スズメガ","ヤママユ","ミノガ","イガ","コイガ","アキアカネ","シオカラトンボ","オニヤンマ","ギンヤンマ","アブラゼミ","ミンミンゼミ","クマゼミ","ヒグラシ","ツクツクボウシ","ショウリョウバッタ","トノサマバッタ","イナゴ","キリギリス","スズムシ","マツムシ","ケラ","ナナフシ","ハサミムシ","アメンボ","タガメ","ゲンゴロウ","ミズカマキリ","カメムシ","アブラムシ","コナジラミ","カイガラムシ","アザミウマ","ウンカ","ヨコバイ","ゾウムシ","ハムシ","カミキリムシ","タマムシ","コガネムシ","ホタル","オサムシ","ゴミムシ","シデムシ","ミツバチ","スズメバチ","アシナガバチ","クマバチ","マルハナバチ","ハキリアリ","クロオオアリ","ヒアリ","ショウジョウバエ","イエバエ","クロバエ","チョウバエ","キノコバエ","ユスリカ","チャバネゴキブリ","クロゴキブリ","ヤマトシロアリ","イエシロアリ","ジョロウグモ","コガネグモ","ハエトリグモ","アシダカグモ","セアカゴケグモ","タランチュラ","チリダニ","コナダニ","ツメダニ","ヒョウヒダニ","ハダニ","ホコリダニ","ササラダニ","ニキビダニ","ヒゼンダニ","ツツガムシ"],"吸血性生物・追加":["ネッタイシマカ","チカイエカ","コガタアカイエカ","オオクロヤブカ","ヤマトヤブカ","シナハマダラカ","サシバエ","ツェツェバエ","ウシアブ","イヨシロオビアブ","サシチョウバエ","ブユ","ヌカカ","ネッタイトコジラミ","オオサシガメ","シカシラミバエ","ウマシラミバエ","タイワンカクマダニ","キチマダニ","タカサゴキララマダニ","シュルツェマダニ","トリサシダニ","チスイビル","チスイコウモリ"],"植物・藻類追加":["アカマツ","クロマツ","カラマツ","モミ","トウヒ","イチョウ","ソテツ","クスノキ","ケヤキ","ブナ","ナラ","カシ","シイ","クリ","クルミ","カエデ","ポプラ","ヤナギ","シラカバ","ユーカリ","アカシア","オリーブ","ヤシ","ココヤシ","アブラヤシ","サボテン","アロエ","リュウゼツラン","ラベンダー","ミント","バジル","ローズマリー","シソ","パセリ","セロリ","ホウレンソウ","コマツナ","ハクサイ","ブロッコリー","カリフラワー","キュウリ","ナス","ピーマン","カボチャ","スイカ","メロン","イチゴ","モモ","ナシ","ウメ","サクランボ","キウイ","パイナップル","マンゴー","アボカド","レモン","ユズ","グレープフルーツ","オレンジ","チャ","コーヒーノキ","カカオ","サトウキビ","ソバ","オオムギ","ライムギ","エンバク","アワ","キビ","ヒエ","ゴマ","ラッカセイ","エンドウ","インゲン","アズキ","ソラマメ","レンコン","ゴボウ","ヤマイモ","サトイモ","ショウガ","ニンニク","ネギ","ニラ","ワサビ","ハス","スイレン","アサガオ","ユリ","チューリップ","キク","アジサイ","ツツジ","ツバキ","サザンカ","スミレ","スイセン","ラン","コスモス","カーネーション","シロツメクサ","ヨモギ","スギナ","ワラビ","ゼンマイ","イワヒバ","ミズゴケ","ゼニゴケ","クロレラ","アオサ","アオノリ","ヒジキ","モズク","テングサ","珪藻","渦鞭毛藻","ミドリムシ"],"真菌・細菌・原生生物・ウイルス追加":["シイタケ","マイタケ","エノキタケ","ブナシメジ","エリンギ","ナメコ","マツタケ","マッシュルーム","キクラゲ","トリュフ","麹菌","アオカビ","クロカビ","ケカビ","クモノスカビ","カンジダ","クリプトコッカス","白癬菌","マラセチア","サッカロミセス","黄色ブドウ球菌","表皮ブドウ球菌","肺炎球菌","化膿レンサ球菌","緑膿菌","サルモネラ","カンピロバクター","リステリア","腸炎ビブリオ","コレラ菌","結核菌","破傷風菌","ボツリヌス菌","ピロリ菌","百日咳菌","ジフテリア菌","レジオネラ","アクネ菌","歯周病関連細菌","ソブリヌス菌","アクチノマイセス","メタン生成古細菌","好塩性古細菌","好熱性古細菌","赤痢アメーバ","マラリア原虫","トキソプラズマ","ジアルジア","トリコモナス","クリプトスポリジウム","トリパノソーマ","リーシュマニア","ノロウイルス","ロタウイルス","ヒトメタニューモウイルス","パラインフルエンザウイルス","麻疹ウイルス","風疹ウイルス","ムンプスウイルス","水痘帯状疱疹ウイルス","単純ヘルペスウイルス","サイトメガロウイルス","EBウイルス","ヒトパピローマウイルス","A型肝炎ウイルス","B型肝炎ウイルス","C型肝炎ウイルス","HIV","SARS-CoV-2"],"寄生虫・その他無脊椎動物追加":["蟯虫","鞭虫","鉤虫","糞線虫","旋毛虫","アニサキス","フィラリア","日本住血吸虫","肝吸虫","肺吸虫","肝蛭","無鉤条虫","有鉤条虫","エキノコックス","ハリガネムシ","クマムシ","ワムシ","センチュウ","ゴカイ","イソメ","ユムシ","ホシムシ","ヒモムシ","コウガイビル","ウミウシ","クリオネ","ウミケムシ","ウミユリ","クモヒトデ","カツオノエボシ","ミズクラゲ","エチゼンクラゲ"]},{"元素":["水素","ヘリウム","リチウム","ベリリウム","ホウ素","炭素","窒素","酸素","フッ素","ネオン","ナトリウム","マグネシウム","アルミニウム","ケイ素","リン","硫黄","塩素","アルゴン","カリウム","カルシウム","スカンジウム","チタン","バナジウム","クロム","マンガン","鉄","コバルト","ニッケル","銅","亜鉛","ガリウム","ゲルマニウム","ヒ素","セレン","臭素","クリプトン","ルビジウム","ストロンチウム","イットリウム","ジルコニウム","ニオブ","モリブデン","テクネチウム","ルテニウム","ロジウム","パラジウム","銀","カドミウム","インジウム","スズ","アンチモン","テルル","ヨウ素","キセノン","セシウム","バリウム","ランタン","セリウム","プラセオジム","ネオジム","プロメチウム","サマリウム","ユウロピウム","ガドリニウム","テルビウム","ジスプロシウム","ホルミウム","エルビウム","ツリウム","イッテルビウム","ルテチウム","ハフニウム","タンタル","タングステン","レニウム","オスミウム","イリジウム","白金","金","水銀","タリウム","鉛","ビスマス","ポロニウム","アスタチン","ラドン","フランシウム","ラジウム","アクチニウム","トリウム","プロトアクチニウム","ウラン","ネプツニウム","プルトニウム","アメリシウム","キュリウム","バークリウム","カリホルニウム","アインスタイニウム","フェルミウム","メンデレビウム","ノーベリウム","ローレンシウム","ラザホージウム","ドブニウム","シーボーギウム","ボーリウム","ハッシウム","マイトネリウム","ダームスタチウム","レントゲニウム","コペルニシウム","ニホニウム","フレロビウム","モスコビウム","リバモリウム","テネシン","オガネソン"],"合金・金属材料":["炭素鋼","低炭素鋼","中炭素鋼","高炭素鋼","鋳鉄","ダクタイル鋳鉄","ステンレス鋼","SUS304","SUS316","SUS430","工具鋼","高速度鋼","クロムモリブデン鋼","ニッケル鋼","ケイ素鋼","真鍮","青銅","リン青銅","アルミ青銅","白銅","洋白","ジュラルミン","超ジュラルミン","アルミニウム合金","マグネシウム合金","チタン合金","ニッケル合金","インコネル","モネル","ハステロイ","ニクロム","パーマロイ","インバー","形状記憶合金","ニッケルチタン合金","鉛フリーはんだ","スズ鉛はんだ","超硬合金"],"合成樹脂":["ポリエチレン","LDPE","HDPE","LLDPE","ポリプロピレン","ポリ塩化ビニル","ポリスチレン","ABS樹脂","AS樹脂","ASA樹脂","PET","PBT","PEN","ポリカーボネート","PMMA","ポリアミド","ナイロン6","ナイロン66","ナイロン12","ポリアセタール","ポリフェニレンエーテル","PPS","PEEK","PEKK","ポリイミド","ポリエーテルイミド","ポリスルホン","ポリエーテルスルホン","PTFE","PFA","FEP","ETFE","PVDF","PCTFE","ポリウレタン","エポキシ樹脂","フェノール樹脂","メラミン樹脂","尿素樹脂","不飽和ポリエステル樹脂","ビニルエステル樹脂","アクリル樹脂","シリコーン樹脂","ポリ乳酸","PHA","ポリカプロラクトン","EVA","EVOH","ポリビニルアルコール","ポリ酢酸ビニル","ポリビニルブチラール","セルロースアセテート"],"ゴム・弾性材料":["天然ゴム","イソプレンゴム","ブタジエンゴム","スチレンブタジエンゴム","ニトリルゴム","水素化ニトリルゴム","クロロプレンゴム","ブチルゴム","EPDM","シリコーンゴム","フッ素ゴム","ウレタンゴム","熱可塑性エラストマー","SBS","SEBS","TPU"],"ガラス・セラミックス":["ソーダ石灰ガラス","ホウケイ酸ガラス","石英ガラス","アルミノケイ酸ガラス","強化ガラス","鉛ガラス","光学ガラス","ガラスセラミックス","アルミナ","ジルコニア","炭化ケイ素","窒化ケイ素","窒化アルミニウム","窒化ホウ素","チタン酸バリウム","フェライト","磁器","陶器","耐火れんが"],"接着・塗装材料":["エポキシ系接着剤","アクリル系接着剤","シアノアクリレート系接着剤","ウレタン系接着剤","シリコーン系接着剤","酢酸ビニル系接着剤","ゴム系接着剤","ホットメルト接着剤","UV硬化樹脂","アクリル系粘着剤","シリコーン系粘着剤","アルキド樹脂塗料","エポキシ塗料","ウレタン塗料","アクリル塗料","漆"],"無機化合物":["水","二酸化炭素","一酸化炭素","オゾン","アンモニア","過酸化水素","塩化水素","硫化水素","二酸化硫黄","二酸化窒素","一酸化窒素","二酸化ケイ素","酸化アルミニウム","酸化マグネシウム","酸化カルシウム","酸化亜鉛","酸化チタン","酸化鉄","酸化銅","酸化スズ","酸化インジウム","酸化タングステン","酸化セリウム","酸化ハフニウム","塩化ナトリウム","塩化カリウム","塩化カルシウム","塩化マグネシウム","炭酸カルシウム","炭酸ナトリウム","炭酸水素ナトリウム","炭酸リチウム","硫酸カルシウム","硫酸マグネシウム","硫酸ナトリウム","硫酸バリウム","硝酸カリウム","硝酸ナトリウム","リン酸カルシウム","ヒドロキシアパタイト","水酸化ナトリウム","水酸化カリウム","水酸化カルシウム","水酸化アルミニウム","硫酸","硝酸","リン酸","ホウ酸","フッ化カルシウム","フッ化リチウム","塩化銀","臭化銀","硫化亜鉛","硫化鉄"],"半導体・電池材料":["窒化ガリウム","ヒ化ガリウム","リン化インジウム","ヒ化インジウム","酸化インジウムスズ","酸化亜鉛アルミニウム","コバルト酸リチウム","リン酸鉄リチウム","マンガン酸リチウム","ニッケル酸リチウム","NMC正極材","NCA正極材","六フッ化リン酸リチウム","炭酸エチレン","炭酸ジメチル","炭酸ジエチル","黒鉛","カーボンブラック","グラフェン","ダイヤモンド","カーボンナノチューブ","アモルファスシリコン","単結晶シリコン","多結晶シリコン"],"有機化合物":["メタン","エタン","プロパン","ブタン","ペンタン","ヘキサン","ヘプタン","オクタン","エチレン","プロピレン","アセチレン","ベンゼン","トルエン","キシレン","スチレン","メタノール","エタノール","イソプロパノール","ブタノール","エチレングリコール","プロピレングリコール","グリセリン","アセトン","メチルエチルケトン","ホルムアルデヒド","アセトアルデヒド","ギ酸","酢酸","プロピオン酸","酪酸","乳酸","クエン酸","リンゴ酸","シュウ酸","安息香酸","ステアリン酸","パルミチン酸","オレイン酸","酢酸エチル","酢酸ブチル","ジエチルエーテル","テトラヒドロフラン","アセトニトリル","ジメチルスルホキシド","ジメチルホルムアミド","尿素","グルコース","フルクトース","スクロース","セルロース","デンプン","リグニン","キチン"],"鉱物・岩石":["石英","長石","正長石","斜長石","雲母","白雲母","黒雲母","方解石","苦灰石","石膏","岩塩","蛍石","燐灰石","黄鉄鉱","磁鉄鉱","赤鉄鉱","黄銅鉱","方鉛鉱","閃亜鉛鉱","カオリナイト","モンモリロナイト","タルク","蛇紋石","角閃石","輝石","かんらん石","ざくろ石","コランダム","ゼオライト","花崗岩","玄武岩","安山岩","流紋岩","砂岩","泥岩","石灰岩","大理石","片麻岩","粘板岩","軽石","黒曜石"],"繊維・複合材料":["綿","麻","羊毛","絹","レーヨン","リヨセル","アクリル繊維","ポリエステル繊維","ナイロン繊維","アラミド繊維","ガラス繊維","炭素繊維","玄武岩繊維","炭素繊維強化樹脂","ガラス繊維強化樹脂","FR4","積層板","合板","MDF","パーティクルボード","紙","パルプ","木材","コルク"],"建築・充填材料":["ポルトランドセメント","高炉セメント","モルタル","コンクリート","軽量コンクリート","アスファルト","石膏ボード","珪藻土","ロックウール","グラスウール","発泡ポリスチレン","発泡ウレタン","シリカゲル","ベントナイト","砂利","砂","粘土"],"自然・工業混合物":["空気","乾燥空気","湿潤空気","海水","淡水","雨水","地下水","河川水","湖水","水道水","蒸留水","氷","雪","雲水","霧","土壌","腐植","火山灰","原油","ガソリン","灯油","軽油","重油","潤滑油","鉱物油","植物油","天然ガス","液化石油ガス","石炭","木炭","活性炭","インク","トナー","洗剤","石けん","ワックス","パラフィン","グリース","食塩水"],"汎用・特殊熱可塑性樹脂追加":["プラスチック","UHMWPE","MDPE","VLDPE","架橋ポリエチレン","ポリブテン","ポリイソブチレン","塩素化ポリエチレン","塩素化ポリ塩化ビニル","硬質PVC","軟質PVC","HIPS","GPPS","SPS","MBS樹脂","AES樹脂","ACS樹脂","SAN樹脂","MS樹脂","COP","COC","ポリメチルペンテン","ポリケトン","ポリアリレート","ポリシクロヘキシレンジメチレンテレフタレート","ナイロン46","ナイロン610","ナイロン612","ナイロン11","ナイロンMXD6","半芳香族ポリアミド","PPA","変性PPE","POMホモポリマー","POMコポリマー","PTT","PETG","PCTG"],"耐熱・フッ素系樹脂追加":["LCP","PPSU","PESU","PSU","PEI","PAI","PBI","PAEK","PEK","PEKEKK","PEEK強化材","熱可塑性ポリイミド","ポリベンゾオキサゾール","ポリフェニルスルホン","ECTFE","PVF","THV","フッ素系共重合樹脂","非晶質フッ素樹脂"],"熱硬化・生分解性樹脂追加":["ビスマレイミド樹脂","シアネートエステル樹脂","ベンゾオキサジン樹脂","フラン樹脂","ジアリルフタレート樹脂","アルキド樹脂","レゾルシノール樹脂","ノボラック樹脂","レゾール樹脂","PBS","PBSA","PBAT","PHB","PHBV","PHBH","PGA","PLGA","熱可塑性デンプン","セルロースプロピオネート","セルロースアセテートブチレート","ニトロセルロース","再生セルロース"],"エラストマー・発泡・複合樹脂追加":["TPO","TPV","TPEE","TPA","TPS","SEPS","SIS","水素化スチレン系エラストマー","ポリエーテル系TPU","ポリエステル系TPU","EPS","XPS","EPP","EPE","発泡PVC","発泡PET","発泡シリコーン","発泡ポリイミド","硬質ポリウレタンフォーム","軟質ポリウレタンフォーム","メラミンフォーム","CFRTP","GFRTP","長繊維強化熱可塑性樹脂","短繊維強化熱可塑性樹脂","ガラスビーズ充填樹脂","タルク充填樹脂","炭酸カルシウム充填樹脂","導電性樹脂","難燃性樹脂","PC/ABSアロイ","PA/PPEアロイ","PC/PBTアロイ","PP/EPDMアロイ","木粉樹脂複合材"],"衣類・天然繊維":["亜麻","苧麻","大麻繊維","ジュート","ケナフ","カポック","メリノウール","カシミヤ","モヘア","アンゴラ","アルパカ","キャメル毛","ヤク毛","野蚕絹","フィブロイン","セリシン"],"衣類・化学繊維":["ビスコースレーヨン","キュプラ","モダール","アセテート繊維","トリアセテート繊維","PET繊維","PTT繊維","PBT繊維","ナイロン6繊維","ナイロン66繊維","モダクリル繊維","ポリウレタン繊維","ポリプロピレン繊維","ポリエチレン繊維","ビニロン","ポリ乳酸繊維","再生ポリエステル繊維"],"染料・染色方式":["直接染料","酸性染料","酸性媒染染料","塩基性染料","カチオン染料","反応染料","分散染料","建染染料","硫化染料","ナフトール染料","金属錯塩染料","溶剤染料","蛍光染料","天然染料","合成染料","酸化染料","アゾ染料","アントラキノン染料","インジゴイド染料","トリフェニルメタン染料","フタロシアニン染料","キサンテン染料","メチン染料","ポリメチン染料","ニトロ染料","ニトロソ染料"],"染料・個別色素":["インジゴ","インジルビン","アリザリン","プルプリン","カルミン酸","ラッカイン酸","クルクミン","クロシン","クロセチン","ベルベリン","ルチン","ケルセチン","ヘマトキシリン","ヘマテイン","ブラジリン","ブラジレイン","シコニン","ロウソン","ユグロン","タンニン酸","カテキン","アントシアニン","メチレンブルー","クリスタルバイオレット","マラカイトグリーン","ローダミンB","ローダミン6G","フルオレセイン","エオシンY","コンゴーレッド","メチルオレンジ","アシッドレッド18","アシッドブルー9","リアクティブブラック5","リアクティブブルー19","ディスパースブルー56","ディスパースレッド60","バットブルー1","サルファーブラック1"],"顔料・着色材":["亜鉛華","リトポン","ランプブラック","黒鉛顔料","ベンガラ","黄酸化鉄","黒酸化鉄","群青","紺青","酸化クロム緑","コバルトブルー","コバルトグリーン","ビスマスバナデート","カドミウム黄","カドミウム赤","鉛白","黄鉛","モリブデートオレンジ","フタロシアニンブルー","フタロシアニングリーン","キナクリドン顔料","ジケトピロロピロール顔料","ペリレン顔料","ペリノン顔料","イソインドリノン顔料","ジオキサジンバイオレット","アゾ系有機顔料","ジスアゾ顔料","レーキ顔料","アルミニウム顔料","真珠光沢顔料","雲母チタン顔料","蛍光顔料","蓄光顔料"],"衣類・染色加工剤":["ミョウバン","硫酸アルミニウム","硫酸第一鉄","酢酸アルミニウム","ハイドロサルファイト","蛍光増白剤","スチルベン系増白剤","シリコーン柔軟剤","第四級アンモニウム系柔軟剤","繊維用撥水剤","フッ素系撥水剤","シリコーン系撥水剤","ウレタン系繊維加工剤","アクリル系繊維加工剤","防しわ加工樹脂","難燃加工剤","帯電防止剤","染料固着剤","分散剤","均染剤","浸透剤","精練剤"],"塗料・樹脂系":["油性塗料","水性塗料","溶剤系塗料","粉体塗料","アクリル樹脂塗料","アクリルシリコーン塗料","シリコーン樹脂塗料","ポリウレタン塗料","エポキシ樹脂塗料","フッ素樹脂塗料","ポリエステル樹脂塗料","不飽和ポリエステル塗料","メラミン樹脂塗料","フェノール樹脂塗料","尿素樹脂塗料","塩化ビニル樹脂塗料","塩化ゴム塗料","ニトロセルロースラッカー","アクリルラッカー","水性エマルション塗料","無機塗料","ケイ酸塩塗料","ゾルゲル塗料","UV硬化塗料","電子線硬化塗料","電着塗料"],"木材・表面仕上げ材":["オイルステイン","水性ステイン","溶剤型ステイン","顔料系ステイン","染料系ステイン","浸透性木材保護塗料","造膜型木材保護塗料","木材用ニス","油性ニス","水性ニス","ウレタンニス","セラックニス","セラック","ウルシオール","カシュー樹脂塗料","柿渋","亜麻仁油","桐油","荏油","クルミ油","ボイル油","スタンド油","木材用オイルフィニッシュ","ハードワックスオイル","蜜蝋","カルナバワックス","キャンデリラワックス","パラフィンワックス","マイクロクリスタリンワックス","木材用シーラー","サンディングシーラー","木材用目止め剤"],"塗料・機能別":["プライマー","下塗り塗料","中塗り塗料","上塗り塗料","クリヤー塗料","つや消し塗料","半つや塗料","防錆塗料","ジンクリッチペイント","防食塗料","耐熱塗料","耐火塗料","発泡性耐火塗料","防水塗料","遮熱塗料","断熱塗料","防汚塗料","船底防汚塗料","防カビ塗料","抗菌塗料","導電性塗料","絶縁塗料","電磁波シールド塗料","光触媒塗料","撥水塗料","親水性塗料","耐薬品塗料","耐摩耗塗料","道路標示塗料","自動車用ベースコート","自動車用クリヤーコート","金属用焼付塗料","プラスチック用密着プライマー"],"塗料・溶剤と添加剤":["ミネラルスピリット","テレピン油","ナフサ","メチルイソブチルケトン","プロピレングリコールメチルエーテル","プロピレングリコールメチルエーテルアセテート","造膜助剤","消泡剤","レベリング剤","増粘剤","沈降防止剤","湿潤分散剤","紫外線吸収剤","ヒンダードアミン系光安定剤","酸化防止剤","コバルト系乾燥剤","マンガン系乾燥剤","ジルコニウム系乾燥剤","ポリアミン硬化剤","ポリアミド硬化剤","ポリイソシアネート硬化剤","酸無水物硬化剤","光重合開始剤","シランカップリング剤","体質顔料","艶消しシリカ"]}]
        saved=[]
        catalogs.append({"クォーク":["アップクォーク","ダウンクォーク","チャームクォーク","ストレンジクォーク","トップクォーク","ボトムクォーク"],"レプトン":["電子","ミュー粒子","タウ粒子","電子ニュートリノ","ミューニュートリノ","タウニュートリノ"],"ゲージ粒子":["光子（フォトン）","グルーオン","W+ボソン","W-ボソン","Zボソン"],"スカラー粒子":["ヒッグス粒子"],"反粒子":["反アップクォーク","反ダウンクォーク","反チャームクォーク","反ストレンジクォーク","反トップクォーク","反ボトムクォーク","陽電子","反ミュー粒子","反タウ粒子","電子反ニュートリノ","ミュー反ニュートリノ","タウ反ニュートリノ","反陽子","反中性子"],"複合粒子":["陽子","中性子"],"準粒子":["フォノン","マグノン","プラズモン","励起子","ポラリトン"],"仮説・仮想":["重力子（仮説）","プランクスケール（仮想）","無限小構成単位（仮想）"]})
        catalogs[0].update({"かゆみ関連物質":["IL-31","IL-4","IL-13","TSLP","トリプターゼ","サブスタンスP","ブラジキニン","プロスタグランジンE2","ロイコトリエン","エンドセリン-1","リゾホスファチジン酸（LPA）"],"かゆみ関連細胞・神経・受容体":["肥満細胞（マスト細胞）","表皮角化細胞","末梢感覚神経","無髄C線維","自由神経終末","ヒスタミンH1受容体","ヒスタミンH4受容体","TRPV1イオンチャネル","TRPA1イオンチャネル"]})
        catalogs[1].update({"吸血生物本体":["マダニ","ツツガムシ幼虫","吸血性サシガメ","アブ","吸血性ヤツメウナギ"],"吸血生物・外骨格外皮":["キチン","クチクラタンパク質","エピクチクラ","エクソクチクラ","エンドクチクラ","クチクラ脂質","クチクラワックス","クチクラ炭化水素","レジリン","関節膜"],"吸血生物・細胞生命維持":["リン脂質","膜タンパク質","アクチン","ミオシン","気門","気管","細気管","背脈管","血リンパ","中腸","後腸","消化上皮","マルピーギ管","排泄腺","ミトコンドリア","リボソーム","細胞核","ATP合成酵素","ミトコンドリア電子伝達系"],"吸血生物・神経系":["アセチルコリン","GABA","グルタミン酸","オクトパミン","チラミン","ドーパミン","セロトニン","アセチルコリンエステラーゼ","ナトリウムチャネル","カリウムチャネル","カルシウムチャネル","塩化物イオンチャネル"],"吸血生物・感覚器官":["嗅覚受容体（OR）","イオンチャネル型受容体（IR）","匂い結合タンパク質（OBP）","二酸化炭素受容体","乳酸","アンモニア","皮膚由来揮発性物質","温度受容体","TRPチャネル","湿度受容器","機械受容器","感覚毛","複眼","単眼","オプシン","触角","触肢","ハラー器官","ジョンストン器官"],"吸血生物・吸血器官唾液":["口吻","口針","鋏角","鋸歯状口下片","咽頭ポンプ","吸血ポンプ","唾液腺","唾液腺細胞","抗凝固タンパク質","アピラーゼ","血管作動性物質","免疫調節タンパク質","抗炎症性唾液成分"],"吸血生物・消化血液代謝":["トリプシン","キモトリプシン","カテプシン","フェリチン","ヘム結合タンパク質"],"吸血生物・水分調節解毒":["アクアポリン","イオン輸送タンパク質","シトクロムP450","グルタチオンS-トランスフェラーゼ","エステラーゼ"],"吸血生物・成長繁殖":["卵殻","胚","卵黄","幼虫外皮","幼虫消化器官","蛹外皮","変態機構","エクジソン","20-ヒドロキシエクジソン","キチン合成酵素","キチナーゼ","幼若ホルモン","卵巣","精巣","ビテロジェニン","精子","卵細胞"],"吸血生物・共生微生物":["ボルバキア","栄養供給共生細菌"]})
        catalogs[1].update({"黒カビ・真菌類":["クラドスポリウム","アスペルギルス・ニガー","アルテルナリア","スタキボトリス","オーレオバシジウム","エクソフィアラ"],"真菌細胞壁・細胞膜":["真菌細胞壁","β-グルカン","マンナン","エルゴステロール","真菌由来メラニン"],"真菌胞子・菌糸":["真菌胞子","分生子","胞子形成器官","菌糸","菌糸体","菌糸先端"],"虫歯菌・歯周病菌":["ポルフィロモナス・ジンジバリス","フソバクテリウム・ヌクレアタム"],"歯垢・バイオフィルム":["歯垢","バイオフィルム","細胞外多糖類","グルカン","付着タンパク質","細胞表面タンパク質"],"細菌細胞壁・外膜":["ペプチドグリカン","テイコ酸","リポ多糖","ポリン","莢膜","線毛"],"細菌細胞内構造":["細菌DNA","プラスミド","70Sリボソーム","鞭毛"],"細菌代謝・増殖関連":["解糖系","糖輸送タンパク質","クオラムセンシング"],"細菌芽胞・環境耐性":["細菌芽胞"],"インフルエンザ関連構造":["インフルエンザA型","インフルエンザB型","インフルエンザウイルス粒子"],"ウイルス外膜・外殻":["ウイルスエンベロープ","脂質二重膜","カプシド","カプソメア","ヌクレオカプシド","表面糖タンパク質"],"ウイルス遺伝情報・関連タンパク質":["ウイルスRNA","一本鎖RNA","二本鎖RNA","一本鎖DNA","二本鎖DNA"]})
        for folder,items in {"哺乳類":["動物","哺乳類","犬","猫","馬","牛","豚","羊","山羊","鹿","猿","ゴリラ","チンパンジー","ウサギ","ネズミ","ハムスター","リス","モグラ","コウモリ","キツネ","タヌキ","クマ","ライオン","トラ","ヒョウ","ゾウ","キリン","カバ","サイ","クジラ","イルカ","アザラシ","ラッコ","カンガルー","コアラ"],"鳥類":["鳥類","スズメ","ハト","カラス","ツバメ","ニワトリ","アヒル","カモ","ガチョウ","ウズラ","フクロウ","ワシ","タカ","ペンギン","ダチョウ","インコ","オウム"],"爬虫類・両生類":["爬虫類","両生類","ヘビ","トカゲ","ヤモリ","イグアナ","カメ","ワニ","カエル","イモリ","サンショウウオ"],"魚類・水生動物":["魚類","サメ","エイ","マグロ","サケ","イワシ","アジ","サバ","タイ","コイ","フナ","メダカ","ウナギ","タコ","イカ","貝類","アサリ","カキ","ホタテ","クラゲ","イソギンチャク","サンゴ","ヒトデ","ウニ","ナマコ","カイメン"],"植物・藻類":["植物","被子植物","裸子植物","シダ植物","コケ植物","藻類","樹木","草本","根","茎","葉","花","果実","種子","花粉","樹皮","木部","師部","イネ","コムギ","トウモロコシ","ダイズ","ジャガイモ","サツマイモ","トマト","キャベツ","レタス","ニンジン","ダイコン","タマネギ","リンゴ","ミカン","バナナ","ブドウ","サクラ","マツ","スギ","ヒノキ","タケ","バラ","タンポポ","ヒマワリ","ワカメ","コンブ","ノリ"],"哺乳類・追加":["ニホンザル","オランウータン","ボノボ","テナガザル","マンドリル","キツネザル","スローロリス","ツパイ","ハリネズミ","トガリネズミ","オオコウモリ","カピバラ","ビーバー","ヤマアラシ","チンチラ","モルモット","ムササビ","モモンガ","ナキウサギ","ノウサギ","オオカミ","コヨーテ","ジャッカル","アライグマ","イタチ","テン","オコジョ","フェレット","カワウソ","アナグマ","スカンク","マングース","ハイエナ","ジャガー","チーター","ピューマ","オオヤマネコ","サーバル","マヌルネコ","ホッキョクグマ","ツキノワグマ","ヒグマ","ジャイアントパンダ","レッサーパンダ","アシカ","セイウチ","ジュゴン","マナティー","シャチ","マッコウクジラ","シロナガスクジラ","ザトウクジラ","スナメリ","バンドウイルカ","オカピ","バク","シマウマ","ロバ","ラクダ","アルパカ","リャマ","ヤク","バイソン","スイギュウ","トナカイ","ヘラジカ","カモシカ","ガゼル","ヌー","インパラ","イノシシ","ワラビー","ウォンバット","タスマニアデビル","オポッサム","カモノハシ","ハリモグラ","アルマジロ","ナマケモノ","アリクイ","センザンコウ"],"鳥類・追加":["ハクセキレイ","ヒヨドリ","ムクドリ","メジロ","ウグイス","シジュウカラ","カワラヒワ","ホオジロ","カケス","ハシブトガラス","ハシボソガラス","キジ","ヤマドリ","七面鳥","ホロホロチョウ","マガモ","カルガモ","オシドリ","ハクチョウ","ガン","カイツブリ","ウ","カワセミ","ヤマセミ","アオサギ","コサギ","ゴイサギ","コウノトリ","トキ","ツル","フラミンゴ","ペリカン","カモメ","ウミネコ","アホウドリ","ミズナギドリ","ウミスズメ","エミュー","ヒクイドリ","キーウィ","ミミズク","ハヤブサ","チョウゲンボウ","トビ","オオタカ","イヌワシ","オオワシ","コンドル","カナリア","文鳥","ハチドリ","キツツキ","アカゲラ","コゲラ","カッコウ","ホトトギス"],"爬虫類・両生類・追加":["アオダイショウ","シマヘビ","ヤマカガシ","マムシ","ハブ","コブラ","ニシキヘビ","ボア","ガラガラヘビ","ウミヘビ","ニホントカゲ","カナヘビ","カメレオン","オオトカゲ","アリゲーター","イリエワニ","イシガメ","クサガメ","ミドリガメ","スッポン","ウミガメ","リクガメ","アマガエル","トノサマガエル","ヒキガエル","ウシガエル","アカガエル","モリアオガエル","オオサンショウウオ","ウーパールーパー","アシナシイモリ"],"魚類・水生動物・追加":["カツオ","サンマ","ブリ","カンパチ","ヒラマサ","スズキ","ヒラメ","カレイ","フグ","アンコウ","タラ","ホッケ","キンメダイ","メバル","カサゴ","ハゼ","ボラ","アユ","イワナ","ヤマメ","ニジマス","マス","ドジョウ","ナマズ","キンギョ","グッピー","ベタ","ネオンテトラ","ピラニア","アロワナ","チョウザメ","シーラカンス","ハイギョ","ジンベエザメ","ホホジロザメ","マンタ","タツノオトシゴ","クマノミ","チョウチョウウオ","ハリセンボン","ウツボ","アナゴ","デンキウナギ","オウムガイ","アワビ","サザエ","シジミ","ハマグリ","ムール貝","ホヤ","フジツボ","オキアミ","ザリガニ","ロブスター","シャコ","カブトガニ"],"植物・藻類追加":["アカマツ","クロマツ","カラマツ","モミ","トウヒ","イチョウ","ソテツ","クスノキ","ケヤキ","ブナ","ナラ","カシ","シイ","クリ","クルミ","カエデ","ポプラ","ヤナギ","シラカバ","ユーカリ","アカシア","オリーブ","ヤシ","ココヤシ","アブラヤシ","サボテン","アロエ","リュウゼツラン","ラベンダー","ミント","バジル","ローズマリー","シソ","パセリ","セロリ","ホウレンソウ","コマツナ","ハクサイ","ブロッコリー","カリフラワー","キュウリ","ナス","ピーマン","カボチャ","スイカ","メロン","イチゴ","モモ","ナシ","ウメ","サクランボ","キウイ","パイナップル","マンゴー","アボカド","レモン","ユズ","グレープフルーツ","オレンジ","チャ","コーヒーノキ","カカオ","サトウキビ","ソバ","オオムギ","ライムギ","エンバク","アワ","キビ","ヒエ","ゴマ","ラッカセイ","エンドウ","インゲン","アズキ","ソラマメ","レンコン","ゴボウ","ヤマイモ","サトイモ","ショウガ","ニンニク","ネギ","ニラ","ワサビ","ハス","スイレン","アサガオ","ユリ","チューリップ","キク","アジサイ","ツツジ","ツバキ","サザンカ","スミレ","スイセン","ラン","コスモス","カーネーション","シロツメクサ","ヨモギ","スギナ","ワラビ","ゼンマイ","イワヒバ","ミズゴケ","ゼニゴケ","クロレラ","アオサ","アオノリ","ヒジキ","モズク","テングサ","珪藻","渦鞭毛藻","ミドリムシ"],"昆虫・節足動物":["昆虫","節足動物","クモ","サソリ","ヤスデ","ダンゴムシ","エビ","カニ","ミジンコ","アリ","ハチ","チョウ","ガ","トンボ","セミ","バッタ","コオロギ","カマキリ","カブトムシ","クワガタ","テントウムシ"],"昆虫・ダニ・その他節足動物追加":["アゲハ","モンシロチョウ","モンキチョウ","オオムラサキ","アサギマダラ","カイコ","スズメガ","ヤママユ","ミノガ","アキアカネ","シオカラトンボ","オニヤンマ","ギンヤンマ","アブラゼミ","ミンミンゼミ","クマゼミ","ヒグラシ","ツクツクボウシ","ショウリョウバッタ","トノサマバッタ","イナゴ","キリギリス","スズムシ","マツムシ","ケラ","ナナフシ","ハサミムシ","アメンボ","タガメ","ゲンゴロウ","ミズカマキリ","タマムシ","ホタル","オサムシ","ミツバチ","クマバチ","マルハナバチ","ジョロウグモ","コガネグモ","ハエトリグモ","アシダカグモ","タランチュラ"],"その他無脊椎動物":["ミミズ","プラナリア","カタツムリ","ナメクジ"],"寄生虫・その他無脊椎動物追加":["クマムシ","ワムシ","ゴカイ","イソメ","ユムシ","ホシムシ","ヒモムシ","ウミウシ","クリオネ","ウミユリ","クモヒトデ","ミズクラゲ","エチゼンクラゲ"]}.items():
            catalogs[0][folder]=list(dict.fromkeys(catalogs[0].get(folder,[])+items))
            catalogs[1][folder]=[n for n in catalogs[1].get(folder,[]) if n not in items]
            if not catalogs[1][folder]: del catalogs[1][folder]
        catalogs[0].update({"毛髪・毛髪色素":["黒髪","白髪","灰色毛","色素を失った毛髪","色素が減少した毛髪","キューティクル","コルテックス","メデュラ","メラニン","ユーメラニン","フェオメラニン","メラノサイト","メラノソーム","チロシナーゼ"]})
        catalogs[2].update({"接地物体（アース接続物）":["全接地物体（アース接続物全般）"],"毛髪用薬剤・美容施術剤":["酸化染毛剤","白髪染め","ヘアマニキュア","ヘナ","カラートリートメント","ブリーチ剤","脱染剤","コールドパーマ剤","デジタルパーマ剤","パーマ用還元剤","パーマ用酸化剤","ストレートパーマ剤","縮毛矯正1剤","縮毛矯正2剤","パラフェニレンジアミン","トルエンジアミン","レゾルシン","チオグリコール酸","システイン","システアミン","グリセリルモノチオグリコレート（GMT）","スピエラ（ラクトンチオール）","アンモニア","モノエタノールアミン","過酸化水素","臭素酸ナトリウム","過硫酸アンモニウム","過硫酸カリウム","過硫酸ナトリウム"]})
        catalogs = [{"全筋肉":["筋肉","骨格筋","平滑筋","心筋","前頭筋","後頭筋","眼輪筋","口輪筋","頬筋","大頬骨筋","小頬骨筋","咬筋","側頭筋","内側翼突筋","外側翼突筋","胸鎖乳突筋","斜角筋","広頸筋","僧帽筋","広背筋","大菱形筋","小菱形筋","肩甲挙筋","大胸筋","小胸筋","前鋸筋","鎖骨下筋","三角筋","棘上筋","棘下筋","小円筋","大円筋","肩甲下筋","上腕二頭筋","上腕三頭筋","上腕筋","烏口腕筋","腕橈骨筋","円回内筋","方形回内筋","回外筋","橈側手根屈筋","尺側手根屈筋","長掌筋","浅指屈筋","深指屈筋","長母指屈筋","総指伸筋","示指伸筋","小指伸筋","長橈側手根伸筋","短橈側手根伸筋","尺側手根伸筋","長母指伸筋","短母指伸筋","長母指外転筋","短母指外転筋","短母指屈筋","母指対立筋","母指内転筋","小指外転筋","小指対立筋","短小指屈筋","虫様筋","背側骨間筋","掌側骨間筋","横隔膜","外肋間筋","内肋間筋","最内肋間筋","腹直筋","外腹斜筋","内腹斜筋","腹横筋","腰方形筋","脊柱起立筋","腸肋筋","最長筋","棘筋","多裂筋","回旋筋","半棘筋","頭板状筋","頸板状筋","大腰筋","小腰筋","腸骨筋","大殿筋","中殿筋","小殿筋","梨状筋","内閉鎖筋","外閉鎖筋","上双子筋","下双子筋","大腿方形筋","大腿筋膜張筋","縫工筋","大腿直筋","外側広筋","内側広筋","中間広筋","大腿二頭筋","半腱様筋","半膜様筋","長内転筋","短内転筋","大内転筋","薄筋","恥骨筋","前脛骨筋","後脛骨筋","長腓骨筋","短腓骨筋","第三腓骨筋","腓腹筋","ヒラメ筋","足底筋","膝窩筋","長趾屈筋","長母趾屈筋","長趾伸筋","長母趾伸筋","短趾伸筋","短母趾伸筋","短趾屈筋","短母趾屈筋","母趾外転筋","母趾内転筋","足底方形筋","足底骨間筋","肛門挙筋","尾骨筋","外肛門括約筋","外尿道括約筋","上直筋","下直筋","内直筋","外直筋","上斜筋","下斜筋","上眼瞼挙筋","オトガイ舌筋","茎突舌筋","舌骨舌筋","顎舌骨筋","顎二腹筋","茎突舌骨筋","オトガイ舌骨筋","胸骨舌骨筋","肩甲舌骨筋","胸骨甲状筋","甲状舌骨筋"],"全骨":["骨","頭蓋骨","前頭骨","頭頂骨","側頭骨","後頭骨","蝶形骨","篩骨","鼻骨","涙骨","頬骨","上顎骨","下顎骨","口蓋骨","鋤骨","下鼻甲介","舌骨","ツチ骨","キヌタ骨","アブミ骨","頸椎","環椎","軸椎","胸椎","腰椎","仙骨","尾骨","胸骨","肋骨","鎖骨","肩甲骨","上腕骨","橈骨","尺骨","舟状骨","月状骨","三角骨","豆状骨","大菱形骨","小菱形骨","有頭骨","有鉤骨","中手骨","手指基節骨","手指中節骨","手指末節骨","寛骨","腸骨","坐骨","恥骨","大腿骨","膝蓋骨","脛骨","腓骨","距骨","踵骨","足舟状骨","立方骨","内側楔状骨","中間楔状骨","外側楔状骨","中足骨","足趾基節骨","足趾中節骨","足趾末節骨","種子骨","第1頸椎","第2頸椎","第3頸椎","第4頸椎","第5頸椎","第6頸椎","第7頸椎","第1胸椎","第2胸椎","第3胸椎","第4胸椎","第5胸椎","第6胸椎","第7胸椎","第8胸椎","第9胸椎","第10胸椎","第11胸椎","第12胸椎","第1腰椎","第2腰椎","第3腰椎","第4腰椎","第5腰椎","第1肋骨","第2肋骨","第3肋骨","第4肋骨","第5肋骨","第6肋骨","第7肋骨","第8肋骨","第9肋骨","第10肋骨","第11肋骨","第12肋骨","第1中手骨","第2中手骨","第3中手骨","第4中手骨","第5中手骨","第1中足骨","第2中足骨","第3中足骨","第4中足骨","第5中足骨"],"全靭帯":["靭帯","前十字靭帯","後十字靭帯","内側側副靭帯","外側側副靭帯","膝蓋靭帯","前距腓靭帯","後距腓靭帯","踵腓靭帯","三角靭帯","前脛腓靭帯","後脛腓靭帯","足底踵舟靭帯","長足底靭帯","短足底靭帯","腸骨大腿靭帯","恥骨大腿靭帯","坐骨大腿靭帯","大腿骨頭靭帯","仙結節靭帯","仙棘靭帯","腸腰靭帯","前仙腸靭帯","後仙腸靭帯","骨間仙腸靭帯","前縦靭帯","後縦靭帯","黄色靭帯","棘上靭帯","棘間靭帯","横突間靭帯","項靭帯","翼状靭帯","環椎横靭帯","歯尖靭帯","烏口肩峰靭帯","烏口鎖骨靭帯","円錐靭帯","菱形靭帯","肩鎖靭帯","烏口上腕靭帯","関節上腕靭帯","橈骨輪状靭帯","尺側側副靭帯","橈側側副靭帯","手根間靭帯","掌側橈骨手根靭帯","背側橈骨手根靭帯","横手根靭帯","胸鎖靭帯","肋鎖靭帯","肋骨頭放射状靭帯","肋横突靭帯"],"全内臓":["内臓","心臓","肺","胃","肝臓","腎臓","小腸","大腸","膀胱","食道","十二指腸","空腸","回腸","盲腸","虫垂","結腸","上行結腸","横行結腸","下行結腸","S状結腸","直腸","肛門","胆嚢","膵臓","胆管","咽頭","喉頭","気管","気管支","細気管支","肺胞","腎盂","尿管","尿道","下垂体","松果体","甲状腺","副甲状腺","副腎","脾臓","胸腺","扁桃","リンパ節","精巣","精巣上体","精管","精嚢","前立腺","尿道球腺","卵巣","卵管","子宮","子宮頸部","膣","膵管","総胆管","腎皮質","腎髄質","子宮内膜","脳","大脳","小脳","脳幹","視床","視床下部","延髄","橋","中脳","脊髄"],"全組織":["組織","上皮組織","単層扁平上皮","単層立方上皮","単層円柱上皮","多列上皮","重層扁平上皮","移行上皮","腺上皮","結合組織","疎性結合組織","密性結合組織","細網組織","脂肪組織","白色脂肪組織","褐色脂肪組織","骨組織","緻密骨","海綿骨","骨膜","骨髄","赤色骨髄","黄色骨髄","筋組織","神経組織","脂肪","筋膜","関節包","滑膜","粘膜","漿膜","腹膜","胸膜","心膜","腸間膜","髄膜","硬膜","くも膜","軟膜"],"全血球":["赤血球","白血球","血小板","網赤血球","顆粒球","好中球","好酸球","好塩基球","リンパ球","単球","T細胞","B細胞","NK細胞","ヘルパーT細胞","細胞傷害性T細胞","制御性T細胞","記憶T細胞","記憶B細胞"],"全人体細胞":["細胞","造血幹細胞","間葉系幹細胞","神経幹細胞","上皮幹細胞","神経細胞","星状膠細胞","希突起膠細胞","ミクログリア","シュワン細胞","上衣細胞","脂肪細胞","白色脂肪細胞","褐色脂肪細胞","骨細胞","骨芽細胞","破骨細胞","軟骨細胞","線維芽細胞","筋線維","筋衛星細胞","心筋細胞","平滑筋細胞","血管内皮細胞","周皮細胞","上皮細胞","角化細胞","メラノサイト","ランゲルハンス細胞","メルケル細胞","マクロファージ","樹状細胞","肥満細胞","形質細胞","巨核球","肝細胞","クッパー細胞","肝星細胞","胆管上皮細胞","膵腺房細胞","膵島α細胞","膵島β細胞","膵島δ細胞","胃壁細胞","胃主細胞","杯細胞","パネート細胞","腸管吸収上皮細胞","腸内分泌細胞","M細胞","肺胞I型細胞","肺胞II型細胞","肺胞マクロファージ","線毛上皮細胞","クラブ細胞","足細胞","メサンギウム細胞","尿細管上皮細胞","甲状腺濾胞細胞","傍濾胞細胞","副甲状腺主細胞","クロム親和性細胞","精子","卵母細胞","セルトリ細胞","ライディッヒ細胞","顆粒膜細胞","莢膜細胞","桿体細胞","錐体細胞","網膜色素上皮細胞","有毛細胞","嗅細胞","味細胞","乳腺上皮細胞"],"全細胞小器官":["核","核小体","ミトコンドリア","リボソーム","粗面小胞体","滑面小胞体","小胞体","ゴルジ体","リソソーム","ペルオキシソーム","エンドソーム","初期エンドソーム","後期エンドソーム","中心体","中心小体","分泌小胞","輸送小胞","オートファゴソーム","プロテアソーム","メラノソーム","脂肪滴"],"全細胞構造":["細胞膜","細胞質","細胞質基質","細胞骨格","微小管","アクチンフィラメント","中間径フィラメント","核膜","核膜孔","核ラミナ","核質","クロマチン","染色体","テロメア","セントロメア","ミトコンドリア外膜","ミトコンドリア内膜","クリステ","ミトコンドリア基質","微絨毛","線毛","鞭毛","基底小体","密着結合","接着結合","デスモソーム","ヘミデスモソーム","ギャップ結合"],"全体液":["体液","血液","血漿","血清","リンパ液","組織液","細胞内液","細胞外液","脳脊髄液","滑液","唾液","涙液","汗","胃液","腸液","膵液","胆汁","尿","房水","硝子体液","内リンパ液","外リンパ液","胸水","腹水","心嚢液","精液","羊水","乳汁","粘液","鼻汁（鼻水）","皮脂"],"全血管":["血管","動脈","静脈","毛細血管","細動脈","細静脈","大動脈","上行大動脈","大動脈弓","胸大動脈","腹大動脈","冠状動脈","総頸動脈","内頸動脈","外頸動脈","椎骨動脈","脳底動脈","前大脳動脈","中大脳動脈","後大脳動脈","鎖骨下動脈","腋窩動脈","上腕動脈","橈骨動脈","尺骨動脈","腹腔動脈","肝動脈","脾動脈","腎動脈","上腸間膜動脈","下腸間膜動脈","総腸骨動脈","内腸骨動脈","外腸骨動脈","大腿動脈","膝窩動脈","前脛骨動脈","後脛骨動脈","肺動脈","肺静脈","上大静脈","下大静脈","門脈","肝静脈","腎静脈","内頸静脈","外頸静脈","鎖骨下静脈","腕頭静脈","奇静脈","大伏在静脈","小伏在静脈","大腿静脈","膝窩静脈","リンパ管","毛細リンパ管","胸管"],"全神経":["神経","末梢神経","脳神経","脊髄神経","自律神経","交感神経","副交感神経","感覚神経","運動神経","嗅神経","視神経","動眼神経","滑車神経","三叉神経","外転神経","顔面神経","内耳神経","舌咽神経","迷走神経","副神経","舌下神経","頸神経","胸神経","腰神経","仙骨神経","尾骨神経","横隔神経","腋窩神経","筋皮神経","正中神経","尺骨神経","橈骨神経","大腿神経","閉鎖神経","坐骨神経","脛骨神経","総腓骨神経","浅腓骨神経","深腓骨神経","陰部神経","肋間神経"],"全腱":["腱","アキレス腱","膝蓋腱","大腿四頭筋腱","上腕二頭筋腱","上腕三頭筋腱","棘上筋腱","棘下筋腱","肩甲下筋腱","小円筋腱","長母指屈筋腱","深指屈筋腱","浅指屈筋腱","総指伸筋腱","前脛骨筋腱","後脛骨筋腱","長腓骨筋腱","短腓骨筋腱","長母趾屈筋腱","長趾屈筋腱","長母趾伸筋腱","長趾伸筋腱","腱膜","腱鞘"],"全軟骨":["軟骨","硝子軟骨","弾性軟骨","線維軟骨","関節軟骨","肋軟骨","鼻中隔軟骨","耳介軟骨","甲状軟骨","輪状軟骨","披裂軟骨","喉頭蓋軟骨","気管軟骨","気管支軟骨","半月板","椎間板","関節唇"],"全生体分子":["DNA","RNA","mRNA","tRNA","rRNA","miRNA","タンパク質","アミノ酸","ペプチド","酵素","抗体","ヘモグロビン","ミオグロビン","アルブミン","コラーゲン","エラスチン","ケラチン","アクチン","ミオシン","チューブリン","脂質","リン脂質","コレステロール","中性脂肪","脂肪酸","糖質","グルコース","グリコーゲン","ヒアルロン酸","プロテオグリカン","ATP","ADP","NADH","FAD","ホルモン","インスリン","グルカゴン","アドレナリン","セロトニン","ドーパミン","アセチルコリン","ビタミン","グリシン","アラニン","バリン","ロイシン","イソロイシン","セリン","トレオニン","システイン","メチオニン","アスパラギン酸","グルタミン酸","アスパラギン","グルタミン","リシン","アルギニン","ヒスチジン","フェニルアラニン","チロシン","トリプトファン","プロリン","フィブリン","フィブリノゲン","トロンビン","トロポニン","トロポミオシン","デスミン","ビメンチン","ラミニン","フィブロネクチン","ヘパラン硫酸","コンドロイチン硫酸","ケラタン硫酸","スフィンゴミエリン","セラミド","テストステロン","エストラジオール","プロゲステロン","コルチゾール","メラトニン","オキシトシン","バソプレシン","ヒスタミン","ノルアドレナリン","GABA","クレアチン","クレアチニン","尿素","尿酸","ビリルビン","乳酸","ピルビン酸"],"全関節":["関節","線維性関節","軟骨性関節","滑膜関節","頭蓋縫合","冠状縫合","矢状縫合","ラムダ縫合","鱗状縫合","顎関節","歯槽関節","環椎後頭関節","正中環軸関節","外側環軸関節","椎間関節","椎体間結合","鈎椎関節","肋椎関節","肋骨頭関節","肋横突関節","胸肋関節","肋軟骨結合","胸鎖関節","肩鎖関節","肩関節","肩甲上腕関節","肘関節","腕尺関節","腕橈関節","近位橈尺関節","遠位橈尺関節","橈骨手根関節","手根中央関節","手根間関節","手根中手関節","母指手根中手関節","中手間関節","中手指節関節","手指近位指節間関節","手指遠位指節間関節","母指指節間関節","仙腸関節","恥骨結合","腰仙関節","仙尾関節","股関節","膝関節","大腿脛骨関節","膝蓋大腿関節","近位脛腓関節","遠位脛腓結合","足関節","距腿関節","距骨下関節","距踵舟関節","踵立方関節","横足根関節","楔舟関節","楔間関節","足根中足関節","中足間関節","中足趾節関節","足趾近位趾節間関節","足趾遠位趾節間関節","母趾趾節間関節"],"修復・変性組織":["瘢痕組織","線維性瘢痕","肥厚性瘢痕","ケロイド","肉芽組織","線維化組織","癒着組織","変性組織","壊死組織","炎症組織","石灰化組織","仮骨","線維軟骨性仮骨","骨性仮骨"],"全皮膚・皮膚付属器":["皮膚","表皮","真皮","皮下組織","皮下脂肪","頭皮","角質層","透明層","顆粒層","有棘層","基底層","真皮乳頭層","真皮網状層","毛髪","体毛","産毛","終毛","毛穴","毛包","毛根","毛幹","毛球","毛乳頭","毛母細胞","毛小皮","毛皮質","毛髄質","内毛根鞘","外毛根鞘","立毛筋","皮脂腺","汗腺","エクリン汗腺","アポクリン汗腺","汗管","汗孔","爪","爪甲","爪母","爪床","爪郭","爪半月","爪上皮"],"全眼・視覚器":["目","眼球","眼窩","眼瞼","上眼瞼","下眼瞼","睫毛","眉毛","結膜","眼瞼結膜","眼球結膜","角膜","角膜上皮","角膜実質","角膜内皮","ボーマン膜","デスメ膜","強膜","脈絡膜","虹彩","瞳孔","毛様体","毛様体突起","毛様体筋","水晶体","水晶体嚢","水晶体線維","チン小帯","硝子体","網膜","網膜色素上皮","黄斑","中心窩","視神経乳頭","前房","後房","隅角","線維柱帯","シュレム管","涙腺","涙点","涙小管","涙嚢","鼻涙管","マイボーム腺"],"全鼻・嗅覚器":["鼻","外鼻","鼻尖","鼻翼","鼻背","鼻孔","鼻前庭","鼻毛","鼻腔","鼻中隔","鼻中隔粘膜","鼻粘膜","呼吸上皮","嗅上皮","嗅腺","嗅球","嗅索","上鼻甲介","中鼻甲介","上鼻道","中鼻道","下鼻道","総鼻道","後鼻孔","副鼻腔","上顎洞","前頭洞","篩骨洞","蝶形骨洞","鼻涙管開口部","鼻咽腔"],"全耳・聴覚器・平衡器":["耳","外耳","耳介","耳輪","対耳輪","耳珠","対珠","耳垂","耳甲介","外耳道","耳垢腺","鼓膜","鼓膜緊張部","鼓膜弛緩部","中耳","鼓室","耳小骨","耳管","乳突蜂巣","内耳","骨迷路","膜迷路","蝸牛","蝸牛管","前庭階","鼓室階","基底膜","前庭膜","コルチ器","蓋膜","血管条","らせん神経節","前庭","卵形嚢","球形嚢","半規管","前半規管","後半規管","外側半規管","膨大部","膨大部稜","耳石膜","平衡斑","蝸牛神経","前庭神経"],"全口腔・味覚器":["口","口腔","口唇","上唇","下唇","口角","頬粘膜","口腔粘膜","口腔前庭","口腔底","硬口蓋","軟口蓋","口蓋垂","口蓋弓","舌","舌尖","舌体","舌根","舌背","舌下面","舌小帯","糸状乳頭","茸状乳頭","葉状乳頭","有郭乳頭","味蕾","歯","乳歯","永久歯","切歯","犬歯","小臼歯","大臼歯","智歯","歯冠","歯頸","歯根","歯髄","歯髄腔","根管","根尖","エナメル質","象牙質","セメント質","歯根膜","歯肉","歯肉溝","歯槽骨","唾液腺","耳下腺","顎下腺","舌下腺","小唾液腺","耳下腺管","顎下腺管","舌下腺管"],"全身・体表部位":["人体","頭部","顔","額","こめかみ","頬","顎","頸部","首","肩","胸部","腹部","背中","腰","骨盤部","臀部","会陰","上腕","前腕","手","手掌","手背","指","母指","示指","中指","環指","小指","大腿","太もも","膝","下腿","ふくらはぎ","足","足背","足の裏","足指","踵","腋窩","鼠径部","臍","乳房","乳頭","乳輪"],"全脳・中枢神経構造":["大脳皮質","前頭葉","頭頂葉","側頭葉","後頭葉","島皮質","海馬","扁桃体","基底核","尾状核","被殻","淡蒼球","黒質","赤核","歯状核","脳梁","内包","外包","脳弓","側脳室","第三脳室","第四脳室","脈絡叢","脊髄前角","脊髄後角","白質","灰白質"],"全細胞外基質・膜":["細胞外基質","間質","深筋膜","浅筋膜","軟骨膜","粘膜下層","筋層","外膜","内膜","弾性線維","膠原線維","細網線維"],"全免疫・造血構造":["パイエル板","胸腺皮質","胸腺髄質","脾白髄","脾赤髄","リンパ濾胞","胚中心"],"良性腫瘍":["良性腫瘍","脂肪腫","線維腫","腺腫","乳頭腫","血管腫","リンパ管腫","平滑筋腫","横紋筋腫","骨腫","軟骨腫","神経鞘腫","神経線維腫","髄膜腫","皮膚線維腫","血管脂肪腫","骨軟骨腫","線維腺腫","下垂体腺腫","多形腺腫"],"悪性腫瘍":["悪性腫瘍","癌腫","腺癌","扁平上皮癌","基底細胞癌","尿路上皮癌","小細胞癌","肝細胞癌","腎細胞癌","胃癌","大腸癌","膵癌","肺癌","乳癌","前立腺癌","甲状腺癌","子宮頸癌","子宮体癌","卵巣癌","食道癌","胆管癌","胆嚢癌","膀胱癌","悪性黒色腫","骨肉腫","軟骨肉腫","脂肪肉腫","平滑筋肉腫","横紋筋肉腫","血管肉腫","線維肉腫","滑膜肉腫","ユーイング肉腫","悪性リンパ腫","ホジキンリンパ腫","白血病","急性骨髄性白血病","急性リンパ性白血病","慢性骨髄性白血病","慢性リンパ性白血病","多発性骨髄腫","膠芽腫","神経芽腫","悪性中皮腫","胚細胞腫瘍"],"嚢胞・結節・病変":["粉瘤","表皮嚢腫","ガングリオン","脂腺嚢腫","腎嚢胞","肝嚢胞","卵巣嚢胞","歯根嚢胞","粘液嚢胞","ポリープ","過形成","異形成","結節","肉芽腫","膿瘍","潰瘍","びらん","水疱","血腫","血栓","動脈硬化性プラーク","石灰化物","尿酸結晶","歯石","アミロイド","胆石","尿路結石","壊死巣","梗塞巣"],"疾患・病態（名称分類）":["急性炎症","慢性炎症","関節炎","関節リウマチ","変形性関節症","骨粗鬆症","椎間板ヘルニア","腱炎","腱鞘炎","滑液包炎","筋炎","皮膚炎","アトピー性皮膚炎","接触皮膚炎","乾癬","蕁麻疹","毛包炎","痤瘡","歯周炎","歯肉炎","う蝕","歯髄炎","鼻炎","副鼻腔炎","中耳炎","外耳炎","結膜炎","角膜炎","白内障","緑内障","肺炎","気管支炎","喘息","肺線維症","胃炎","胃潰瘍","十二指腸潰瘍","腸炎","潰瘍性大腸炎","クローン病","肝炎","肝硬変","脂肪肝","膵炎","胆嚢炎","腎炎","膀胱炎","心筋炎","心筋梗塞","心不全","高血圧","糖尿病","脂質異常症","貧血","痛風","甲状腺機能亢進症","甲状腺機能低下症","多発性硬化症","パーキンソン病","アルツハイマー病","末梢神経障害"],"鼻汁・呼吸器分泌物":["水様性鼻汁","漿液性鼻汁","粘性鼻汁","粘膿性鼻汁","膿性鼻汁","血性鼻汁","鼻腔粘液","乾燥鼻汁（鼻くそ）","後鼻漏","気道粘液","気管支分泌液","痰（喀痰）","漿液性痰","粘液性痰","膿性痰","血性痰","肺サーファクタント"],"皮膚・眼・耳の分泌物":["エクリン汗","アポクリン汗","皮脂膜","角栓","耳垢（耳あか）","乾性耳垢","湿性耳垢","眼脂（目やに）","基礎涙液","反射性涙液","マイボーム腺分泌物","涙液脂質層","涙液ムチン層","初乳"],"口腔・消化器分泌物":["漿液性唾液","粘液性唾液","混合唾液","歯肉溝滲出液","胃粘液","胃酸","十二指腸液","小腸粘液","大腸粘液","直腸粘液"],"排泄物・生殖器分泌物":["便（糞便）","硬便","軟便","水様便","胎便","腸内ガス","精漿","前立腺液","精嚢分泌液","尿道球腺液","膣分泌液","頸管粘液","月経血","悪露"],"滲出液・病的分泌物":["漿液性滲出液","線維素性滲出液","膿性滲出液","出血性滲出液","膿","漏出液","創傷滲出液","水疱液","浮腫液","嚢胞内容液","壊死組織液"],"粘液・分泌物構成成分":["ムチン","MUC1","MUC2","MUC5AC","MUC5B","MUC6","MUC7","MUC16","分泌型IgA","リゾチーム","ラクトフェリン","デフェンシン","スクアレン","皮脂ワックスエステル","胆汁酸","ステルコビリン","ウロビリン"],"かゆみ関連物質":["IL-31","IL-4","IL-13","TSLP","トリプターゼ","サブスタンスP","ブラジキニン","プロスタグランジンE2","ロイコトリエン","エンドセリン-1","リゾホスファチジン酸（LPA）"],"かゆみ関連細胞・神経・受容体":["肥満細胞（マスト細胞）","表皮角化細胞","末梢感覚神経","無髄C線維","自由神経終末","ヒスタミンH1受容体","ヒスタミンH4受容体","TRPV1イオンチャネル","TRPA1イオンチャネル"],"哺乳類":["動物","哺乳類","犬","猫","馬","牛","豚","羊","山羊","鹿","猿","ゴリラ","チンパンジー","ウサギ","ネズミ","ハムスター","リス","モグラ","コウモリ","キツネ","タヌキ","クマ","ライオン","トラ","ヒョウ","ゾウ","キリン","カバ","サイ","クジラ","イルカ","アザラシ","ラッコ","カンガルー","コアラ"],"鳥類":["鳥類","スズメ","ハト","カラス","ツバメ","ニワトリ","アヒル","カモ","ガチョウ","ウズラ","フクロウ","ワシ","タカ","ペンギン","ダチョウ","インコ","オウム"],"爬虫類・両生類":["爬虫類","両生類","ヘビ","トカゲ","ヤモリ","イグアナ","カメ","ワニ","カエル","イモリ","サンショウウオ"],"魚類・水生動物":["魚類","サメ","エイ","マグロ","サケ","イワシ","アジ","サバ","タイ","コイ","フナ","メダカ","ウナギ","タコ","イカ","貝類","アサリ","カキ","ホタテ","クラゲ","イソギンチャク","サンゴ","ヒトデ","ウニ","ナマコ","カイメン"],"植物・藻類":["植物","被子植物","裸子植物","シダ植物","コケ植物","藻類","樹木","草本","根","茎","葉","花","果実","種子","花粉","樹皮","木部","師部","イネ","コムギ","トウモロコシ","ダイズ","ジャガイモ","サツマイモ","トマト","キャベツ","レタス","ニンジン","ダイコン","タマネギ","リンゴ","ミカン","バナナ","ブドウ","サクラ","マツ","スギ","ヒノキ","タケ","バラ","タンポポ","ヒマワリ","ワカメ","コンブ","ノリ"],"哺乳類・追加":["ニホンザル","オランウータン","ボノボ","テナガザル","マンドリル","キツネザル","スローロリス","ツパイ","ハリネズミ","トガリネズミ","オオコウモリ","カピバラ","ビーバー","ヤマアラシ","チンチラ","モルモット","ムササビ","モモンガ","ナキウサギ","ノウサギ","オオカミ","コヨーテ","ジャッカル","アライグマ","イタチ","テン","オコジョ","フェレット","カワウソ","アナグマ","スカンク","マングース","ハイエナ","ジャガー","チーター","ピューマ","オオヤマネコ","サーバル","マヌルネコ","ホッキョクグマ","ツキノワグマ","ヒグマ","ジャイアントパンダ","レッサーパンダ","アシカ","セイウチ","ジュゴン","マナティー","シャチ","マッコウクジラ","シロナガスクジラ","ザトウクジラ","スナメリ","バンドウイルカ","オカピ","バク","シマウマ","ロバ","ラクダ","アルパカ","リャマ","ヤク","バイソン","スイギュウ","トナカイ","ヘラジカ","カモシカ","ガゼル","ヌー","インパラ","イノシシ","ワラビー","ウォンバット","タスマニアデビル","オポッサム","カモノハシ","ハリモグラ","アルマジロ","ナマケモノ","アリクイ","センザンコウ"],"鳥類・追加":["ハクセキレイ","ヒヨドリ","ムクドリ","メジロ","ウグイス","シジュウカラ","カワラヒワ","ホオジロ","カケス","ハシブトガラス","ハシボソガラス","キジ","ヤマドリ","七面鳥","ホロホロチョウ","マガモ","カルガモ","オシドリ","ハクチョウ","ガン","カイツブリ","ウ","カワセミ","ヤマセミ","アオサギ","コサギ","ゴイサギ","コウノトリ","トキ","ツル","フラミンゴ","ペリカン","カモメ","ウミネコ","アホウドリ","ミズナギドリ","ウミスズメ","エミュー","ヒクイドリ","キーウィ","ミミズク","ハヤブサ","チョウゲンボウ","トビ","オオタカ","イヌワシ","オオワシ","コンドル","カナリア","文鳥","ハチドリ","キツツキ","アカゲラ","コゲラ","カッコウ","ホトトギス"],"爬虫類・両生類・追加":["アオダイショウ","シマヘビ","ヤマカガシ","マムシ","ハブ","コブラ","ニシキヘビ","ボア","ガラガラヘビ","ウミヘビ","ニホントカゲ","カナヘビ","カメレオン","オオトカゲ","アリゲーター","イリエワニ","イシガメ","クサガメ","ミドリガメ","スッポン","ウミガメ","リクガメ","アマガエル","トノサマガエル","ヒキガエル","ウシガエル","アカガエル","モリアオガエル","オオサンショウウオ","ウーパールーパー","アシナシイモリ"],"魚類・水生動物・追加":["カツオ","サンマ","ブリ","カンパチ","ヒラマサ","スズキ","ヒラメ","カレイ","フグ","アンコウ","タラ","ホッケ","キンメダイ","メバル","カサゴ","ハゼ","ボラ","アユ","イワナ","ヤマメ","ニジマス","マス","ドジョウ","ナマズ","キンギョ","グッピー","ベタ","ネオンテトラ","ピラニア","アロワナ","チョウザメ","シーラカンス","ハイギョ","ジンベエザメ","ホホジロザメ","マンタ","タツノオトシゴ","クマノミ","チョウチョウウオ","ハリセンボン","ウツボ","アナゴ","デンキウナギ","オウムガイ","アワビ","サザエ","シジミ","ハマグリ","ムール貝","ホヤ","フジツボ","オキアミ","ザリガニ","ロブスター","シャコ","カブトガニ"],"植物・藻類追加":["アカマツ","クロマツ","カラマツ","モミ","トウヒ","イチョウ","ソテツ","クスノキ","ケヤキ","ブナ","ナラ","カシ","シイ","クリ","クルミ","カエデ","ポプラ","ヤナギ","シラカバ","ユーカリ","アカシア","オリーブ","ヤシ","ココヤシ","アブラヤシ","サボテン","アロエ","リュウゼツラン","ラベンダー","ミント","バジル","ローズマリー","シソ","パセリ","セロリ","ホウレンソウ","コマツナ","ハクサイ","ブロッコリー","カリフラワー","キュウリ","ナス","ピーマン","カボチャ","スイカ","メロン","イチゴ","モモ","ナシ","ウメ","サクランボ","キウイ","パイナップル","マンゴー","アボカド","レモン","ユズ","グレープフルーツ","オレンジ","チャ","コーヒーノキ","カカオ","サトウキビ","ソバ","オオムギ","ライムギ","エンバク","アワ","キビ","ヒエ","ゴマ","ラッカセイ","エンドウ","インゲン","アズキ","ソラマメ","レンコン","ゴボウ","ヤマイモ","サトイモ","ショウガ","ニンニク","ネギ","ニラ","ワサビ","ハス","スイレン","アサガオ","ユリ","チューリップ","キク","アジサイ","ツツジ","ツバキ","サザンカ","スミレ","スイセン","ラン","コスモス","カーネーション","シロツメクサ","ヨモギ","スギナ","ワラビ","ゼンマイ","イワヒバ","ミズゴケ","ゼニゴケ","クロレラ","アオサ","アオノリ","ヒジキ","モズク","テングサ","珪藻","渦鞭毛藻","ミドリムシ"],"昆虫・節足動物":["昆虫","節足動物","クモ","サソリ","ヤスデ","ダンゴムシ","エビ","カニ","ミジンコ","アリ","ハチ","チョウ","ガ","トンボ","セミ","バッタ","コオロギ","カマキリ","カブトムシ","クワガタ","テントウムシ"],"昆虫・ダニ・その他節足動物追加":["アゲハ","モンシロチョウ","モンキチョウ","オオムラサキ","アサギマダラ","カイコ","スズメガ","ヤママユ","ミノガ","アキアカネ","シオカラトンボ","オニヤンマ","ギンヤンマ","アブラゼミ","ミンミンゼミ","クマゼミ","ヒグラシ","ツクツクボウシ","ショウリョウバッタ","トノサマバッタ","イナゴ","キリギリス","スズムシ","マツムシ","ケラ","ナナフシ","ハサミムシ","アメンボ","タガメ","ゲンゴロウ","ミズカマキリ","タマムシ","ホタル","オサムシ","ミツバチ","クマバチ","マルハナバチ","ジョロウグモ","コガネグモ","ハエトリグモ","アシダカグモ","タランチュラ"],"その他無脊椎動物":["ミミズ","プラナリア","カタツムリ","ナメクジ"],"寄生虫・その他無脊椎動物追加":["クマムシ","ワムシ","ゴカイ","イソメ","ユムシ","ホシムシ","ヒモムシ","ウミウシ","クリオネ","ウミユリ","クモヒトデ","ミズクラゲ","エチゼンクラゲ"],"毛髪・毛髪色素":["黒髪","白髪","灰色毛","色素を失った毛髪","色素が減少した毛髪","キューティクル","コルテックス","メデュラ","メラニン","ユーメラニン","フェオメラニン","メラノサイト","メラノソーム","チロシナーゼ"],"有用微生物":["乳酸菌","納豆菌","枯草菌","ビフィズス菌","酢酸菌","麹菌","白麹菌","黒麹菌","黄麹菌","パン酵母","清酒酵母","ワイン酵母","ビール酵母","白カビ","青カビ","ラクトバチルス・アシドフィルス","ラクトプランチバチルス・プランタルム","ラクトコッカス・ラクティス","ストレプトコッカス・サーモフィルス","ビフィドバクテリウム・ロンガム","サッカロミセス・セレビシエ"],"野菜・香草":["アスパラガス","アーティチョーク","ルッコラ","クレソン","エンダイブ","チコリ","ケール","芽キャベツ","コールラビ","フェンネル","ディル","チャービル","タラゴン","オレガノ","タイム","セージ","レモングラス","パクチー","ミョウガ","フキ","ウド","タラノキ","ヤーコン","キクイモ","オクラ","ゴーヤ","ズッキーニ","ヘチマ","トウガン","ハヤトウリ","クワイ","ユリ根"],"果樹・熱帯植物":["ライチ","ランブータン","マンゴスチン","ドリアン","ジャックフルーツ","パッションフルーツ","ドラゴンフルーツ","グアバ","アセロラ","フェイジョア","ポポー","アケビ","ザクロ","イチジク","ビワ","ナツメ","カリン","ブルーベリー","ラズベリー","ブラックベリー","クランベリー","カシス","グーズベリー","マルベリー","ピスタチオ","アーモンド","カシューナッツ","マカダミア","ブラジルナッツ"],"菌類・食用きのこ":["シイタケ","エノキタケ","ブナシメジ","ホンシメジ","マイタケ","エリンギ","ナメコ","マッシュルーム","ヒラタケ","キクラゲ","シロキクラゲ","マツタケ","ポルチーニ","アミガサタケ","トリュフ","タモギタケ","ヤマブシタケ"],"海洋生物追加":["アオウミガメ","タイマイ","アカウミガメ","オサガメ","イッカク","シロイルカ","ミンククジラ","ナガスクジラ","ウバザメ","アオザメ","シュモクザメ","オニイトマキエイ","シビレエイ","リュウグウノツカイ","マンボウ","クサフグ","トラフグ","カワハギ","ウマヅラハギ","ホウボウ","キジハタ","クエ","マハタ","イシダイ","クロダイ","マダイ","チダイ","イトヨリダイ","アカムツ","ハタハタ","シシャモ","ワカサギ","アマゴ","イトウ","ウグイ","オイカワ","カワムツ","モツゴ","タナゴ","シマドジョウ","ギギ","カジカ","トビハゼ","ムツゴロウ","マゴチ","マコガレイ","イシガレイ","アカエイ"],"観葉植物・花卉":["モンステラ","ポトス","フィカス・ウンベラータ","ガジュマル","パキラ","ドラセナ","サンスベリア","アグラオネマ","ディフェンバキア","カラテア","マランタ","アロカシア","クワズイモ","シェフレラ","アレカヤシ","テーブルヤシ","シュロチク","オリヅルラン","アスプレニウム","ビカクシダ","アジアンタム","ネフロレピス","ペペロミア","ベゴニア","アンスリウム","スパティフィラム","シクラメン","プリムラ","パンジー","ビオラ","ペチュニア","サフィニア","マリーゴールド","ジニア","ダリア","ガーベラ","トルコギキョウ","キンギョソウ","ストック","フリージア","ラナンキュラス","アネモネ","ヒヤシンス","ムスカリ","クロッカス","スノードロップ","アマリリス","グラジオラス","カンナ","アガパンサス","アリウム","デルフィニウム","ルピナス","ジギタリス","ホリホック","クレマチス","ブーゲンビリア","ハイビスカス","プルメリア","ジャスミン","クチナシ","キンモクセイ","ジンチョウゲ","ミモザ","ゼラニウム","セダム","エケベリア","ハオルチア","アガベ","リトープス","コノフィツム"],"頭頸部・顔面詳細":["帽状腱膜","頭皮疎性結合組織","頭蓋骨膜","側頭筋膜","耳下腺咬筋筋膜","頬脂肪体","眼窩脂肪","鼻根","鼻柱","人中","赤唇","オトガイ","鼻唇溝","側頭窩","側頭下窩","翼口蓋窩","前頭洞口","梨状口","大後頭孔","視神経管","上眼窩裂","下眼窩裂","正円孔","卵円孔","棘孔","頸静脈孔","舌下神経管","内耳道","茎乳突孔","頸動脈管","破裂孔","乳様突起","茎状突起","翼状突起","鶏冠","篩板","トルコ鞍","下垂体窩","斜台","後頭顆","下顎頭","下顎頸","筋突起","下顎枝","下顎角","下顎管","オトガイ孔","下顎孔","眼窩下孔","眼窩上切痕","顎関節円板","顎関節包","外側靭帯","蝶下顎靭帯","茎突下顎靭帯","頸動脈鞘","頸筋膜","椎前筋膜","気管前筋膜","咽頭後間隙","頸動脈洞","頸動脈小体"],"頭頸部筋詳細":["皺眉筋","鼻根筋","鼻筋","鼻中隔下制筋","上唇鼻翼挙筋","上唇挙筋","口角挙筋","笑筋","口角下制筋","下唇下制筋","オトガイ筋","前耳介筋","上耳介筋","後耳介筋","上縦舌筋","下縦舌筋","横舌筋","垂直舌筋","口蓋舌筋","口蓋咽頭筋","口蓋帆張筋","口蓋帆挙筋","口蓋垂筋","上咽頭収縮筋","中咽頭収縮筋","下咽頭収縮筋","茎突咽頭筋","耳管咽頭筋","輪状甲状筋","後輪状披裂筋","外側輪状披裂筋","甲状披裂筋","声帯筋","横披裂筋","斜披裂筋","披裂喉頭蓋筋","頭長筋","頸長筋","前頭直筋","外側頭直筋","大後頭直筋","小後頭直筋","上頭斜筋","下頭斜筋","前斜角筋","中斜角筋","後斜角筋","頭半棘筋","頸半棘筋","頭最長筋","頸最長筋"],"脳・神経解剖詳細":["中心前回","中心後回","上前頭回","中前頭回","下前頭回","直回","眼窩回","帯状回","海馬傍回","鉤","紡錘状回","舌状回","楔部","楔前部","上頭頂小葉","下頭頂小葉","縁上回","角回","上側頭回","中側頭回","下側頭回","横側頭回","中心溝","外側溝","頭頂後頭溝","鳥距溝","帯状溝","上側頭溝","下側頭溝","前頭極","側頭極","後頭極","運動野","体性感覚野","一次視覚野","一次聴覚野","前頭前野","ブローカ野","ウェルニッケ野","歯状回","海馬台","海馬CA1","海馬CA2","海馬CA3","海馬CA4","側坐核","前障","視床下核","視床前核","視床背内側核","外側膝状体","内側膝状体","視床枕","視交叉上核","視索上核","室傍核","弓状核","乳頭体","漏斗","下垂体前葉","下垂体後葉","下垂体中間葉","小脳虫部","小脳半球","小脳扁桃","片葉","小節","前葉（小脳）","後葉（小脳）","室頂核","球状核","栓状核","上小脳脚","中小脳脚","下小脳脚","上丘","下丘","大脳脚","中脳水道","橋核","青斑核","縫線核","孤束核","疑核","迷走神経背側核","下オリーブ核","錐体","錐体交叉","薄束核","楔状束核","網様体","透明中隔","前交連","後交連","脳梁膝","脳梁体","脳梁膨大","放線冠","視放線","聴放線","皮質脊髄路","皮質核路","脊髄視床路","内側毛帯","外側毛帯","内側縦束","くも膜顆粒","くも膜下腔","硬膜下腔","大脳鎌","小脳テント","大槽","橋槽","脚間槽","視交叉槽","室間孔","第四脳室正中口","第四脳室外側口"],"眼・耳・鼻詳細":["瞳孔括約筋","瞳孔散大筋","虹彩実質","虹彩色素上皮","角膜輪部","強膜岬","上強膜","テノン嚢","眼窩隔膜","瞼板","上瞼板筋","下瞼板筋","涙丘","半月ひだ","結膜円蓋","ツァイス腺","モル腺","涙腺眼窩部","涙腺眼瞼部","網膜神経線維層","網膜神経節細胞層","内網状層","内顆粒層","外網状層","外顆粒層","外境界膜","内境界膜","視細胞層","網膜双極細胞","網膜水平細胞","網膜アマクリン細胞","網膜神経節細胞","ミュラー細胞","視交叉","視索","中心網膜動脈","中心網膜静脈","耳輪脚","舟状窩","三角窩","耳甲介腔","耳甲介艇","珠間切痕","鼓膜臍","ツチ骨頭","ツチ骨柄","キヌタ骨体","キヌタ骨長脚","キヌタ骨短脚","アブミ骨底","前庭窓","蝸牛窓","鼓膜張筋","アブミ骨筋","耳管軟骨","耳管咽頭口","耳管鼓室口","蝸牛軸","骨らせん板","らせん靭帯","内有毛細胞","外有毛細胞","ダイテルス細胞","ヘンゼン細胞","柱細胞","内リンパ嚢","内リンパ管","前庭神経節","耳石","鼻翼軟骨","外側鼻軟骨","小鼻翼軟骨","鼻中隔軟骨膜","下鼻甲介粘膜","嗅裂","蝶篩陥凹","半月裂孔","篩骨胞","篩骨漏斗","キーゼルバッハ部位","嗅神経線維","嗅覚支持細胞","嗅覚基底細胞"],"口腔・咽喉詳細":["上咽頭","中咽頭","下咽頭","口蓋扁桃","咽頭扁桃","舌扁桃","耳管扁桃","ワルダイエル咽頭輪","扁桃陰窩","口蓋舌弓","口蓋咽頭弓","舌盲孔","舌分界溝","舌正中溝","舌中隔","味孔","味覚受容細胞","舌下ひだ","舌下小丘","歯間乳頭","遊離歯肉","付着歯肉","歯肉上皮","接合上皮","歯槽頂","歯槽硬線","象牙細管","象牙芽細胞","エナメル芽細胞","セメント芽細胞","歯髄角","根尖孔","歯根分岐部","唾液腺腺房","介在部導管","線条部導管","喉頭前庭","喉頭室","声帯","仮声帯","声帯靭帯","声門","声門裂","声門下腔","喉頭蓋","喉頭蓋谷","梨状陥凹","披裂喉頭蓋ひだ","小角軟骨","楔状軟骨","甲状舌骨膜","輪状甲状膜","輪状甲状関節","輪状披裂関節"],"胸部・心臓・肺詳細":["右心房","左心房","右心室","左心室","心房中隔","心室中隔","心尖","心底","右心耳","左心耳","三尖弁","僧帽弁","大動脈弁","肺動脈弁","腱索","乳頭筋","肉柱","櫛状筋","卵円窩","冠状静脈洞","洞房結節","房室結節","ヒス束","右脚","左脚","プルキンエ線維","心内膜","心外膜","心膜腔","線維性心膜","漿液性心膜","右冠状動脈","左冠状動脈","前下行枝","回旋枝","後下行枝","肺尖","肺底","肺門","右肺上葉","右肺中葉","右肺下葉","左肺上葉","左肺下葉","舌区","肺小葉","肺腺房","主気管支","葉気管支","区域気管支","終末細気管支","呼吸細気管支","肺胞管","肺胞嚢","肺胞中隔","臓側胸膜","壁側胸膜","胸膜腔","肋骨横隔洞","縦隔","前縦隔","中縦隔","後縦隔","上縦隔","横隔膜腱中心","大動脈裂孔","食道裂孔","大静脈孔"],"腹部・消化器詳細":["食道粘膜","食道括約筋","噴門","胃底","胃体","胃角","幽門前庭","幽門管","幽門括約筋","胃小窩","胃腺","胃粘膜","胃大彎","胃小彎","十二指腸球部","大十二指腸乳頭","小十二指腸乳頭","輪状ひだ","腸絨毛","腸陰窩","乳び管","回盲弁","結腸ひも","結腸膨起","腹膜垂","直腸膨大部","肛門管","歯状線","肛門柱","内肛門括約筋","肝右葉","肝左葉","尾状葉","方形葉","肝門","肝小葉","中心静脈","肝類洞","ディッセ腔","毛細胆管","肝管","右肝管","左肝管","総肝管","胆嚢管","胆嚢底","胆嚢体","胆嚢頸","膵頭","膵体","膵尾","膵鉤状突起","主膵管","副膵管","ランゲルハンス島","オッディ括約筋","大網","小網","網嚢","肝鎌状間膜","肝円索","脾門","脾柱","脾洞"],"泌尿・生殖・内分泌詳細":["腎被膜","腎柱","腎錐体","腎乳頭","小腎杯","大腎杯","腎門","腎洞","ネフロン","腎小体","糸球体","ボーマン嚢","近位尿細管","ヘンレ係蹄","遠位尿細管","集合管","緻密斑","傍糸球体細胞","輸入細動脈","輸出細動脈","膀胱三角","膀胱頂","膀胱底","膀胱頸","排尿筋","内尿道括約筋","尿管口","内尿道口","外尿道口","副腎皮質","副腎髄質","球状層","束状層","網状層","甲状腺右葉","甲状腺左葉","甲状腺峡部","甲状腺濾胞","甲状腺コロイド","精細管","精巣網","精巣輸出管","精巣白膜","精索","精管膨大部","射精管","前立腺移行域","前立腺辺縁域","前立腺中心域","陰茎海綿体","尿道海綿体","亀頭","包皮","陰嚢","卵巣皮質","卵巣髄質","原始卵胞","一次卵胞","二次卵胞","成熟卵胞","黄体","白体","卵管采","卵管漏斗","卵管膨大部","卵管峡部","子宮底","子宮体","子宮筋層","子宮外膜","子宮頸管","内子宮口","外子宮口","膣円蓋","大陰唇","小陰唇","陰核","前庭球","大前庭腺","小前庭腺","乳腺小葉","乳管","乳腺腺房"],"四肢・体幹詳細":["肩峰","烏口突起","肩甲棘","肩甲切痕","関節窩","上腕骨頭","大結節","小結節","結節間溝","上腕骨小頭","上腕骨滑車","内側上顆","外側上顆","肘頭","橈骨頭","橈骨茎状突起","尺骨茎状突起","手根管","ギヨン管","手掌腱膜","伸筋支帯","屈筋支帯","母指球","小指球","三角線維軟骨複合体","橈骨粗面","腸骨稜","上前腸骨棘","下前腸骨棘","上後腸骨棘","下後腸骨棘","坐骨結節","坐骨棘","寛骨臼","閉鎖孔","大腿骨頸","大転子","小転子","粗線","大腿骨内側顆","大腿骨外側顆","脛骨粗面","脛骨内側顆","脛骨外側顆","腓骨頭","内果","外果","踵骨隆起","足根管","足底腱膜","腸脛靭帯","内側半月板","外側半月板","膝蓋下脂肪体","膝蓋上嚢","肩峰下滑液包","肘頭滑液包","膝蓋前滑液包","鵞足","腹直筋鞘","白線","鼠径管","鼠径靭帯","深鼠径輪","浅鼠径輪","胸腰筋膜","骨盤底筋膜","会陰膜"],"頭頸部血管・神経・リンパ詳細":["上甲状腺動脈","舌動脈","顔面動脈","後頭動脈","後耳介動脈","浅側頭動脈","顎動脈","上行咽頭動脈","中硬膜動脈","眼動脈","前交通動脈","後交通動脈","上小脳動脈","前下小脳動脈","後下小脳動脈","上矢状静脈洞","下矢状静脈洞","直静脈洞","横静脈洞","S状静脈洞","海綿静脈洞","上錐体静脈洞","下錐体静脈洞","顔面静脈","舌静脈","前頸静脈","眼神経","上顎神経","下顎神経","三叉神経節","毛様体神経節","翼口蓋神経節","耳神経節","顎下神経節","膝神経節","眼窩上神経","眼窩下神経","鼻毛様体神経","涙腺神経","前頭神経","下歯槽神経","舌神経","頬神経","耳介側頭神経","オトガイ神経","大錐体神経","鼓索神経","上喉頭神経","反回神経","頸神経叢","大後頭神経","小後頭神経","大耳介神経","頸横神経","鎖骨上神経","上頸神経節","中頸神経節","星状神経節","後頭リンパ節","耳介前リンパ節","耳介後リンパ節","顎下リンパ節","オトガイ下リンパ節","咽頭後リンパ節","浅頸リンパ節","深頸リンパ節","鎖骨上リンパ節"],"永久歯個別名称":["永久歯・上顎右中切歯","永久歯・上顎右側切歯","永久歯・上顎右犬歯","永久歯・上顎右第一小臼歯","永久歯・上顎右第二小臼歯","永久歯・上顎右第一大臼歯","永久歯・上顎右第二大臼歯","永久歯・上顎右第三大臼歯","永久歯・上顎左中切歯","永久歯・上顎左側切歯","永久歯・上顎左犬歯","永久歯・上顎左第一小臼歯","永久歯・上顎左第二小臼歯","永久歯・上顎左第一大臼歯","永久歯・上顎左第二大臼歯","永久歯・上顎左第三大臼歯","永久歯・下顎右中切歯","永久歯・下顎右側切歯","永久歯・下顎右犬歯","永久歯・下顎右第一小臼歯","永久歯・下顎右第二小臼歯","永久歯・下顎右第一大臼歯","永久歯・下顎右第二大臼歯","永久歯・下顎右第三大臼歯","永久歯・下顎左中切歯","永久歯・下顎左側切歯","永久歯・下顎左犬歯","永久歯・下顎左第一小臼歯","永久歯・下顎左第二小臼歯","永久歯・下顎左第一大臼歯","永久歯・下顎左第二大臼歯","永久歯・下顎左第三大臼歯"],"乳歯個別名称":["乳歯・上顎右中切歯","乳歯・上顎右側切歯","乳歯・上顎右犬歯","乳歯・上顎右第一乳臼歯","乳歯・上顎右第二乳臼歯","乳歯・上顎左中切歯","乳歯・上顎左側切歯","乳歯・上顎左犬歯","乳歯・上顎左第一乳臼歯","乳歯・上顎左第二乳臼歯","乳歯・下顎右中切歯","乳歯・下顎右側切歯","乳歯・下顎右犬歯","乳歯・下顎右第一乳臼歯","乳歯・下顎右第二乳臼歯","乳歯・下顎左中切歯","乳歯・下顎左側切歯","乳歯・下顎左犬歯","乳歯・下顎左第一乳臼歯","乳歯・下顎左第二乳臼歯"],"全身動脈分枝":["胸肩峰動脈","外側胸動脈","肩甲下動脈","胸背動脈","肩甲回旋動脈","前上腕回旋動脈","後上腕回旋動脈","上腕深動脈","上尺側側副動脈","下尺側側副動脈","橈側反回動脈","尺側反回動脈","総骨間動脈","前骨間動脈","後骨間動脈","浅掌動脈弓","深掌動脈弓","総掌側指動脈","固有掌側指動脈","母指主動脈","内胸動脈","筋横隔動脈","上腹壁動脈","下腹壁動脈","後肋間動脈","腰動脈","上横隔動脈","下横隔動脈","左胃動脈","右胃動脈","胃十二指腸動脈","右胃大網動脈","左胃大網動脈","短胃動脈","総肝動脈","固有肝動脈","胆嚢動脈","上膵十二指腸動脈","下膵十二指腸動脈","空腸動脈","回腸動脈","回結腸動脈","右結腸動脈","中結腸動脈","左結腸動脈","S状結腸動脈","上直腸動脈","中直腸動脈","下直腸動脈","上副腎動脈","中副腎動脈","下副腎動脈","精巣動脈","卵巣動脈","腸腰動脈","外側仙骨動脈","上殿動脈","下殿動脈","閉鎖動脈","内陰部動脈","子宮動脈","膣動脈","上膀胱動脈","下膀胱動脈","大腿深動脈","内側大腿回旋動脈","外側大腿回旋動脈","下行膝動脈","上内側膝動脈","上外側膝動脈","下内側膝動脈","下外側膝動脈","中膝動脈","腓骨動脈","足背動脈","内側足底動脈","外側足底動脈","足底動脈弓","弓状動脈","背側中足動脈","足底中足動脈"],"全身静脈分枝":["橈側皮静脈","尺側皮静脈","肘正中皮静脈","前腕正中皮静脈","上腕静脈","橈骨静脈","尺骨静脈","腋窩静脈","胸背静脈","内胸静脈","半奇静脈","副半奇静脈","肋間静脈","腰静脈","上行腰静脈","上腸間膜静脈","下腸間膜静脈","脾静脈","左胃静脈","右胃静脈","胆嚢静脈","副腎静脈","精巣静脈","卵巣静脈","総腸骨静脈","内腸骨静脈","外腸骨静脈","上殿静脈","下殿静脈","閉鎖静脈","内陰部静脈","子宮静脈","膀胱静脈叢","前立腺静脈叢","子宮静脈叢","直腸静脈叢","大腿深静脈","前脛骨静脈","後脛骨静脈","腓骨静脈","足背静脈弓","足底静脈弓"],"全身末梢神経詳細":["腕神経叢","腰神経叢","仙骨神経叢","尾骨神経叢","肩甲背神経","長胸神経","肩甲上神経","鎖骨下筋神経","外側胸筋神経","内側胸筋神経","上肩甲下神経","下肩甲下神経","胸背神経","内側上腕皮神経","内側前腕皮神経","外側前腕皮神経","後上腕皮神経","後前腕皮神経","浅橈骨神経","深橈骨神経","後骨間神経","前骨間神経","総掌側指神経","固有掌側指神経","腸骨下腹神経","腸骨鼠径神経","陰部大腿神経","外側大腿皮神経","伏在神経","上殿神経","下殿神経","後大腿皮神経","梨状筋神経","内閉鎖筋神経","大腿方形筋神経","腓腹神経","内側腓腹皮神経","外側腓腹皮神経","内側足底神経","外側足底神経","内側踵骨枝","骨盤内臓神経","大内臓神経","小内臓神経","最小内臓神経","腰内臓神経","腹腔神経叢","上腸間膜神経叢","下腸間膜神経叢","上腹神経叢","下腹神経叢","腹腔神経節","大動脈腎神経節","脊髄神経節","交感神経幹","白交通枝","灰白交通枝"],"全身リンパ詳細":["腋窩リンパ節","胸筋リンパ節","肩甲下リンパ節","外側腋窩リンパ節","中心腋窩リンパ節","尖腋窩リンパ節","肘リンパ節","胸骨傍リンパ節","肋間リンパ節","気管気管支リンパ節","気管傍リンパ節","気管分岐下リンパ節","肺門リンパ節","縦隔リンパ節","胃リンパ節","肝リンパ節","膵脾リンパ節","腹腔リンパ節","上腸間膜リンパ節","下腸間膜リンパ節","傍大動脈リンパ節","総腸骨リンパ節","内腸骨リンパ節","外腸骨リンパ節","仙骨リンパ節","浅鼠径リンパ節","深鼠径リンパ節","膝窩リンパ節","乳び槽","右リンパ本幹","頸リンパ本幹","鎖骨下リンパ本幹","気管支縦隔リンパ本幹","腰リンパ本幹","腸リンパ本幹","リンパ管弁"],"筋骨格追加":["胸半棘筋","胸最長筋","頸腸肋筋","胸腸肋筋","腰腸肋筋","胸棘筋","頸棘筋","肋骨挙筋","肋下筋","胸横筋","上後鋸筋","下後鋸筋","錐体筋","短掌筋","尺側手根伸筋腱","橈側手根屈筋腱","尺側手根屈筋腱","長掌筋腱","長橈側手根伸筋腱","短橈側手根伸筋腱","長母指外転筋腱","短母指伸筋腱","長母指伸筋腱","示指伸筋腱","小指伸筋腱","大腿筋膜","下腿筋膜","上腕筋膜","前腕筋膜","腸腰筋腱","大殿筋腱","中殿筋腱","小殿筋腱","長内転筋腱","半腱様筋腱","半膜様筋腱","大腿二頭筋腱","縫工筋腱","薄筋腱","膝窩筋腱","第三腓骨筋腱","足底筋腱","烏口上腕筋腱","肩甲下滑液包","三角筋下滑液包","腸恥滑液包","大転子滑液包","坐骨滑液包","鵞足滑液包","深膝蓋下滑液包","浅膝蓋下滑液包","踵骨後滑液包","上横肩甲靭帯","下横肩甲靭帯","横上腕靭帯","上関節上腕靭帯","中関節上腕靭帯","下関節上腕靭帯","方形靭帯","前仙尾靭帯","後仙尾靭帯","膝横靭帯","前半月大腿靭帯","後半月大腿靭帯","斜膝窩靭帯","弓状膝窩靭帯","二分靭帯","底側踵舟靭帯","背側距舟靭帯"],"細胞・組織追加":["プルキンエ細胞","小脳顆粒細胞","錐体細胞（大脳皮質）","バスケット細胞","星状細胞（小脳）","ゴルジ細胞","運動ニューロン","介在ニューロン","感覚ニューロン","衛星膠細胞","脈絡叢上皮細胞","嗅神経受容細胞","角膜実質細胞","角膜内皮細胞","水晶体上皮細胞","毛様体上皮細胞","虹彩色素細胞","筋上皮細胞","漿液腺細胞","粘液腺細胞","線毛細胞","基底細胞","神経内分泌細胞","腸クロム親和性細胞","胃G細胞","胃D細胞","胃ECL細胞","肝胆管細胞","膵管細胞","膵島PP細胞","膵島ε細胞","集合管主細胞","集合管介在細胞","尿路上皮傘細胞","精祖細胞","一次精母細胞","二次精母細胞","精子細胞","卵丘細胞","栄養膜細胞","合胞体栄養膜","細胞性栄養膜","脱落膜細胞","骨格筋I型線維","骨格筋IIa型線維","骨格筋IIx型線維","筋紡錘","核袋線維","核鎖線維","ゴルジ腱器官","パチニ小体","マイスナー小体","ルフィニ終末","メルケル触盤","ランビエ絞輪","髄鞘","軸索","樹状突起","シナプス前膜","シナプス後膜","シナプス小胞","神経筋接合部","基底板","網状板","血液脳関門","血液網膜関門","血液精巣関門"],"左右別解剖構造":["左前頭筋","右前頭筋","左後頭筋","右後頭筋","左眼輪筋","右眼輪筋","左頬筋","右頬筋","左大頬骨筋","右大頬骨筋","左小頬骨筋","右小頬骨筋","左咬筋","右咬筋","左側頭筋","右側頭筋","左内側翼突筋","右内側翼突筋","左外側翼突筋","右外側翼突筋","左胸鎖乳突筋","右胸鎖乳突筋","左斜角筋","右斜角筋","左広頸筋","右広頸筋","左僧帽筋","右僧帽筋","左広背筋","右広背筋","左大菱形筋","右大菱形筋","左小菱形筋","右小菱形筋","左肩甲挙筋","右肩甲挙筋","左大胸筋","右大胸筋","左小胸筋","右小胸筋","左前鋸筋","右前鋸筋","左鎖骨下筋","右鎖骨下筋","左三角筋","右三角筋","左棘上筋","右棘上筋","左棘下筋","右棘下筋","左小円筋","右小円筋","左大円筋","右大円筋","左肩甲下筋","右肩甲下筋","左上腕二頭筋","右上腕二頭筋","左上腕三頭筋","右上腕三頭筋","左上腕筋","右上腕筋","左烏口腕筋","右烏口腕筋","左腕橈骨筋","右腕橈骨筋","左円回内筋","右円回内筋","左方形回内筋","右方形回内筋","左回外筋","右回外筋","左橈側手根屈筋","右橈側手根屈筋","左尺側手根屈筋","右尺側手根屈筋","左長掌筋","右長掌筋","左浅指屈筋","右浅指屈筋","左深指屈筋","右深指屈筋","左長母指屈筋","右長母指屈筋","左総指伸筋","右総指伸筋","左示指伸筋","右示指伸筋","左小指伸筋","右小指伸筋","左長橈側手根伸筋","右長橈側手根伸筋","左短橈側手根伸筋","右短橈側手根伸筋","左尺側手根伸筋","右尺側手根伸筋","左長母指伸筋","右長母指伸筋","左短母指伸筋","右短母指伸筋","左長母指外転筋","右長母指外転筋","左短母指外転筋","右短母指外転筋","左短母指屈筋","右短母指屈筋","左母指対立筋","右母指対立筋","左母指内転筋","右母指内転筋","左小指外転筋","右小指外転筋","左小指対立筋","右小指対立筋","左短小指屈筋","右短小指屈筋","左虫様筋","右虫様筋","左背側骨間筋","右背側骨間筋","左掌側骨間筋","右掌側骨間筋","左外肋間筋","右外肋間筋","左内肋間筋","右内肋間筋","左最内肋間筋","右最内肋間筋","左外腹斜筋","右外腹斜筋","左内腹斜筋","右内腹斜筋","左腰方形筋","右腰方形筋","左脊柱起立筋","右脊柱起立筋","左腸肋筋","右腸肋筋","左最長筋","右最長筋","左棘筋","右棘筋","左多裂筋","右多裂筋","左回旋筋","右回旋筋","左半棘筋","右半棘筋","左頭板状筋","右頭板状筋","左頸板状筋","右頸板状筋","左大腰筋","右大腰筋","左小腰筋","右小腰筋","左腸骨筋","右腸骨筋","左大殿筋","右大殿筋","左中殿筋","右中殿筋","左小殿筋","右小殿筋","左梨状筋","右梨状筋","左内閉鎖筋","右内閉鎖筋","左外閉鎖筋","右外閉鎖筋","左上双子筋","右上双子筋","左下双子筋","右下双子筋","左大腿方形筋","右大腿方形筋","左縫工筋","右縫工筋","左大腿直筋","右大腿直筋","左外側広筋","右外側広筋","左内側広筋","右内側広筋","左中間広筋","右中間広筋","左大腿二頭筋","右大腿二頭筋","左半腱様筋","右半腱様筋","左半膜様筋","右半膜様筋","左長内転筋","右長内転筋","左短内転筋","右短内転筋","左大内転筋","右大内転筋","左薄筋","右薄筋","左恥骨筋","右恥骨筋","左前脛骨筋","右前脛骨筋","左後脛骨筋","右後脛骨筋","左長腓骨筋","右長腓骨筋","左短腓骨筋","右短腓骨筋","左腓腹筋","右腓腹筋","左ヒラメ筋","右ヒラメ筋","左足底筋","右足底筋","左膝窩筋","右膝窩筋","左長趾屈筋","右長趾屈筋","左長母趾屈筋","右長母趾屈筋","左長趾伸筋","右長趾伸筋","左長母趾伸筋","右長母趾伸筋","左短趾伸筋","右短趾伸筋","左短母趾伸筋","右短母趾伸筋","左短趾屈筋","右短趾屈筋","左短母趾屈筋","右短母趾屈筋","左母趾外転筋","右母趾外転筋","左母趾内転筋","右母趾内転筋","左足底方形筋","右足底方形筋","左足底骨間筋","右足底骨間筋","左上直筋","右上直筋","左下直筋","右下直筋","左内直筋","右内直筋","左外直筋","右外直筋","左上斜筋","右上斜筋","左下斜筋","右下斜筋","左上眼瞼挙筋","右上眼瞼挙筋","左顎二腹筋","右顎二腹筋","左皺眉筋","右皺眉筋","左鼻根筋","右鼻根筋","左鼻筋","右鼻筋","左鼻中隔下制筋","右鼻中隔下制筋","左上唇鼻翼挙筋","右上唇鼻翼挙筋","左上唇挙筋","右上唇挙筋","左口角挙筋","右口角挙筋","左笑筋","右笑筋","左口角下制筋","右口角下制筋","左下唇下制筋","右下唇下制筋","左オトガイ筋","右オトガイ筋","左前耳介筋","右前耳介筋","左上耳介筋","右上耳介筋","左後耳介筋","右後耳介筋","左口蓋咽頭筋","右口蓋咽頭筋","左口蓋帆張筋","右口蓋帆張筋","左口蓋帆挙筋","右口蓋帆挙筋","左茎突咽頭筋","右茎突咽頭筋","左耳管咽頭筋","右耳管咽頭筋","左輪状甲状筋","右輪状甲状筋","左声帯筋","右声帯筋","左披裂喉頭蓋筋","右披裂喉頭蓋筋","左頭長筋","右頭長筋","左頸長筋","右頸長筋","左前頭直筋","右前頭直筋","左外側頭直筋","右外側頭直筋","左大後頭直筋","右大後頭直筋","左小後頭直筋","右小後頭直筋","左上頭斜筋","右上頭斜筋","左下頭斜筋","右下頭斜筋","左前斜角筋","右前斜角筋","左中斜角筋","右中斜角筋","左後斜角筋","右後斜角筋","左頭半棘筋","右頭半棘筋","左頸半棘筋","右頸半棘筋","左頭最長筋","右頭最長筋","左頸最長筋","右頸最長筋","左頭頂骨","右頭頂骨","左側頭骨","右側頭骨","左鼻骨","右鼻骨","左涙骨","右涙骨","左頬骨","右頬骨","左上顎骨","右上顎骨","左口蓋骨","右口蓋骨","左下鼻甲介","右下鼻甲介","左ツチ骨","右ツチ骨","左キヌタ骨","右キヌタ骨","左アブミ骨","右アブミ骨","左鎖骨","右鎖骨","左肩甲骨","右肩甲骨","左上腕骨","右上腕骨","左橈骨","右橈骨","左尺骨","右尺骨","左舟状骨","右舟状骨","左月状骨","右月状骨","左三角骨","右三角骨","左豆状骨","右豆状骨","左大菱形骨","右大菱形骨","左小菱形骨","右小菱形骨","左有頭骨","右有頭骨","左有鉤骨","右有鉤骨","左寛骨","右寛骨","左腸骨","右腸骨","左坐骨","右坐骨","左恥骨","右恥骨","左大腿骨","右大腿骨","左膝蓋骨","右膝蓋骨","左脛骨","右脛骨","左腓骨","右腓骨","左距骨","右距骨","左踵骨","右踵骨","左足舟状骨","右足舟状骨","左立方骨","右立方骨","左内側楔状骨","右内側楔状骨","左中間楔状骨","右中間楔状骨","左外側楔状骨","右外側楔状骨","左胸肩峰動脈","右胸肩峰動脈","左外側胸動脈","右外側胸動脈","左肩甲下動脈","右肩甲下動脈","左胸背動脈","右胸背動脈","左肩甲回旋動脈","右肩甲回旋動脈","左前上腕回旋動脈","右前上腕回旋動脈","左後上腕回旋動脈","右後上腕回旋動脈","左上腕深動脈","右上腕深動脈","左上尺側側副動脈","右上尺側側副動脈","左下尺側側副動脈","右下尺側側副動脈","左橈側反回動脈","右橈側反回動脈","左尺側反回動脈","右尺側反回動脈","左総骨間動脈","右総骨間動脈","左前骨間動脈","右前骨間動脈","左後骨間動脈","右後骨間動脈","左総掌側指動脈","右総掌側指動脈","左固有掌側指動脈","右固有掌側指動脈","左母指主動脈","右母指主動脈","左内胸動脈","右内胸動脈","左筋横隔動脈","右筋横隔動脈","左上腹壁動脈","右上腹壁動脈","左下腹壁動脈","右下腹壁動脈","左後肋間動脈","右後肋間動脈","左腰動脈","右腰動脈","左上横隔動脈","右上横隔動脈","左下横隔動脈","右下横隔動脈","左上副腎動脈","右上副腎動脈","左中副腎動脈","右中副腎動脈","左下副腎動脈","右下副腎動脈","左精巣動脈","右精巣動脈","左卵巣動脈","右卵巣動脈","左腸腰動脈","右腸腰動脈","左上殿動脈","右上殿動脈","左下殿動脈","右下殿動脈","左閉鎖動脈","右閉鎖動脈","左内陰部動脈","右内陰部動脈","左子宮動脈","右子宮動脈","左膣動脈","右膣動脈","左上膀胱動脈","右上膀胱動脈","左下膀胱動脈","右下膀胱動脈","左大腿深動脈","右大腿深動脈","左内側大腿回旋動脈","右内側大腿回旋動脈","左外側大腿回旋動脈","右外側大腿回旋動脈","左下行膝動脈","右下行膝動脈","左上内側膝動脈","右上内側膝動脈","左上外側膝動脈","右上外側膝動脈","左下内側膝動脈","右下内側膝動脈","左下外側膝動脈","右下外側膝動脈","左中膝動脈","右中膝動脈","左腓骨動脈","右腓骨動脈","左足背動脈","右足背動脈","左内側足底動脈","右内側足底動脈","左外側足底動脈","右外側足底動脈","左弓状動脈","右弓状動脈","左背側中足動脈","右背側中足動脈","左足底中足動脈","右足底中足動脈","左橈側皮静脈","右橈側皮静脈","左尺側皮静脈","右尺側皮静脈","左肘正中皮静脈","右肘正中皮静脈","左前腕正中皮静脈","右前腕正中皮静脈","左上腕静脈","右上腕静脈","左橈骨静脈","右橈骨静脈","左尺骨静脈","右尺骨静脈","左腋窩静脈","右腋窩静脈","左胸背静脈","右胸背静脈","左内胸静脈","右内胸静脈","左肋間静脈","右肋間静脈","左腰静脈","右腰静脈","左上行腰静脈","右上行腰静脈","左脾静脈","右脾静脈","左副腎静脈","右副腎静脈","左精巣静脈","右精巣静脈","左卵巣静脈","右卵巣静脈","左総腸骨静脈","右総腸骨静脈","左内腸骨静脈","右内腸骨静脈","左外腸骨静脈","右外腸骨静脈","左上殿静脈","右上殿静脈","左下殿静脈","右下殿静脈","左閉鎖静脈","右閉鎖静脈","左内陰部静脈","右内陰部静脈","左子宮静脈","右子宮静脈","左大腿深静脈","右大腿深静脈","左前脛骨静脈","右前脛骨静脈","左後脛骨静脈","右後脛骨静脈","左腓骨静脈","右腓骨静脈","左足背静脈弓","右足背静脈弓","左足底静脈弓","右足底静脈弓","左肩甲背神経","右肩甲背神経","左長胸神経","右長胸神経","左肩甲上神経","右肩甲上神経","左鎖骨下筋神経","右鎖骨下筋神経","左外側胸筋神経","右外側胸筋神経","左内側胸筋神経","右内側胸筋神経","左上肩甲下神経","右上肩甲下神経","左下肩甲下神経","右下肩甲下神経","左胸背神経","右胸背神経","左内側上腕皮神経","右内側上腕皮神経","左内側前腕皮神経","右内側前腕皮神経","左外側前腕皮神経","右外側前腕皮神経","左後上腕皮神経","右後上腕皮神経","左後前腕皮神経","右後前腕皮神経","左浅橈骨神経","右浅橈骨神経","左深橈骨神経","右深橈骨神経","左後骨間神経","右後骨間神経","左前骨間神経","右前骨間神経","左総掌側指神経","右総掌側指神経","左固有掌側指神経","右固有掌側指神経","左腸骨鼠径神経","右腸骨鼠径神経","左陰部大腿神経","右陰部大腿神経","左外側大腿皮神経","右外側大腿皮神経","左伏在神経","右伏在神経","左上殿神経","右上殿神経","左下殿神経","右下殿神経","左後大腿皮神経","右後大腿皮神経","左梨状筋神経","右梨状筋神経","左内閉鎖筋神経","右内閉鎖筋神経","左大腿方形筋神経","右大腿方形筋神経","左腓腹神経","右腓腹神経","左内側腓腹皮神経","右内側腓腹皮神経","左外側腓腹皮神経","右外側腓腹皮神経","左内側足底神経","右内側足底神経","左外側足底神経","右外側足底神経","左内側踵骨枝","右内側踵骨枝","左骨盤内臓神経","右骨盤内臓神経","左大内臓神経","右大内臓神経","左小内臓神経","右小内臓神経","左最小内臓神経","右最小内臓神経","左腰内臓神経","右腰内臓神経","左大動脈腎神経節","右大動脈腎神経節","左脊髄神経節","右脊髄神経節","左上甲状腺動脈","右上甲状腺動脈","左舌動脈","右舌動脈","左顔面動脈","右顔面動脈","左後頭動脈","右後頭動脈","左後耳介動脈","右後耳介動脈","左浅側頭動脈","右浅側頭動脈","左顎動脈","右顎動脈","左上行咽頭動脈","右上行咽頭動脈","左中硬膜動脈","右中硬膜動脈","左眼動脈","右眼動脈","左前交通動脈","右前交通動脈","左後交通動脈","右後交通動脈","左上小脳動脈","右上小脳動脈","左前下小脳動脈","右前下小脳動脈","左後下小脳動脈","右後下小脳動脈","左顔面静脈","右顔面静脈","左舌静脈","右舌静脈","左前頸静脈","右前頸静脈","左眼神経","右眼神経","左上顎神経","右上顎神経","左下顎神経","右下顎神経","左三叉神経節","右三叉神経節","左毛様体神経節","右毛様体神経節","左翼口蓋神経節","右翼口蓋神経節","左耳神経節","右耳神経節","左顎下神経節","右顎下神経節","左膝神経節","右膝神経節","左眼窩上神経","右眼窩上神経","左眼窩下神経","右眼窩下神経","左鼻毛様体神経","右鼻毛様体神経","左涙腺神経","右涙腺神経","左前頭神経","右前頭神経","左下歯槽神経","右下歯槽神経","左舌神経","右舌神経","左頬神経","右頬神経","左耳介側頭神経","右耳介側頭神経","左オトガイ神経","右オトガイ神経","左大錐体神経","右大錐体神経","左鼓索神経","右鼓索神経","左上喉頭神経","右上喉頭神経","左反回神経","右反回神経","左大後頭神経","右大後頭神経","左小後頭神経","右小後頭神経","左大耳介神経","右大耳介神経","左頸横神経","右頸横神経","左鎖骨上神経","右鎖骨上神経","左上頸神経節","右上頸神経節","左中頸神経節","右中頸神経節","左星状神経節","右星状神経節","左後頭リンパ節","右後頭リンパ節","左耳介前リンパ節","右耳介前リンパ節","左耳介後リンパ節","右耳介後リンパ節","左顎下リンパ節","右顎下リンパ節","左オトガイ下リンパ節","右オトガイ下リンパ節","左咽頭後リンパ節","右咽頭後リンパ節","左浅頸リンパ節","右浅頸リンパ節","左深頸リンパ節","右深頸リンパ節","左鎖骨上リンパ節","右鎖骨上リンパ節","左腋窩リンパ節","右腋窩リンパ節","左胸筋リンパ節","右胸筋リンパ節","左肩甲下リンパ節","右肩甲下リンパ節","左外側腋窩リンパ節","右外側腋窩リンパ節","左尖腋窩リンパ節","右尖腋窩リンパ節","左肘リンパ節","右肘リンパ節","左肋間リンパ節","右肋間リンパ節","左気管気管支リンパ節","右気管気管支リンパ節","左気管傍リンパ節","右気管傍リンパ節","左肺門リンパ節","右肺門リンパ節","左浅鼠径リンパ節","右浅鼠径リンパ節","左深鼠径リンパ節","右深鼠径リンパ節","左膝窩リンパ節","右膝窩リンパ節","左頸リンパ本幹","右頸リンパ本幹","左鎖骨下リンパ本幹","右鎖骨下リンパ本幹","左腰リンパ本幹","右腰リンパ本幹","左リンパ管弁","右リンパ管弁"],"人体ホルモン・神経ペプチド":["成長ホルモン","プロラクチン","甲状腺刺激ホルモン","副腎皮質刺激ホルモン","卵胞刺激ホルモン","黄体形成ホルモン","甲状腺刺激ホルモン放出ホルモン","副腎皮質刺激ホルモン放出ホルモン","成長ホルモン放出ホルモン","性腺刺激ホルモン放出ホルモン","ソマトスタチン","トリヨードチロニン","チロキシン","カルシトニン","副甲状腺ホルモン","アルドステロン","デヒドロエピアンドロステロン","アンドロステンジオン","ジヒドロテストステロン","エストロン","エストリオール","プレグネノロン","レプチン","アディポネクチン","グレリン","ガストリン","セクレチン","コレシストキニン","モチリン","GLP-1","GLP-2","GIP","ペプチドYY","膵ポリペプチド","アミリン","エリスロポエチン","トロンボポエチン","心房性ナトリウム利尿ペプチド","脳性ナトリウム利尿ペプチド","C型ナトリウム利尿ペプチド","アンジオテンシンI","アンジオテンシンII","アンジオテンシンIII","レニン","インヒビンA","インヒビンB","アクチビンA","抗ミュラー管ホルモン","リラキシン","ヒト絨毛性ゴナドトロピン","ヒト胎盤性ラクトゲン","オレキシンA","オレキシンB","ニューロペプチドY","ニューロテンシン","VIP","PACAP","カルシトニン遺伝子関連ペプチド","キスペプチン","ダイノルフィンA","ダイノルフィンB","βエンドルフィン","メチオニンエンケファリン","ロイシンエンケファリン","タキキニンA","タキキニンB","ボンベシン様ペプチド","ガストリン放出ペプチド","ニューロメジンU","ニューロメジンS","アドレノメデュリン","ウロコルチン1","ウロコルチン2","ウロコルチン3"],"人体酵素":["唾液アミラーゼ","膵アミラーゼ","ペプシンA","ペプシンC","トリプシン","キモトリプシン","膵リパーゼ","胃リパーゼ","舌リパーゼ","ラクターゼ","スクラーゼ","マルターゼ","イソマルターゼ","トレハラーゼ","エンテロペプチダーゼ","カルボキシペプチダーゼA1","カルボキシペプチダーゼA2","カルボキシペプチダーゼB1","アミノペプチダーゼN","ジペプチジルペプチダーゼ4","アセチルコリンエステラーゼ","ブチリルコリンエステラーゼ","モノアミン酸化酵素A","モノアミン酸化酵素B","カテコール-O-メチルトランスフェラーゼ","チロシン水酸化酵素","トリプトファン水酸化酵素1","トリプトファン水酸化酵素2","ドーパ脱炭酸酵素","ドーパミンβ水酸化酵素","グルタミン酸脱炭酸酵素65","グルタミン酸脱炭酸酵素67","コリンアセチルトランスフェラーゼ","グルタミン合成酵素","グルタミナーゼ","ヘキソキナーゼ1","ヘキソキナーゼ2","ヘキソキナーゼ3","グルコキナーゼ","ホスホグルコースイソメラーゼ","ホスホフルクトキナーゼ","アルドラーゼA","アルドラーゼB","アルドラーゼC","トリオースリン酸イソメラーゼ","グリセルアルデヒド3リン酸脱水素酵素","ホスホグリセリン酸キナーゼ","ホスホグリセリン酸ムターゼ","エノラーゼ1","エノラーゼ2","エノラーゼ3","ピルビン酸キナーゼ","乳酸脱水素酵素A","乳酸脱水素酵素B","ピルビン酸脱水素酵素","クエン酸シンターゼ","アコニターゼ1","アコニターゼ2","イソクエン酸脱水素酵素1","イソクエン酸脱水素酵素2","イソクエン酸脱水素酵素3","αケトグルタル酸脱水素酵素","コハク酸脱水素酵素","フマラーゼ","リンゴ酸脱水素酵素1","リンゴ酸脱水素酵素2","グルコース6リン酸脱水素酵素","6ホスホグルコン酸脱水素酵素","トランスケトラーゼ","トランスアルドラーゼ","グリコーゲン合成酵素","グリコーゲンホスホリラーゼ","グルコース6ホスファターゼ","フルクトース1,6ビスホスファターゼ","ピルビン酸カルボキシラーゼ","ホスホエノールピルビン酸カルボキシキナーゼ","脂肪酸合成酵素","アセチルCoAカルボキシラーゼ","カルニチンパルミトイルトランスフェラーゼ1","カルニチンパルミトイルトランスフェラーゼ2","ホルモン感受性リパーゼ","リポタンパク質リパーゼ","脂肪組織トリグリセリドリパーゼ","HMG-CoA還元酵素","HMG-CoA合成酵素","アセトアセチルCoAチオラーゼ","アルコール脱水素酵素","アルデヒド脱水素酵素2","カタラーゼ","スーパーオキシドジスムターゼ1","スーパーオキシドジスムターゼ2","スーパーオキシドジスムターゼ3","グルタチオン還元酵素","チオレドキシン還元酵素","キサンチン酸化還元酵素","アルギナーゼ1","アルギナーゼ2","オルニチントランスカルバミラーゼ","カルバモイルリン酸合成酵素1","アルギニノコハク酸合成酵素","アルギニノコハク酸リアーゼ","アンジオテンシン変換酵素","ACE2","アロマターゼ","5α還元酵素1","5α還元酵素2","11β水酸化ステロイド脱水素酵素1","11β水酸化ステロイド脱水素酵素2","テロメラーゼ","DNAポリメラーゼα","DNAポリメラーゼδ","DNAポリメラーゼε","RNAポリメラーゼI","RNAポリメラーゼII","RNAポリメラーゼIII","トポイソメラーゼI","トポイソメラーゼIIα","トポイソメラーゼIIβ","DNAリガーゼ1","DNAリガーゼ3","DNAリガーゼ4"],"人体代謝物・脂質":["グルコース6リン酸","フルクトース6リン酸","フルクトース1,6ビスリン酸","ジヒドロキシアセトンリン酸","グリセルアルデヒド3リン酸","1,3ビスホスホグリセリン酸","3ホスホグリセリン酸","2ホスホグリセリン酸","ホスホエノールピルビン酸","アセチルCoA","クエン酸","イソクエン酸","αケトグルタル酸","スクシニルCoA","コハク酸","フマル酸","リンゴ酸","オキサロ酢酸","アセト酢酸","βヒドロキシ酪酸","アセトン","オルニチン","シトルリン","アルギニノコハク酸","ホモシステイン","シスタチオニン","タウリン","カルニチン","アセチルカルニチン","グルタチオン還元型","グルタチオン酸化型","NAD+","NADP+","NADPH","FMN","AMP","GMP","GDP","GTP","CMP","CDP","CTP","UMP","UDP","UTP","cAMP","cGMP","イノシトール三リン酸","ジアシルグリセロール","ホスファチジルコリン","ホスファチジルエタノールアミン","ホスファチジルセリン","ホスファチジルイノシトール","カルジオリピン","リゾホスファチジルコリン","パルミチン酸","ステアリン酸","オレイン酸","リノール酸","αリノレン酸","アラキドン酸","EPA","DHA","ミリスチン酸","ラウリン酸","パルミトレイン酸","エイコサトリエン酸","スフィンゴシン","スフィンゴシン1リン酸","ガングリオシドGM1","ガングリオシドGM2","ガングリオシドGM3","ガングリオシドGD1a","ガングリオシドGD1b","ガングリオシドGT1b","スルファチド","コール酸","ケノデオキシコール酸","デオキシコール酸","リトコール酸","ウルソデオキシコール酸","グリココール酸","タウロコール酸","ビリベルジン","抱合型ビリルビン","非抱合型ビリルビン","ヒポキサンチン","キサンチン","イノシン","アデノシン","グアノシン","シチジン","ウリジン","キヌレニン","キヌレン酸","キノリン酸","5ヒドロキシインドール酢酸","ホモバニリン酸","バニリルマンデル酸"],"免疫・血液タンパク質":["IgG1","IgG2","IgG3","IgG4","IgA1","IgA2","IgM","IgD","IgE","補体C1q","補体C1r","補体C1s","補体C2","補体C3","補体C3a","補体C3b","補体C4","補体C4a","補体C4b","補体C5","補体C5a","補体C5b","補体C6","補体C7","補体C8","補体C9","補体因子B","補体因子D","補体因子H","補体因子I","プロペルジン","C1インヒビター","CRP","血清アミロイドA","ハプトグロビン","ヘモペキシン","トランスフェリン","フェリチン","セルロプラスミン","α1アンチトリプシン","α2マクログロブリン","アンチトロンビン","プロテインC","プロテインS","フォンウィルブランド因子","凝固第II因子","凝固第V因子","凝固第VII因子","凝固第VIII因子","凝固第IX因子","凝固第X因子","凝固第XI因子","凝固第XII因子","凝固第XIII因子","プラスミノゲン","プラスミン","組織プラスミノゲン活性化因子","ウロキナーゼ","PAI-1","アポリポタンパク質A-I","アポリポタンパク質A-II","アポリポタンパク質B-48","アポリポタンパク質B-100","アポリポタンパク質C-II","アポリポタンパク質C-III","アポリポタンパク質E","HDL","LDL","VLDL","IDL","カイロミクロン"],"細胞構造タンパク質":["αアクチニン1","αアクチニン2","αアクチニン3","αアクチニン4","タイチン","ネブリン","ジストロフィン","ユートロフィン","ビンキュリン","タリン1","タリン2","パキシリン","スペクトリンα","スペクトリンβ","アンキリンR","アンキリンB","アンキリンG","フィラミンA","フィラミンB","フィラミンC","プレクチン","ネスチン","GFAP","ニューロフィラメント軽鎖","ニューロフィラメント中鎖","ニューロフィラメント重鎖","タウタンパク質","MAP2","MAP1B","ダイニン","キネシン1","キネシン2","キネシン3","ミオシンII","ミオシンV","ミオシンVI","コフィリン1","プロフィリン1","ゲルソリン","カベオリン1","カベオリン2","カベオリン3","クラスリン","ダイナミン1","ダイナミン2","シナプトフィジン","シナプトタグミン1","シナプシンI","シナプシンII","シンタキシン1A","SNAP25","VAMP2","PSD95","ニューレキシン1","ニューロリギン1","ニューロリギン2","オクルディン","ZO-1","ZO-2","Eカドヘリン","Nカドヘリン","Pカドヘリン","VEカドヘリン","デスモプラキン","プラコグロビン","βカテニン","αカテニン","ラミンA","ラミンC","ラミンB1","ラミンB2","ヌクレオリン","ヌクレオフォスミン","フィブリラリン","ヒストンH1","ヒストンH2A","ヒストンH2B","ヒストンH3","ヒストンH4","フィラグリン","ロリクリン","インボルクリン","エンベロプラキン","ペリプラキン","ペリリピン1","ペリリピン2","ペリリピン3","ペリリピン4","ペリリピン5"],"細胞外基質詳細":["フィブリリン1","フィブリリン2","フィブリリン3","トロポエラスチン","デコリン","ビグリカン","ルミカン","フィブロモジュリン","アグリカン","バーシカン","ニューロカン","ブレビカン","パールカン","アグリン","ニドゲン1","ニドゲン2","テネイシンC","テネイシンR","テネイシンX","オステオポンチン","オステオカルシン","骨シアロタンパク質","オステオネクチン","トロンボスポンジン1","トロンボスポンジン2","COMP","マトリリン1","マトリリン2","マトリリン3","マトリリン4"],"コラーゲン型":["コラーゲン1型","コラーゲン2型","コラーゲン3型","コラーゲン4型","コラーゲン5型","コラーゲン6型","コラーゲン7型","コラーゲン8型","コラーゲン9型","コラーゲン10型","コラーゲン11型","コラーゲン12型","コラーゲン13型","コラーゲン14型","コラーゲン15型","コラーゲン16型","コラーゲン17型","コラーゲン18型","コラーゲン19型","コラーゲン20型","コラーゲン21型","コラーゲン22型","コラーゲン23型","コラーゲン24型","コラーゲン25型","コラーゲン26型","コラーゲン27型","コラーゲン28型"],"インターロイキン":["IL-1","IL-2","IL-3","IL-5","IL-6","IL-7","IL-8","IL-9","IL-10","IL-11","IL-12","IL-15","IL-16","IL-17","IL-18","IL-19","IL-20","IL-21","IL-22","IL-23","IL-24","IL-25","IL-26","IL-27","IL-28","IL-29","IL-32","IL-33","IL-34","IL-35","IL-36","IL-37","IL-38","IL-1α","IL-1β","IL-17A","IL-17B","IL-17C","IL-17D","IL-17F","TNF-α","TNF-β","IFN-α","IFN-β","IFN-γ","IFN-λ1","IFN-λ2","IFN-λ3","IFN-λ4","GM-CSF","G-CSF","M-CSF","TGF-β1","TGF-β2","TGF-β3"],"ケモカイン":["CCL1","CCL2","CCL3","CCL4","CCL5","CCL7","CCL8","CCL11","CCL13","CCL14","CCL15","CCL16","CCL17","CCL18","CCL19","CCL20","CCL21","CCL22","CCL23","CCL24","CCL25","CCL26","CCL27","CCL28","CXCL1","CXCL2","CXCL3","CXCL4","CXCL5","CXCL6","CXCL7","CXCL8","CXCL9","CXCL10","CXCL11","CXCL12","CXCL13","CXCL14","CXCL16","CXCL17","XCL1","XCL2","CX3CL1"],"受容体・輸送体":["アドレナリンα1A受容体","アドレナリンα1B受容体","アドレナリンα1D受容体","アドレナリンα2A受容体","アドレナリンα2B受容体","アドレナリンα2C受容体","アドレナリンβ1受容体","アドレナリンβ2受容体","アドレナリンβ3受容体","ドーパミンD1受容体","ドーパミンD2受容体","ドーパミンD3受容体","ドーパミンD4受容体","ドーパミンD5受容体","ムスカリンM1受容体","ムスカリンM2受容体","ムスカリンM3受容体","ムスカリンM4受容体","ムスカリンM5受容体","ヒスタミンH2受容体","ヒスタミンH3受容体","セロトニン5-HT1A受容体","セロトニン5-HT1B受容体","セロトニン5-HT1D受容体","セロトニン5-HT1E受容体","セロトニン5-HT1F受容体","セロトニン5-HT2A受容体","セロトニン5-HT2B受容体","セロトニン5-HT2C受容体","セロトニン5-HT3受容体","セロトニン5-HT4受容体","セロトニン5-HT5A受容体","セロトニン5-HT6受容体","セロトニン5-HT7受容体","GABA-A受容体","GABA-B受容体","NMDA受容体","AMPA受容体","カイニン酸受容体","代謝型グルタミン酸mGlu1受容体","代謝型グルタミン酸mGlu2受容体","代謝型グルタミン酸mGlu3受容体","代謝型グルタミン酸mGlu4受容体","代謝型グルタミン酸mGlu5受容体","代謝型グルタミン酸mGlu6受容体","代謝型グルタミン酸mGlu7受容体","代謝型グルタミン酸mGlu8受容体","μオピオイド受容体","δオピオイド受容体","κオピオイド受容体","CB1受容体","CB2受容体","インスリン受容体","IGF-1受容体","成長ホルモン受容体","プロラクチン受容体","エストロゲン受容体α","エストロゲン受容体β","アンドロゲン受容体","プロゲステロン受容体","グルココルチコイド受容体","ミネラルコルチコイド受容体","甲状腺ホルモン受容体α","甲状腺ホルモン受容体β","ビタミンD受容体","TLR1","TLR2","TLR3","TLR4","TLR5","TLR6","TLR7","TLR8","TLR9","TLR10","P2X1受容体","P2X2受容体","P2X3受容体","P2X4受容体","P2X5受容体","P2X6受容体","P2X7受容体","P2Y1受容体","P2Y2受容体","P2Y4受容体","P2Y6受容体","P2Y11受容体","P2Y12受容体","P2Y13受容体","P2Y14受容体","アデノシンA1受容体","アデノシンA2A受容体","アデノシンA2B受容体","アデノシンA3受容体","GLUT1","GLUT2","GLUT3","GLUT4","GLUT5","GLUT7","GLUT8","GLUT9","GLUT10","GLUT11","GLUT12","GLUT13","GLUT14","SGLT1","SGLT2","SGLT3","SGLT4","SGLT5","SGLT6","DAT","NET","SERT","VMAT1","VMAT2","EAAT1","EAAT2","EAAT3","EAAT4","EAAT5"],"水チャネル":["アクアポリン0","アクアポリン1","アクアポリン2","アクアポリン3","アクアポリン4","アクアポリン5","アクアポリン6","アクアポリン7","アクアポリン8","アクアポリン9","アクアポリン10","アクアポリン11","アクアポリン12"],"コネキシン":["コネキシン26","コネキシン30","コネキシン30.2","コネキシン31","コネキシン31.1","コネキシン32","コネキシン36","コネキシン37","コネキシン40","コネキシン43","コネキシン45","コネキシン46","コネキシン47","コネキシン50","コネキシン59","コネキシン62"],"マトリックス分解酵素":["MMP-1","MMP-2","MMP-3","MMP-7","MMP-8","MMP-9","MMP-10","MMP-11","MMP-12","MMP-13","MMP-14","MMP-15","MMP-16","MMP-17","MMP-19","MMP-20","MMP-21","MMP-23","MMP-24","MMP-25","MMP-26","MMP-27","MMP-28"],"カスパーゼ":["カスパーゼ1","カスパーゼ2","カスパーゼ3","カスパーゼ4","カスパーゼ5","カスパーゼ6","カスパーゼ7","カスパーゼ8","カスパーゼ9","カスパーゼ10","カスパーゼ14"],"シトクロムP450":["CYP1A1","CYP1A2","CYP1B1","CYP2A6","CYP2A7","CYP2A13","CYP2B6","CYP2C8","CYP2C9","CYP2C18","CYP2C19","CYP2D6","CYP2E1","CYP2F1","CYP2J2","CYP2R1","CYP2S1","CYP2U1","CYP2W1","CYP3A4","CYP3A5","CYP3A7","CYP3A43","CYP4A11","CYP4A22","CYP4B1","CYP4F2","CYP4F3","CYP4F8","CYP4F11","CYP4F12","CYP4F22","CYP4V2","CYP4X1","CYP4Z1","CYP5A1","CYP7A1","CYP7B1","CYP8A1","CYP8B1","CYP11A1","CYP11B1","CYP11B2","CYP17A1","CYP19A1","CYP20A1","CYP21A2","CYP24A1","CYP26A1","CYP26B1","CYP26C1","CYP27A1","CYP27B1","CYP27C1","CYP39A1","CYP46A1","CYP51A1"],"ケラチン":["ケラチン1","ケラチン2","ケラチン3","ケラチン4","ケラチン5","ケラチン6A","ケラチン6B","ケラチン6C","ケラチン7","ケラチン8","ケラチン9","ケラチン10","ケラチン12","ケラチン13","ケラチン14","ケラチン15","ケラチン16","ケラチン17","ケラチン18","ケラチン19","ケラチン20","ケラチン23","ケラチン24","ケラチン25","ケラチン26","ケラチン27","ケラチン28","ケラチン31","ケラチン32","ケラチン33A","ケラチン33B","ケラチン34","ケラチン35","ケラチン36","ケラチン37","ケラチン38","ケラチン39","ケラチン40","ケラチン71","ケラチン72","ケラチン73","ケラチン74","ケラチン75","ケラチン76","ケラチン77","ケラチン78","ケラチン79","ケラチン80","ケラチン81","ケラチン82","ケラチン83","ケラチン84","ケラチン85","ケラチン86"],"成長因子":["EGF","HB-EGF","TGF-α","アンフィレグリン","エピレグリン","ベータセルリン","IGF-1","IGF-2","HGF","NGF","BDNF","NT-3","NT-4","VEGF-A","VEGF-B","VEGF-C","VEGF-D","PlGF","FGF1","FGF2","FGF3","FGF4","FGF5","FGF6","FGF7","FGF8","FGF9","FGF10","FGF11","FGF12","FGF13","FGF14","FGF16","FGF17","FGF18","FGF19","FGF20","FGF21","FGF22","FGF23","PDGF-AA","PDGF-AB","PDGF-BB","PDGF-CC","PDGF-DD","BMP2","BMP3","BMP4","BMP5","BMP6","BMP7","BMP8","BMP9","BMP10","BMP11"],"イオンチャネル":["Nav1.1","Nav1.2","Nav1.3","Nav1.4","Nav1.5","Nav1.6","Nav1.7","Nav1.8","Nav1.9","Cav1.1","Cav1.2","Cav1.3","Cav1.4","Cav2.1","Cav2.2","Cav2.3","Cav3.1","Cav3.2","Cav3.3","Kv1.1","Kv1.2","Kv1.3","Kv1.4","Kv1.5","Kv1.6","Kv1.7","Kv2.1","Kv2.2","Kv3.1","Kv3.2","Kv3.3","Kv3.4","Kv4.1","Kv4.2","Kv4.3","Kv7.1","Kv7.2","Kv7.3","Kv7.4","Kv7.5","HCN1","HCN2","HCN3","HCN4","TRPV2","TRPV3","TRPV4","TRPV5","TRPV6","TRPM1","TRPM2","TRPM3","TRPM4","TRPM5","TRPM6","TRPM7","TRPM8","TRPC1","TRPC3","TRPC4","TRPC5","TRPC6","TRPC7","CFTR","ENaCα","ENaCβ","ENaCγ","ENaCδ"]},{"昆虫・節足動物":["ムカデ","ゴキブリ","シロアリ","ハエ","ダニ"],"吸血性生物":["吸血性昆虫類","吸血性ダニ類","吸血性蚊類","吸血性ブユ類","吸血性ヌカカ類","吸血性アブ類","吸血性ハエ類","吸血性サシチョウバエ類","吸血性シラミ類","ノミ類","トコジラミ類","吸血性サシガメ類","吸血性シラミバエ類","吸血性蛾類","マダニ類","ヒメダニ類","吸血性イエダニ類","吸血性ワクモ類","吸血性トリサシダニ類","吸血性ヒル類","吸血性甲殻類","ヒトスジシマカ","アカイエカ","ハマダラカ","ネコノミ","イヌノミ","ヒトノミ","アタマジラミ","コロモジラミ","ケジラミ","トコジラミ","フタトゲチマダニ","ヤマトマダニ","イエダニ","ワクモ","ヤマビル"],"その他無脊椎動物":["ヒル","線虫","回虫","条虫","吸虫"],"微生物・真菌・ウイルス":["細菌","古細菌","真菌","酵母","カビ","乳酸菌","納豆菌","枯草菌","大腸菌","ミュータンス菌","ブドウ球菌","ビフィズス菌","ペニシリウム","アスペルギルス","キノコ","原生生物","アメーバ","ゾウリムシ","ウイルス","インフルエンザウイルス","コロナウイルス","RSウイルス","ライノウイルス","アデノウイルス"],"昆虫・ダニ・その他節足動物追加":["イガ","コイガ","カメムシ","アブラムシ","コナジラミ","カイガラムシ","アザミウマ","ウンカ","ヨコバイ","ゾウムシ","ハムシ","カミキリムシ","コガネムシ","ゴミムシ","シデムシ","スズメバチ","アシナガバチ","ハキリアリ","クロオオアリ","ヒアリ","ショウジョウバエ","イエバエ","クロバエ","チョウバエ","キノコバエ","ユスリカ","チャバネゴキブリ","クロゴキブリ","ヤマトシロアリ","イエシロアリ","セアカゴケグモ","チリダニ","コナダニ","ツメダニ","ヒョウヒダニ","ハダニ","ホコリダニ","ササラダニ","ニキビダニ","ヒゼンダニ","ツツガムシ"],"吸血性生物・追加":["ネッタイシマカ","チカイエカ","コガタアカイエカ","オオクロヤブカ","ヤマトヤブカ","シナハマダラカ","サシバエ","ツェツェバエ","ウシアブ","イヨシロオビアブ","サシチョウバエ","ブユ","ヌカカ","ネッタイトコジラミ","オオサシガメ","シカシラミバエ","ウマシラミバエ","タイワンカクマダニ","キチマダニ","タカサゴキララマダニ","シュルツェマダニ","トリサシダニ","チスイビル","チスイコウモリ"],"真菌・細菌・原生生物・ウイルス追加":["シイタケ","マイタケ","エノキタケ","ブナシメジ","エリンギ","ナメコ","マツタケ","マッシュルーム","キクラゲ","トリュフ","麹菌","アオカビ","クロカビ","ケカビ","クモノスカビ","カンジダ","クリプトコッカス","白癬菌","マラセチア","サッカロミセス","黄色ブドウ球菌","表皮ブドウ球菌","肺炎球菌","化膿レンサ球菌","緑膿菌","サルモネラ","カンピロバクター","リステリア","腸炎ビブリオ","コレラ菌","結核菌","破傷風菌","ボツリヌス菌","ピロリ菌","百日咳菌","ジフテリア菌","レジオネラ","アクネ菌","歯周病関連細菌","ソブリヌス菌","アクチノマイセス","メタン生成古細菌","好塩性古細菌","好熱性古細菌","赤痢アメーバ","マラリア原虫","トキソプラズマ","ジアルジア","トリコモナス","クリプトスポリジウム","トリパノソーマ","リーシュマニア","ノロウイルス","ロタウイルス","ヒトメタニューモウイルス","パラインフルエンザウイルス","麻疹ウイルス","風疹ウイルス","ムンプスウイルス","水痘帯状疱疹ウイルス","単純ヘルペスウイルス","サイトメガロウイルス","EBウイルス","ヒトパピローマウイルス","A型肝炎ウイルス","B型肝炎ウイルス","C型肝炎ウイルス","HIV","SARS-CoV-2"],"寄生虫・その他無脊椎動物追加":["蟯虫","鞭虫","鉤虫","糞線虫","旋毛虫","アニサキス","フィラリア","日本住血吸虫","肝吸虫","肺吸虫","肝蛭","無鉤条虫","有鉤条虫","エキノコックス","ハリガネムシ","センチュウ","コウガイビル","ウミケムシ","カツオノエボシ"],"吸血生物本体":["マダニ","ツツガムシ幼虫","吸血性サシガメ","アブ","吸血性ヤツメウナギ"],"吸血生物・外骨格外皮":["キチン","クチクラタンパク質","エピクチクラ","エクソクチクラ","エンドクチクラ","クチクラ脂質","クチクラワックス","クチクラ炭化水素","レジリン","関節膜"],"吸血生物・細胞生命維持":["リン脂質","膜タンパク質","アクチン","ミオシン","気門","気管","細気管","背脈管","血リンパ","中腸","後腸","消化上皮","マルピーギ管","排泄腺","ミトコンドリア","リボソーム","細胞核","ATP合成酵素","ミトコンドリア電子伝達系"],"吸血生物・神経系":["アセチルコリン","GABA","グルタミン酸","オクトパミン","チラミン","ドーパミン","セロトニン","アセチルコリンエステラーゼ","ナトリウムチャネル","カリウムチャネル","カルシウムチャネル","塩化物イオンチャネル"],"吸血生物・感覚器官":["嗅覚受容体（OR）","イオンチャネル型受容体（IR）","匂い結合タンパク質（OBP）","二酸化炭素受容体","乳酸","アンモニア","皮膚由来揮発性物質","温度受容体","TRPチャネル","湿度受容器","機械受容器","感覚毛","複眼","単眼","オプシン","触角","触肢","ハラー器官","ジョンストン器官"],"吸血生物・吸血器官唾液":["口吻","口針","鋏角","鋸歯状口下片","咽頭ポンプ","吸血ポンプ","唾液腺","唾液腺細胞","抗凝固タンパク質","アピラーゼ","血管作動性物質","免疫調節タンパク質","抗炎症性唾液成分"],"吸血生物・消化血液代謝":["トリプシン","キモトリプシン","カテプシン","フェリチン","ヘム結合タンパク質"],"吸血生物・水分調節解毒":["アクアポリン","イオン輸送タンパク質","シトクロムP450","グルタチオンS-トランスフェラーゼ","エステラーゼ"],"吸血生物・成長繁殖":["卵殻","胚","卵黄","幼虫外皮","幼虫消化器官","蛹外皮","変態機構","エクジソン","20-ヒドロキシエクジソン","キチン合成酵素","キチナーゼ","幼若ホルモン","卵巣","精巣","ビテロジェニン","精子","卵細胞"],"吸血生物・共生微生物":["ボルバキア","栄養供給共生細菌"],"黒カビ・真菌類":["クラドスポリウム","アスペルギルス・ニガー","アルテルナリア","スタキボトリス","オーレオバシジウム","エクソフィアラ"],"真菌細胞壁・細胞膜":["真菌細胞壁","β-グルカン","マンナン","エルゴステロール","真菌由来メラニン"],"真菌胞子・菌糸":["真菌胞子","分生子","胞子形成器官","菌糸","菌糸体","菌糸先端"],"虫歯菌・歯周病菌":["ポルフィロモナス・ジンジバリス","フソバクテリウム・ヌクレアタム"],"歯垢・バイオフィルム":["歯垢","バイオフィルム","細胞外多糖類","グルカン","付着タンパク質","細胞表面タンパク質"],"細菌細胞壁・外膜":["ペプチドグリカン","テイコ酸","リポ多糖","ポリン","莢膜","線毛"],"細菌細胞内構造":["細菌DNA","プラスミド","70Sリボソーム","鞭毛"],"細菌代謝・増殖関連":["解糖系","糖輸送タンパク質","クオラムセンシング"],"細菌芽胞・環境耐性":["細菌芽胞"],"インフルエンザ関連構造":["インフルエンザA型","インフルエンザB型","インフルエンザウイルス粒子"],"ウイルス外膜・外殻":["ウイルスエンベロープ","脂質二重膜","カプシド","カプソメア","ヌクレオカプシド","表面糖タンパク質"],"ウイルス遺伝情報・関連タンパク質":["ウイルスRNA","一本鎖RNA","二本鎖RNA","一本鎖DNA","二本鎖DNA"],"病原細菌・追加":["腸球菌","非結核性抗酸菌","レジオネラ菌","リステリア菌","赤痢菌","ヘリコバクター・ピロリ","ウェルシュ菌","セレウス菌","クレブシエラ","アシネトバクター","マイコプラズマ","クラミジア"],"病原ウイルス・追加":["E型肝炎ウイルス","デングウイルス","日本脳炎ウイルス","狂犬病ウイルス"]},{"元素":["水素","ヘリウム","リチウム","ベリリウム","ホウ素","炭素","窒素","酸素","フッ素","ネオン","ナトリウム","マグネシウム","アルミニウム","ケイ素","リン","硫黄","塩素","アルゴン","カリウム","カルシウム","スカンジウム","チタン","バナジウム","クロム","マンガン","鉄","コバルト","ニッケル","銅","亜鉛","ガリウム","ゲルマニウム","ヒ素","セレン","臭素","クリプトン","ルビジウム","ストロンチウム","イットリウム","ジルコニウム","ニオブ","モリブデン","テクネチウム","ルテニウム","ロジウム","パラジウム","銀","カドミウム","インジウム","スズ","アンチモン","テルル","ヨウ素","キセノン","セシウム","バリウム","ランタン","セリウム","プラセオジム","ネオジム","プロメチウム","サマリウム","ユウロピウム","ガドリニウム","テルビウム","ジスプロシウム","ホルミウム","エルビウム","ツリウム","イッテルビウム","ルテチウム","ハフニウム","タンタル","タングステン","レニウム","オスミウム","イリジウム","白金","金","水銀","タリウム","鉛","ビスマス","ポロニウム","アスタチン","ラドン","フランシウム","ラジウム","アクチニウム","トリウム","プロトアクチニウム","ウラン","ネプツニウム","プルトニウム","アメリシウム","キュリウム","バークリウム","カリホルニウム","アインスタイニウム","フェルミウム","メンデレビウム","ノーベリウム","ローレンシウム","ラザホージウム","ドブニウム","シーボーギウム","ボーリウム","ハッシウム","マイトネリウム","ダームスタチウム","レントゲニウム","コペルニシウム","ニホニウム","フレロビウム","モスコビウム","リバモリウム","テネシン","オガネソン"],"合金・金属材料":["炭素鋼","低炭素鋼","中炭素鋼","高炭素鋼","鋳鉄","ダクタイル鋳鉄","ステンレス鋼","SUS304","SUS316","SUS430","工具鋼","高速度鋼","クロムモリブデン鋼","ニッケル鋼","ケイ素鋼","真鍮","青銅","リン青銅","アルミ青銅","白銅","洋白","ジュラルミン","超ジュラルミン","アルミニウム合金","マグネシウム合金","チタン合金","ニッケル合金","インコネル","モネル","ハステロイ","ニクロム","パーマロイ","インバー","形状記憶合金","ニッケルチタン合金","鉛フリーはんだ","スズ鉛はんだ","超硬合金"],"合成樹脂":["ポリエチレン","LDPE","HDPE","LLDPE","ポリプロピレン","ポリ塩化ビニル","ポリスチレン","ABS樹脂","AS樹脂","ASA樹脂","PET","PBT","PEN","ポリカーボネート","PMMA","ポリアミド","ナイロン6","ナイロン66","ナイロン12","ポリアセタール","ポリフェニレンエーテル","PPS","PEEK","PEKK","ポリイミド","ポリエーテルイミド","ポリスルホン","ポリエーテルスルホン","PTFE","PFA","FEP","ETFE","PVDF","PCTFE","ポリウレタン","エポキシ樹脂","フェノール樹脂","メラミン樹脂","尿素樹脂","不飽和ポリエステル樹脂","ビニルエステル樹脂","アクリル樹脂","シリコーン樹脂","ポリ乳酸","PHA","ポリカプロラクトン","EVA","EVOH","ポリビニルアルコール","ポリ酢酸ビニル","ポリビニルブチラール","セルロースアセテート"],"ゴム・弾性材料":["天然ゴム","イソプレンゴム","ブタジエンゴム","スチレンブタジエンゴム","ニトリルゴム","水素化ニトリルゴム","クロロプレンゴム","ブチルゴム","EPDM","シリコーンゴム","フッ素ゴム","ウレタンゴム","熱可塑性エラストマー","SBS","SEBS","TPU"],"ガラス・セラミックス":["ソーダ石灰ガラス","ホウケイ酸ガラス","石英ガラス","アルミノケイ酸ガラス","強化ガラス","鉛ガラス","光学ガラス","ガラスセラミックス","アルミナ","ジルコニア","炭化ケイ素","窒化ケイ素","窒化アルミニウム","窒化ホウ素","チタン酸バリウム","フェライト","磁器","陶器","耐火れんが"],"接着・塗装材料":["エポキシ系接着剤","アクリル系接着剤","シアノアクリレート系接着剤","ウレタン系接着剤","シリコーン系接着剤","酢酸ビニル系接着剤","ゴム系接着剤","ホットメルト接着剤","UV硬化樹脂","アクリル系粘着剤","シリコーン系粘着剤","アルキド樹脂塗料","エポキシ塗料","ウレタン塗料","アクリル塗料","漆"],"無機化合物":["水","二酸化炭素","一酸化炭素","オゾン","アンモニア","過酸化水素","塩化水素","硫化水素","二酸化硫黄","二酸化窒素","一酸化窒素","二酸化ケイ素","酸化アルミニウム","酸化マグネシウム","酸化カルシウム","酸化亜鉛","酸化チタン","酸化鉄","酸化銅","酸化スズ","酸化インジウム","酸化タングステン","酸化セリウム","酸化ハフニウム","塩化ナトリウム","塩化カリウム","塩化カルシウム","塩化マグネシウム","炭酸カルシウム","炭酸ナトリウム","炭酸水素ナトリウム","炭酸リチウム","硫酸カルシウム","硫酸マグネシウム","硫酸ナトリウム","硫酸バリウム","硝酸カリウム","硝酸ナトリウム","リン酸カルシウム","ヒドロキシアパタイト","水酸化ナトリウム","水酸化カリウム","水酸化カルシウム","水酸化アルミニウム","硫酸","硝酸","リン酸","ホウ酸","フッ化カルシウム","フッ化リチウム","塩化銀","臭化銀","硫化亜鉛","硫化鉄"],"半導体・電池材料":["窒化ガリウム","ヒ化ガリウム","リン化インジウム","ヒ化インジウム","酸化インジウムスズ","酸化亜鉛アルミニウム","コバルト酸リチウム","リン酸鉄リチウム","マンガン酸リチウム","ニッケル酸リチウム","NMC正極材","NCA正極材","六フッ化リン酸リチウム","炭酸エチレン","炭酸ジメチル","炭酸ジエチル","黒鉛","カーボンブラック","グラフェン","ダイヤモンド","カーボンナノチューブ","アモルファスシリコン","単結晶シリコン","多結晶シリコン"],"有機化合物":["メタン","エタン","プロパン","ブタン","ペンタン","ヘキサン","ヘプタン","オクタン","エチレン","プロピレン","アセチレン","ベンゼン","トルエン","キシレン","スチレン","メタノール","エタノール","イソプロパノール","ブタノール","エチレングリコール","プロピレングリコール","グリセリン","アセトン","メチルエチルケトン","ホルムアルデヒド","アセトアルデヒド","ギ酸","酢酸","プロピオン酸","酪酸","乳酸","クエン酸","リンゴ酸","シュウ酸","安息香酸","ステアリン酸","パルミチン酸","オレイン酸","酢酸エチル","酢酸ブチル","ジエチルエーテル","テトラヒドロフラン","アセトニトリル","ジメチルスルホキシド","ジメチルホルムアミド","尿素","グルコース","フルクトース","スクロース","セルロース","デンプン","リグニン","キチン"],"鉱物・岩石":["石英","長石","正長石","斜長石","雲母","白雲母","黒雲母","方解石","苦灰石","石膏","岩塩","蛍石","燐灰石","黄鉄鉱","磁鉄鉱","赤鉄鉱","黄銅鉱","方鉛鉱","閃亜鉛鉱","カオリナイト","モンモリロナイト","タルク","蛇紋石","角閃石","輝石","かんらん石","ざくろ石","コランダム","ゼオライト","花崗岩","玄武岩","安山岩","流紋岩","砂岩","泥岩","石灰岩","大理石","片麻岩","粘板岩","軽石","黒曜石"],"繊維・複合材料":["綿","麻","羊毛","絹","レーヨン","リヨセル","アクリル繊維","ポリエステル繊維","ナイロン繊維","アラミド繊維","ガラス繊維","炭素繊維","玄武岩繊維","炭素繊維強化樹脂","ガラス繊維強化樹脂","FR4","積層板","合板","MDF","パーティクルボード","紙","パルプ","木材","コルク"],"建築・充填材料":["ポルトランドセメント","高炉セメント","モルタル","コンクリート","軽量コンクリート","アスファルト","石膏ボード","珪藻土","ロックウール","グラスウール","発泡ポリスチレン","発泡ウレタン","シリカゲル","ベントナイト","砂利","砂","粘土"],"自然・工業混合物":["空気","乾燥空気","湿潤空気","海水","淡水","雨水","地下水","河川水","湖水","水道水","蒸留水","氷","雪","雲水","霧","土壌","腐植","火山灰","原油","ガソリン","灯油","軽油","重油","潤滑油","鉱物油","植物油","天然ガス","液化石油ガス","石炭","木炭","活性炭","インク","トナー","洗剤","石けん","ワックス","パラフィン","グリース","食塩水"],"汎用・特殊熱可塑性樹脂追加":["プラスチック","UHMWPE","MDPE","VLDPE","架橋ポリエチレン","ポリブテン","ポリイソブチレン","塩素化ポリエチレン","塩素化ポリ塩化ビニル","硬質PVC","軟質PVC","HIPS","GPPS","SPS","MBS樹脂","AES樹脂","ACS樹脂","SAN樹脂","MS樹脂","COP","COC","ポリメチルペンテン","ポリケトン","ポリアリレート","ポリシクロヘキシレンジメチレンテレフタレート","ナイロン46","ナイロン610","ナイロン612","ナイロン11","ナイロンMXD6","半芳香族ポリアミド","PPA","変性PPE","POMホモポリマー","POMコポリマー","PTT","PETG","PCTG"],"耐熱・フッ素系樹脂追加":["LCP","PPSU","PESU","PSU","PEI","PAI","PBI","PAEK","PEK","PEKEKK","PEEK強化材","熱可塑性ポリイミド","ポリベンゾオキサゾール","ポリフェニルスルホン","ECTFE","PVF","THV","フッ素系共重合樹脂","非晶質フッ素樹脂"],"熱硬化・生分解性樹脂追加":["ビスマレイミド樹脂","シアネートエステル樹脂","ベンゾオキサジン樹脂","フラン樹脂","ジアリルフタレート樹脂","アルキド樹脂","レゾルシノール樹脂","ノボラック樹脂","レゾール樹脂","PBS","PBSA","PBAT","PHB","PHBV","PHBH","PGA","PLGA","熱可塑性デンプン","セルロースプロピオネート","セルロースアセテートブチレート","ニトロセルロース","再生セルロース"],"エラストマー・発泡・複合樹脂追加":["TPO","TPV","TPEE","TPA","TPS","SEPS","SIS","水素化スチレン系エラストマー","ポリエーテル系TPU","ポリエステル系TPU","EPS","XPS","EPP","EPE","発泡PVC","発泡PET","発泡シリコーン","発泡ポリイミド","硬質ポリウレタンフォーム","軟質ポリウレタンフォーム","メラミンフォーム","CFRTP","GFRTP","長繊維強化熱可塑性樹脂","短繊維強化熱可塑性樹脂","ガラスビーズ充填樹脂","タルク充填樹脂","炭酸カルシウム充填樹脂","導電性樹脂","難燃性樹脂","PC/ABSアロイ","PA/PPEアロイ","PC/PBTアロイ","PP/EPDMアロイ","木粉樹脂複合材"],"衣類・天然繊維":["亜麻","苧麻","大麻繊維","ジュート","ケナフ","カポック","メリノウール","カシミヤ","モヘア","アンゴラ","アルパカ","キャメル毛","ヤク毛","野蚕絹","フィブロイン","セリシン"],"衣類・化学繊維":["ビスコースレーヨン","キュプラ","モダール","アセテート繊維","トリアセテート繊維","PET繊維","PTT繊維","PBT繊維","ナイロン6繊維","ナイロン66繊維","モダクリル繊維","ポリウレタン繊維","ポリプロピレン繊維","ポリエチレン繊維","ビニロン","ポリ乳酸繊維","再生ポリエステル繊維"],"染料・染色方式":["直接染料","酸性染料","酸性媒染染料","塩基性染料","カチオン染料","反応染料","分散染料","建染染料","硫化染料","ナフトール染料","金属錯塩染料","溶剤染料","蛍光染料","天然染料","合成染料","酸化染料","アゾ染料","アントラキノン染料","インジゴイド染料","トリフェニルメタン染料","フタロシアニン染料","キサンテン染料","メチン染料","ポリメチン染料","ニトロ染料","ニトロソ染料"],"染料・個別色素":["インジゴ","インジルビン","アリザリン","プルプリン","カルミン酸","ラッカイン酸","クルクミン","クロシン","クロセチン","ベルベリン","ルチン","ケルセチン","ヘマトキシリン","ヘマテイン","ブラジリン","ブラジレイン","シコニン","ロウソン","ユグロン","タンニン酸","カテキン","アントシアニン","メチレンブルー","クリスタルバイオレット","マラカイトグリーン","ローダミンB","ローダミン6G","フルオレセイン","エオシンY","コンゴーレッド","メチルオレンジ","アシッドレッド18","アシッドブルー9","リアクティブブラック5","リアクティブブルー19","ディスパースブルー56","ディスパースレッド60","バットブルー1","サルファーブラック1"],"顔料・着色材":["亜鉛華","リトポン","ランプブラック","黒鉛顔料","ベンガラ","黄酸化鉄","黒酸化鉄","群青","紺青","酸化クロム緑","コバルトブルー","コバルトグリーン","ビスマスバナデート","カドミウム黄","カドミウム赤","鉛白","黄鉛","モリブデートオレンジ","フタロシアニンブルー","フタロシアニングリーン","キナクリドン顔料","ジケトピロロピロール顔料","ペリレン顔料","ペリノン顔料","イソインドリノン顔料","ジオキサジンバイオレット","アゾ系有機顔料","ジスアゾ顔料","レーキ顔料","アルミニウム顔料","真珠光沢顔料","雲母チタン顔料","蛍光顔料","蓄光顔料"],"衣類・染色加工剤":["ミョウバン","硫酸アルミニウム","硫酸第一鉄","酢酸アルミニウム","ハイドロサルファイト","蛍光増白剤","スチルベン系増白剤","シリコーン柔軟剤","第四級アンモニウム系柔軟剤","繊維用撥水剤","フッ素系撥水剤","シリコーン系撥水剤","ウレタン系繊維加工剤","アクリル系繊維加工剤","防しわ加工樹脂","難燃加工剤","帯電防止剤","染料固着剤","分散剤","均染剤","浸透剤","精練剤"],"塗料・樹脂系":["油性塗料","水性塗料","溶剤系塗料","粉体塗料","アクリル樹脂塗料","アクリルシリコーン塗料","シリコーン樹脂塗料","ポリウレタン塗料","エポキシ樹脂塗料","フッ素樹脂塗料","ポリエステル樹脂塗料","不飽和ポリエステル塗料","メラミン樹脂塗料","フェノール樹脂塗料","尿素樹脂塗料","塩化ビニル樹脂塗料","塩化ゴム塗料","ニトロセルロースラッカー","アクリルラッカー","水性エマルション塗料","無機塗料","ケイ酸塩塗料","ゾルゲル塗料","UV硬化塗料","電子線硬化塗料","電着塗料"],"木材・表面仕上げ材":["オイルステイン","水性ステイン","溶剤型ステイン","顔料系ステイン","染料系ステイン","浸透性木材保護塗料","造膜型木材保護塗料","木材用ニス","油性ニス","水性ニス","ウレタンニス","セラックニス","セラック","ウルシオール","カシュー樹脂塗料","柿渋","亜麻仁油","桐油","荏油","クルミ油","ボイル油","スタンド油","木材用オイルフィニッシュ","ハードワックスオイル","蜜蝋","カルナバワックス","キャンデリラワックス","パラフィンワックス","マイクロクリスタリンワックス","木材用シーラー","サンディングシーラー","木材用目止め剤"],"塗料・機能別":["プライマー","下塗り塗料","中塗り塗料","上塗り塗料","クリヤー塗料","つや消し塗料","半つや塗料","防錆塗料","ジンクリッチペイント","防食塗料","耐熱塗料","耐火塗料","発泡性耐火塗料","防水塗料","遮熱塗料","断熱塗料","防汚塗料","船底防汚塗料","防カビ塗料","抗菌塗料","導電性塗料","絶縁塗料","電磁波シールド塗料","光触媒塗料","撥水塗料","親水性塗料","耐薬品塗料","耐摩耗塗料","道路標示塗料","自動車用ベースコート","自動車用クリヤーコート","金属用焼付塗料","プラスチック用密着プライマー"],"塗料・溶剤と添加剤":["ミネラルスピリット","テレピン油","ナフサ","メチルイソブチルケトン","プロピレングリコールメチルエーテル","プロピレングリコールメチルエーテルアセテート","造膜助剤","消泡剤","レベリング剤","増粘剤","沈降防止剤","湿潤分散剤","紫外線吸収剤","ヒンダードアミン系光安定剤","酸化防止剤","コバルト系乾燥剤","マンガン系乾燥剤","ジルコニウム系乾燥剤","ポリアミン硬化剤","ポリアミド硬化剤","ポリイソシアネート硬化剤","酸無水物硬化剤","光重合開始剤","シランカップリング剤","体質顔料","艶消しシリカ"],"接地物体（アース接続物）":["全接地物体（アース接続物全般）"],"毛髪用薬剤・美容施術剤":["酸化染毛剤","白髪染め","ヘアマニキュア","ヘナ","カラートリートメント","ブリーチ剤","脱染剤","コールドパーマ剤","デジタルパーマ剤","パーマ用還元剤","パーマ用酸化剤","ストレートパーマ剤","縮毛矯正1剤","縮毛矯正2剤","パラフェニレンジアミン","トルエンジアミン","レゾルシン","チオグリコール酸","システイン","システアミン","グリセリルモノチオグリコレート（GMT）","スピエラ（ラクトンチオール）","アンモニア","モノエタノールアミン","過酸化水素","臭素酸ナトリウム","過硫酸アンモニウム","過硫酸カリウム","過硫酸ナトリウム"],"畳・和室":["畳","天然畳","化学畳","い草","和紙畳表","樹脂畳表","稲わら","畳床","畳縁","木質繊維板","畳用接着剤","畳用染料","畳用防カビ剤","障子","障子紙","ふすま","襖紙","欄間","床の間","敷居","鴨居"],"住宅・建築物":["住宅","集合住宅","木造建築","鉄筋コンクリート建築","鉄骨建築","屋根","瓦","スレート屋根","雨樋","外壁","内壁","天井","床","柱","梁","基礎","窓","窓枠","網戸","玄関扉","引き戸","シャッター","階段","手すり","ベランダ","壁紙","フローリング","クッションフロア","カーペット","タイル","OSB","防湿シート","防水シート","透湿防水シート","漆喰","珪藻土壁","目地材","コーキング材"],"家具・寝具":["机","椅子","座椅子","食卓","棚","本棚","食器棚","タンス","収納箱","衣装ケース","ソファ","ベッド","ベッドフレーム","マットレス","スプリングマットレス","低反発マットレス","高反発マットレス","敷布団","掛布団","羽毛布団","毛布","枕","枕カバー","シーツ","ベッドパッド","座布団","クッション","カーテン","ブラインド","ロールスクリーン","すのこ","ハンガー"],"家電・電子機器":["冷蔵庫","冷凍庫","洗濯機","乾燥機","掃除機","炊飯器","電子レンジ","オーブン","トースター","電気ケトル","食器洗い機","IH調理器","エアコン","扇風機","空気清浄機","加湿器","除湿機","電気ストーブ","カーボンヒーター","グラファイトヒーター","ドライヤー","電気シェーバー","テレビ","液晶モニター","有機ELディスプレイ","スマートフォン","タブレット","ノートPC","デスクトップPC","ミニPC","ゲーム機","ゲームコントローラー","スピーカー","イヤホン","ヘッドホン","マイク","カメラ","プリンター","ルーター","モデム","電源アダプター","延長コード","電源タップ","プリント基板","集積回路","コンデンサ","抵抗器","インダクタ","トランス","ダイオード","トランジスタ","コネクタ","ヒューズ","リレー","モーター","HDD","SSD","USBメモリ","SDカード","CD","DVD","ブルーレイディスク"],"衣類・身の回り品":["Tシャツ","シャツ","ポロシャツ","セーター","パーカー","ジャケット","コート","ダウンジャケット","ズボン","ジーンズ","スカート","下着","靴下","タイツ","手袋","帽子","マフラー","ネックウォーマー","靴","革靴","スニーカー","サンダル","長靴","ベルト","財布","バッグ","リュック","傘","眼鏡","コンタクトレンズ","腕時計","ファスナー","ボタン","面ファスナー","靴ひも"],"台所・食器":["鍋","フライパン","土鍋","圧力鍋","やかん","包丁","まな板","ざる","ボウル","皿","茶碗","箸","スプーン","フォーク","コップ","マグカップ","水筒","保存容器","ラップ","アルミホイル","クッキングシート","スポンジ","たわし","鍋つかみ","ふきん","食器用洗剤"],"美容・衛生用品":["石鹸","ボディソープ","シャンプー","リンス","コンディショナー","ヘアトリートメント","ヘアオイル","ヘアワックス","ヘアジェル","ヘアスプレー","化粧水","乳液","美容液","保湿クリーム","日焼け止め","ファンデーション","口紅","マスカラ","香水","制汗剤","歯磨き粉","歯ブラシ","デンタルフロス","マウスウォッシュ","綿棒","ティッシュペーパー","トイレットペーパー","ウェットティッシュ","タオル","バスタオル","マスク","絆創膏","ガーゼ","包帯"],"食品・飲料":["米飯","玄米","もち米","小麦粉","片栗粉","パン","うどん","そば麺","そうめん","パスタ","ラーメン","餅","豆腐","納豆","味噌","醤油","食酢","食塩","砂糖","蜂蜜","牛乳","豆乳","ヨーグルト","チーズ","バター","マーガリン","卵白","卵黄","鶏卵","鶏肉","豚肉","牛肉","羊肉","ハム","ソーセージ","ベーコン","かまぼこ","ちくわ","ツナ缶","海苔","寒天","ゼラチン","こんにゃく","漬物","キムチ","ジャム","チョコレート","ココア","コーヒー","緑茶","紅茶","麦茶","炭酸水","果汁","スポーツ飲料","オリーブ油","ごま油","菜種油","米油","マヨネーズ","ケチャップ","胡椒","唐辛子","カレー粉"],"交通・機械":["自動車","電気自動車","ハイブリッド車","トラック","バス","オートバイ","自転車","電動自転車","鉄道車両","新幹線","航空機","ヘリコプター","船舶","潜水艦","タイヤ","ホイール","ブレーキパッド","エンジン","変速機","車体","燃料タンク","ラジエーター","排気管","ベアリング","歯車","チェーン","ベルトコンベヤ","油圧シリンダー","ポンプ","バルブ","配管"],"文具・包装・紙製品":["コピー用紙","新聞紙","段ボール","厚紙","画用紙","和紙","クラフト紙","感熱紙","写真用紙","封筒","ノート","書籍","鉛筆","シャープペンシル","ボールペン","万年筆","消しゴム","定規","はさみ","ホチキス","クリップ","セロハンテープ","養生テープ","ガムテープ","両面テープ","気泡緩衝材","紙袋","レジ袋","ペットボトル","缶","ガラス瓶"],"運動・遊具":["野球ボール","野球バット","グローブ","ミット","バスケットボール","バスケットゴール","ゴールネット","サッカーボール","テニスボール","ラケット","バレーボール","卓球球","卓球ラケット","ダンベル","バーベル","ウェイトプレート","パワーラック","トレーニングベンチ","トレーニングチューブ","縄跳び","ヨガマット","人工芝","天然芝","跳び箱","鉄棒"],"自然環境・地形":["霜","雹","雲","砂浜","海底堆積物","溶岩","泥炭","腐葉土","赤土","黒土","粘土質土壌","砂質土壌","森林土壌","砂漠砂","黄砂","海塩粒子","宇宙塵","隕石","星間塵"],"燃料・潤滑・洗浄用品":["液化天然ガス","バイオディーゼル","練炭","コークス","エンジンオイル","ギアオイル","切削油","作動油","ブレーキ液","不凍液","洗濯洗剤","柔軟剤","酸素系漂白剤","塩素系漂白剤","ガラスクリーナー","床用ワックス","重曹","クエン酸洗浄剤"],"医療・介護用品":["注射器","注射針","点滴バッグ","点滴チューブ","カテーテル","人工関節","人工歯根","義歯","歯科用レジン","歯科用セメント","歯列矯正器具","医療用手袋","手術用マスク","体温計","血圧計","聴診器","補聴器","車椅子","杖","歩行器","介護ベッド","紙おむつ","吸水パッド"],"廃棄物・再生材料":["生ごみ","廃紙","古新聞","古布","廃プラスチック","廃タイヤ","廃ガラス","廃金属","廃木材","廃油","焼却灰","飛灰","汚泥","下水汚泥","建設廃材","電子廃棄物","再生紙","再生樹脂","再生骨材","堆肥"],"鉱物・宝石追加":["アパタイト","モナズ石","ゼノタイム","ジルコン","ルチル","イルメナイト","チタン石","灰重石","鉄マンガン重石","輝水鉛鉱","斑銅鉱","輝銅鉱","銅藍","硫砒鉄鉱","辰砂","鶏冠石","雄黄","輝安鉱","輝蒼鉛鉱","自然銅","自然銀","自然金","自然硫黄","磁硫鉄鉱","褐鉄鉱","針鉄鉱","クロム鉄鉱","スピネル","ルビー","サファイア","エメラルド","アクアマリン","モルガナイト","ヘリオドール","トパーズ","ペリドット","タンザナイト","アイオライト","アンダリュサイト","カイヤナイト","シリマナイト","十字石","紅柱石","菫青石","電気石","アンドラダイト","グロッシュラー","アルマンディン","パイロープ","スペサルティン","ラブラドライト","ムーンストーン","サンストーン","アマゾナイト","オパール","玉髄","瑪瑙","碧玉","紅玉髄","ラピスラズリ","ソーダライト","アズライト","マラカイト","クリソコラ","ロードクロサイト","ロードナイト","ターコイズ","スギライト","チャロアイト","セレスタイト","重晶石","硬石膏","天青石","霰石","菱鉄鉱","菱亜鉛鉱","菱苦土石"],"食品添加物・原料":["アスコルビン酸ナトリウム","エリソルビン酸","エリソルビン酸ナトリウム","ソルビン酸","ソルビン酸カリウム","安息香酸ナトリウム","プロピオン酸カルシウム","亜硝酸ナトリウム","グルタミン酸ナトリウム","イノシン酸二ナトリウム","グアニル酸二ナトリウム","キサンタンガム","グァーガム","ローカストビーンガム","タラガム","ジェランガム","カラギーナン","ペクチン","アルギン酸ナトリウム","カルボキシメチルセルロース","アラビアガム","スクラロース","アセスルファムカリウム","アスパルテーム","ステビオール配糖体","エリスリトール","キシリトール","マルチトール","ソルビトール","トレハロース","デキストリン","難消化性デキストリン","イヌリン","レシチン","ショ糖脂肪酸エステル","グリセリン脂肪酸エステル"],"木材・樹種":["杉材","檜材","松材","唐松材","樅材","栂材","米松材","米杉材","スプルース材","パイン材","オーク材","ウォールナット材","メープル材","チェリー材","ビーチ材","バーチ材","アッシュ材","チーク材","マホガニー材","ローズウッド材","エボニー材","アカシア材","ラバーウッド材","バルサ材","桐材","欅材","栗材","楢材","タモ材","竹材","コルク材"],"工業用セラミックス・耐火物":["アルミナセラミックス","ジルコニアセラミックス","窒化アルミニウムセラミックス","窒化ケイ素セラミックス","炭化ケイ素セラミックス","炭化ホウ素セラミックス","ムライト","コージェライト","ステアタイト","フォルステライト","チタン酸ストロンチウム","チタン酸ジルコン酸鉛","フェライト磁石","サマリウムコバルト磁石","ネオジム磁石","アルニコ磁石","シャモット煉瓦","マグネシア煉瓦","珪石煉瓦","アルミナ煉瓦","耐火キャスタブル","セラミックファイバー"],"道路・インフラ":["アスファルト舗装","コンクリート舗装","透水性舗装","側溝","マンホール","グレーチング","ガードレール","道路標識","信号機","電柱","送電鉄塔","架空送電線","地下電力ケーブル","光ファイバーケーブル","水道管","下水管","ガス管","橋梁","トンネル","堤防","護岸","消波ブロック","擁壁","防音壁","線路","枕木","バラスト","踏切","ホームドア"],"農業・園芸資材":["培養土","赤玉土","鹿沼土","日向土","バーミキュライト","パーライト","ピートモス","ココピート","バーク堆肥","牛糞堆肥","鶏糞堆肥","油かす","骨粉","魚粉","化成肥料","尿素肥料","硫安","過リン酸石灰","苦土石灰","草木灰","育苗ポット","植木鉢","プランター","防草シート","農業用マルチフィルム","寒冷紗","遮光ネット","不織布トンネル","支柱","園芸用結束材"],"直鎖アルカン":["ノナン","デカン","ウンデカン","ドデカン","トリデカン","テトラデカン","ペンタデカン","ヘキサデカン","ヘプタデカン","オクタデカン","ノナデカン","イコサン"],"カルボン酸・脂肪酸":["吉草酸","カプロン酸","エナント酸","カプリル酸","ペラルゴン酸","カプリン酸","ウンデカン酸","ラウリン酸","トリデカン酸","ミリスチン酸","ペンタデカン酸","ヘプタデカン酸","フェニル酢酸","アクリル酸","メタクリル酸","クロトン酸","リノール酸","リノレン酸"],"有機エステル・ギ酸":["ギ酸メチル（直鎖アルキルエステル）","ギ酸エチル（直鎖アルキルエステル）","ギ酸プロピル（直鎖アルキルエステル）","ギ酸ブチル（直鎖アルキルエステル）","ギ酸ペンチル（直鎖アルキルエステル）","ギ酸ヘキシル（直鎖アルキルエステル）","ギ酸ヘプチル（直鎖アルキルエステル）","ギ酸オクチル（直鎖アルキルエステル）","ギ酸ノニル（直鎖アルキルエステル）","ギ酸デシル（直鎖アルキルエステル）","ギ酸ウンデシル（直鎖アルキルエステル）","ギ酸ドデシル（直鎖アルキルエステル）","ギ酸トリデシル（直鎖アルキルエステル）","ギ酸テトラデシル（直鎖アルキルエステル）","ギ酸ペンタデシル（直鎖アルキルエステル）","ギ酸ヘキサデシル（直鎖アルキルエステル）","ギ酸ヘプタデシル（直鎖アルキルエステル）","ギ酸オクタデシル（直鎖アルキルエステル）"],"有機エステル・酢酸":["酢酸メチル（直鎖アルキルエステル）","酢酸エチル（直鎖アルキルエステル）","酢酸プロピル（直鎖アルキルエステル）","酢酸ブチル（直鎖アルキルエステル）","酢酸ペンチル（直鎖アルキルエステル）","酢酸ヘキシル（直鎖アルキルエステル）","酢酸ヘプチル（直鎖アルキルエステル）","酢酸オクチル（直鎖アルキルエステル）","酢酸ノニル（直鎖アルキルエステル）","酢酸デシル（直鎖アルキルエステル）","酢酸ウンデシル（直鎖アルキルエステル）","酢酸ドデシル（直鎖アルキルエステル）","酢酸トリデシル（直鎖アルキルエステル）","酢酸テトラデシル（直鎖アルキルエステル）","酢酸ペンタデシル（直鎖アルキルエステル）","酢酸ヘキサデシル（直鎖アルキルエステル）","酢酸ヘプタデシル（直鎖アルキルエステル）","酢酸オクタデシル（直鎖アルキルエステル）"],"有機エステル・プロピオン酸":["プロピオン酸メチル（直鎖アルキルエステル）","プロピオン酸エチル（直鎖アルキルエステル）","プロピオン酸プロピル（直鎖アルキルエステル）","プロピオン酸ブチル（直鎖アルキルエステル）","プロピオン酸ペンチル（直鎖アルキルエステル）","プロピオン酸ヘキシル（直鎖アルキルエステル）","プロピオン酸ヘプチル（直鎖アルキルエステル）","プロピオン酸オクチル（直鎖アルキルエステル）","プロピオン酸ノニル（直鎖アルキルエステル）","プロピオン酸デシル（直鎖アルキルエステル）","プロピオン酸ウンデシル（直鎖アルキルエステル）","プロピオン酸ドデシル（直鎖アルキルエステル）","プロピオン酸トリデシル（直鎖アルキルエステル）","プロピオン酸テトラデシル（直鎖アルキルエステル）","プロピオン酸ペンタデシル（直鎖アルキルエステル）","プロピオン酸ヘキサデシル（直鎖アルキルエステル）","プロピオン酸ヘプタデシル（直鎖アルキルエステル）","プロピオン酸オクタデシル（直鎖アルキルエステル）"],"有機エステル・酪酸":["酪酸メチル（直鎖アルキルエステル）","酪酸エチル（直鎖アルキルエステル）","酪酸プロピル（直鎖アルキルエステル）","酪酸ブチル（直鎖アルキルエステル）","酪酸ペンチル（直鎖アルキルエステル）","酪酸ヘキシル（直鎖アルキルエステル）","酪酸ヘプチル（直鎖アルキルエステル）","酪酸オクチル（直鎖アルキルエステル）","酪酸ノニル（直鎖アルキルエステル）","酪酸デシル（直鎖アルキルエステル）","酪酸ウンデシル（直鎖アルキルエステル）","酪酸ドデシル（直鎖アルキルエステル）","酪酸トリデシル（直鎖アルキルエステル）","酪酸テトラデシル（直鎖アルキルエステル）","酪酸ペンタデシル（直鎖アルキルエステル）","酪酸ヘキサデシル（直鎖アルキルエステル）","酪酸ヘプタデシル（直鎖アルキルエステル）","酪酸オクタデシル（直鎖アルキルエステル）"],"有機エステル・吉草酸":["吉草酸メチル（直鎖アルキルエステル）","吉草酸エチル（直鎖アルキルエステル）","吉草酸プロピル（直鎖アルキルエステル）","吉草酸ブチル（直鎖アルキルエステル）","吉草酸ペンチル（直鎖アルキルエステル）","吉草酸ヘキシル（直鎖アルキルエステル）","吉草酸ヘプチル（直鎖アルキルエステル）","吉草酸オクチル（直鎖アルキルエステル）","吉草酸ノニル（直鎖アルキルエステル）","吉草酸デシル（直鎖アルキルエステル）","吉草酸ウンデシル（直鎖アルキルエステル）","吉草酸ドデシル（直鎖アルキルエステル）","吉草酸トリデシル（直鎖アルキルエステル）","吉草酸テトラデシル（直鎖アルキルエステル）","吉草酸ペンタデシル（直鎖アルキルエステル）","吉草酸ヘキサデシル（直鎖アルキルエステル）","吉草酸ヘプタデシル（直鎖アルキルエステル）","吉草酸オクタデシル（直鎖アルキルエステル）"],"有機エステル・カプロン酸":["カプロン酸メチル（直鎖アルキルエステル）","カプロン酸エチル（直鎖アルキルエステル）","カプロン酸プロピル（直鎖アルキルエステル）","カプロン酸ブチル（直鎖アルキルエステル）","カプロン酸ペンチル（直鎖アルキルエステル）","カプロン酸ヘキシル（直鎖アルキルエステル）","カプロン酸ヘプチル（直鎖アルキルエステル）","カプロン酸オクチル（直鎖アルキルエステル）","カプロン酸ノニル（直鎖アルキルエステル）","カプロン酸デシル（直鎖アルキルエステル）","カプロン酸ウンデシル（直鎖アルキルエステル）","カプロン酸ドデシル（直鎖アルキルエステル）","カプロン酸トリデシル（直鎖アルキルエステル）","カプロン酸テトラデシル（直鎖アルキルエステル）","カプロン酸ペンタデシル（直鎖アルキルエステル）","カプロン酸ヘキサデシル（直鎖アルキルエステル）","カプロン酸ヘプタデシル（直鎖アルキルエステル）","カプロン酸オクタデシル（直鎖アルキルエステル）"],"有機エステル・エナント酸":["エナント酸メチル（直鎖アルキルエステル）","エナント酸エチル（直鎖アルキルエステル）","エナント酸プロピル（直鎖アルキルエステル）","エナント酸ブチル（直鎖アルキルエステル）","エナント酸ペンチル（直鎖アルキルエステル）","エナント酸ヘキシル（直鎖アルキルエステル）","エナント酸ヘプチル（直鎖アルキルエステル）","エナント酸オクチル（直鎖アルキルエステル）","エナント酸ノニル（直鎖アルキルエステル）","エナント酸デシル（直鎖アルキルエステル）","エナント酸ウンデシル（直鎖アルキルエステル）","エナント酸ドデシル（直鎖アルキルエステル）","エナント酸トリデシル（直鎖アルキルエステル）","エナント酸テトラデシル（直鎖アルキルエステル）","エナント酸ペンタデシル（直鎖アルキルエステル）","エナント酸ヘキサデシル（直鎖アルキルエステル）","エナント酸ヘプタデシル（直鎖アルキルエステル）","エナント酸オクタデシル（直鎖アルキルエステル）"],"有機エステル・カプリル酸":["カプリル酸メチル（直鎖アルキルエステル）","カプリル酸エチル（直鎖アルキルエステル）","カプリル酸プロピル（直鎖アルキルエステル）","カプリル酸ブチル（直鎖アルキルエステル）","カプリル酸ペンチル（直鎖アルキルエステル）","カプリル酸ヘキシル（直鎖アルキルエステル）","カプリル酸ヘプチル（直鎖アルキルエステル）","カプリル酸オクチル（直鎖アルキルエステル）","カプリル酸ノニル（直鎖アルキルエステル）","カプリル酸デシル（直鎖アルキルエステル）","カプリル酸ウンデシル（直鎖アルキルエステル）","カプリル酸ドデシル（直鎖アルキルエステル）","カプリル酸トリデシル（直鎖アルキルエステル）","カプリル酸テトラデシル（直鎖アルキルエステル）","カプリル酸ペンタデシル（直鎖アルキルエステル）","カプリル酸ヘキサデシル（直鎖アルキルエステル）","カプリル酸ヘプタデシル（直鎖アルキルエステル）","カプリル酸オクタデシル（直鎖アルキルエステル）"],"有機エステル・ペラルゴン酸":["ペラルゴン酸メチル（直鎖アルキルエステル）","ペラルゴン酸エチル（直鎖アルキルエステル）","ペラルゴン酸プロピル（直鎖アルキルエステル）","ペラルゴン酸ブチル（直鎖アルキルエステル）","ペラルゴン酸ペンチル（直鎖アルキルエステル）","ペラルゴン酸ヘキシル（直鎖アルキルエステル）","ペラルゴン酸ヘプチル（直鎖アルキルエステル）","ペラルゴン酸オクチル（直鎖アルキルエステル）","ペラルゴン酸ノニル（直鎖アルキルエステル）","ペラルゴン酸デシル（直鎖アルキルエステル）","ペラルゴン酸ウンデシル（直鎖アルキルエステル）","ペラルゴン酸ドデシル（直鎖アルキルエステル）","ペラルゴン酸トリデシル（直鎖アルキルエステル）","ペラルゴン酸テトラデシル（直鎖アルキルエステル）","ペラルゴン酸ペンタデシル（直鎖アルキルエステル）","ペラルゴン酸ヘキサデシル（直鎖アルキルエステル）","ペラルゴン酸ヘプタデシル（直鎖アルキルエステル）","ペラルゴン酸オクタデシル（直鎖アルキルエステル）"],"有機エステル・カプリン酸":["カプリン酸メチル（直鎖アルキルエステル）","カプリン酸エチル（直鎖アルキルエステル）","カプリン酸プロピル（直鎖アルキルエステル）","カプリン酸ブチル（直鎖アルキルエステル）","カプリン酸ペンチル（直鎖アルキルエステル）","カプリン酸ヘキシル（直鎖アルキルエステル）","カプリン酸ヘプチル（直鎖アルキルエステル）","カプリン酸オクチル（直鎖アルキルエステル）","カプリン酸ノニル（直鎖アルキルエステル）","カプリン酸デシル（直鎖アルキルエステル）","カプリン酸ウンデシル（直鎖アルキルエステル）","カプリン酸ドデシル（直鎖アルキルエステル）","カプリン酸トリデシル（直鎖アルキルエステル）","カプリン酸テトラデシル（直鎖アルキルエステル）","カプリン酸ペンタデシル（直鎖アルキルエステル）","カプリン酸ヘキサデシル（直鎖アルキルエステル）","カプリン酸ヘプタデシル（直鎖アルキルエステル）","カプリン酸オクタデシル（直鎖アルキルエステル）"],"有機エステル・ウンデカン酸":["ウンデカン酸メチル（直鎖アルキルエステル）","ウンデカン酸エチル（直鎖アルキルエステル）","ウンデカン酸プロピル（直鎖アルキルエステル）","ウンデカン酸ブチル（直鎖アルキルエステル）","ウンデカン酸ペンチル（直鎖アルキルエステル）","ウンデカン酸ヘキシル（直鎖アルキルエステル）","ウンデカン酸ヘプチル（直鎖アルキルエステル）","ウンデカン酸オクチル（直鎖アルキルエステル）","ウンデカン酸ノニル（直鎖アルキルエステル）","ウンデカン酸デシル（直鎖アルキルエステル）","ウンデカン酸ウンデシル（直鎖アルキルエステル）","ウンデカン酸ドデシル（直鎖アルキルエステル）","ウンデカン酸トリデシル（直鎖アルキルエステル）","ウンデカン酸テトラデシル（直鎖アルキルエステル）","ウンデカン酸ペンタデシル（直鎖アルキルエステル）","ウンデカン酸ヘキサデシル（直鎖アルキルエステル）","ウンデカン酸ヘプタデシル（直鎖アルキルエステル）","ウンデカン酸オクタデシル（直鎖アルキルエステル）"],"有機エステル・ラウリン酸":["ラウリン酸メチル（直鎖アルキルエステル）","ラウリン酸エチル（直鎖アルキルエステル）","ラウリン酸プロピル（直鎖アルキルエステル）","ラウリン酸ブチル（直鎖アルキルエステル）","ラウリン酸ペンチル（直鎖アルキルエステル）","ラウリン酸ヘキシル（直鎖アルキルエステル）","ラウリン酸ヘプチル（直鎖アルキルエステル）","ラウリン酸オクチル（直鎖アルキルエステル）","ラウリン酸ノニル（直鎖アルキルエステル）","ラウリン酸デシル（直鎖アルキルエステル）","ラウリン酸ウンデシル（直鎖アルキルエステル）","ラウリン酸ドデシル（直鎖アルキルエステル）","ラウリン酸トリデシル（直鎖アルキルエステル）","ラウリン酸テトラデシル（直鎖アルキルエステル）","ラウリン酸ペンタデシル（直鎖アルキルエステル）","ラウリン酸ヘキサデシル（直鎖アルキルエステル）","ラウリン酸ヘプタデシル（直鎖アルキルエステル）","ラウリン酸オクタデシル（直鎖アルキルエステル）"],"有機エステル・トリデカン酸":["トリデカン酸メチル（直鎖アルキルエステル）","トリデカン酸エチル（直鎖アルキルエステル）","トリデカン酸プロピル（直鎖アルキルエステル）","トリデカン酸ブチル（直鎖アルキルエステル）","トリデカン酸ペンチル（直鎖アルキルエステル）","トリデカン酸ヘキシル（直鎖アルキルエステル）","トリデカン酸ヘプチル（直鎖アルキルエステル）","トリデカン酸オクチル（直鎖アルキルエステル）","トリデカン酸ノニル（直鎖アルキルエステル）","トリデカン酸デシル（直鎖アルキルエステル）","トリデカン酸ウンデシル（直鎖アルキルエステル）","トリデカン酸ドデシル（直鎖アルキルエステル）","トリデカン酸トリデシル（直鎖アルキルエステル）","トリデカン酸テトラデシル（直鎖アルキルエステル）","トリデカン酸ペンタデシル（直鎖アルキルエステル）","トリデカン酸ヘキサデシル（直鎖アルキルエステル）","トリデカン酸ヘプタデシル（直鎖アルキルエステル）","トリデカン酸オクタデシル（直鎖アルキルエステル）"],"有機エステル・ミリスチン酸":["ミリスチン酸メチル（直鎖アルキルエステル）","ミリスチン酸エチル（直鎖アルキルエステル）","ミリスチン酸プロピル（直鎖アルキルエステル）","ミリスチン酸ブチル（直鎖アルキルエステル）","ミリスチン酸ペンチル（直鎖アルキルエステル）","ミリスチン酸ヘキシル（直鎖アルキルエステル）","ミリスチン酸ヘプチル（直鎖アルキルエステル）","ミリスチン酸オクチル（直鎖アルキルエステル）","ミリスチン酸ノニル（直鎖アルキルエステル）","ミリスチン酸デシル（直鎖アルキルエステル）","ミリスチン酸ウンデシル（直鎖アルキルエステル）","ミリスチン酸ドデシル（直鎖アルキルエステル）","ミリスチン酸トリデシル（直鎖アルキルエステル）","ミリスチン酸テトラデシル（直鎖アルキルエステル）","ミリスチン酸ペンタデシル（直鎖アルキルエステル）","ミリスチン酸ヘキサデシル（直鎖アルキルエステル）","ミリスチン酸ヘプタデシル（直鎖アルキルエステル）","ミリスチン酸オクタデシル（直鎖アルキルエステル）"],"有機エステル・ペンタデカン酸":["ペンタデカン酸メチル（直鎖アルキルエステル）","ペンタデカン酸エチル（直鎖アルキルエステル）","ペンタデカン酸プロピル（直鎖アルキルエステル）","ペンタデカン酸ブチル（直鎖アルキルエステル）","ペンタデカン酸ペンチル（直鎖アルキルエステル）","ペンタデカン酸ヘキシル（直鎖アルキルエステル）","ペンタデカン酸ヘプチル（直鎖アルキルエステル）","ペンタデカン酸オクチル（直鎖アルキルエステル）","ペンタデカン酸ノニル（直鎖アルキルエステル）","ペンタデカン酸デシル（直鎖アルキルエステル）","ペンタデカン酸ウンデシル（直鎖アルキルエステル）","ペンタデカン酸ドデシル（直鎖アルキルエステル）","ペンタデカン酸トリデシル（直鎖アルキルエステル）","ペンタデカン酸テトラデシル（直鎖アルキルエステル）","ペンタデカン酸ペンタデシル（直鎖アルキルエステル）","ペンタデカン酸ヘキサデシル（直鎖アルキルエステル）","ペンタデカン酸ヘプタデシル（直鎖アルキルエステル）","ペンタデカン酸オクタデシル（直鎖アルキルエステル）"],"有機エステル・パルミチン酸":["パルミチン酸メチル（直鎖アルキルエステル）","パルミチン酸エチル（直鎖アルキルエステル）","パルミチン酸プロピル（直鎖アルキルエステル）","パルミチン酸ブチル（直鎖アルキルエステル）","パルミチン酸ペンチル（直鎖アルキルエステル）","パルミチン酸ヘキシル（直鎖アルキルエステル）","パルミチン酸ヘプチル（直鎖アルキルエステル）","パルミチン酸オクチル（直鎖アルキルエステル）","パルミチン酸ノニル（直鎖アルキルエステル）","パルミチン酸デシル（直鎖アルキルエステル）","パルミチン酸ウンデシル（直鎖アルキルエステル）","パルミチン酸ドデシル（直鎖アルキルエステル）","パルミチン酸トリデシル（直鎖アルキルエステル）","パルミチン酸テトラデシル（直鎖アルキルエステル）","パルミチン酸ペンタデシル（直鎖アルキルエステル）","パルミチン酸ヘキサデシル（直鎖アルキルエステル）","パルミチン酸ヘプタデシル（直鎖アルキルエステル）","パルミチン酸オクタデシル（直鎖アルキルエステル）"],"有機エステル・ヘプタデカン酸":["ヘプタデカン酸メチル（直鎖アルキルエステル）","ヘプタデカン酸エチル（直鎖アルキルエステル）","ヘプタデカン酸プロピル（直鎖アルキルエステル）","ヘプタデカン酸ブチル（直鎖アルキルエステル）","ヘプタデカン酸ペンチル（直鎖アルキルエステル）","ヘプタデカン酸ヘキシル（直鎖アルキルエステル）","ヘプタデカン酸ヘプチル（直鎖アルキルエステル）","ヘプタデカン酸オクチル（直鎖アルキルエステル）","ヘプタデカン酸ノニル（直鎖アルキルエステル）","ヘプタデカン酸デシル（直鎖アルキルエステル）","ヘプタデカン酸ウンデシル（直鎖アルキルエステル）","ヘプタデカン酸ドデシル（直鎖アルキルエステル）","ヘプタデカン酸トリデシル（直鎖アルキルエステル）","ヘプタデカン酸テトラデシル（直鎖アルキルエステル）","ヘプタデカン酸ペンタデシル（直鎖アルキルエステル）","ヘプタデカン酸ヘキサデシル（直鎖アルキルエステル）","ヘプタデカン酸ヘプタデシル（直鎖アルキルエステル）","ヘプタデカン酸オクタデシル（直鎖アルキルエステル）"],"有機エステル・ステアリン酸":["ステアリン酸メチル（直鎖アルキルエステル）","ステアリン酸エチル（直鎖アルキルエステル）","ステアリン酸プロピル（直鎖アルキルエステル）","ステアリン酸ブチル（直鎖アルキルエステル）","ステアリン酸ペンチル（直鎖アルキルエステル）","ステアリン酸ヘキシル（直鎖アルキルエステル）","ステアリン酸ヘプチル（直鎖アルキルエステル）","ステアリン酸オクチル（直鎖アルキルエステル）","ステアリン酸ノニル（直鎖アルキルエステル）","ステアリン酸デシル（直鎖アルキルエステル）","ステアリン酸ウンデシル（直鎖アルキルエステル）","ステアリン酸ドデシル（直鎖アルキルエステル）","ステアリン酸トリデシル（直鎖アルキルエステル）","ステアリン酸テトラデシル（直鎖アルキルエステル）","ステアリン酸ペンタデシル（直鎖アルキルエステル）","ステアリン酸ヘキサデシル（直鎖アルキルエステル）","ステアリン酸ヘプタデシル（直鎖アルキルエステル）","ステアリン酸オクタデシル（直鎖アルキルエステル）"],"有機エステル・安息香酸":["安息香酸メチル（直鎖アルキルエステル）","安息香酸エチル（直鎖アルキルエステル）","安息香酸プロピル（直鎖アルキルエステル）","安息香酸ブチル（直鎖アルキルエステル）","安息香酸ペンチル（直鎖アルキルエステル）","安息香酸ヘキシル（直鎖アルキルエステル）","安息香酸ヘプチル（直鎖アルキルエステル）","安息香酸オクチル（直鎖アルキルエステル）","安息香酸ノニル（直鎖アルキルエステル）","安息香酸デシル（直鎖アルキルエステル）","安息香酸ウンデシル（直鎖アルキルエステル）","安息香酸ドデシル（直鎖アルキルエステル）","安息香酸トリデシル（直鎖アルキルエステル）","安息香酸テトラデシル（直鎖アルキルエステル）","安息香酸ペンタデシル（直鎖アルキルエステル）","安息香酸ヘキサデシル（直鎖アルキルエステル）","安息香酸ヘプタデシル（直鎖アルキルエステル）","安息香酸オクタデシル（直鎖アルキルエステル）"],"有機エステル・フェニル酢酸":["フェニル酢酸メチル（直鎖アルキルエステル）","フェニル酢酸エチル（直鎖アルキルエステル）","フェニル酢酸プロピル（直鎖アルキルエステル）","フェニル酢酸ブチル（直鎖アルキルエステル）","フェニル酢酸ペンチル（直鎖アルキルエステル）","フェニル酢酸ヘキシル（直鎖アルキルエステル）","フェニル酢酸ヘプチル（直鎖アルキルエステル）","フェニル酢酸オクチル（直鎖アルキルエステル）","フェニル酢酸ノニル（直鎖アルキルエステル）","フェニル酢酸デシル（直鎖アルキルエステル）","フェニル酢酸ウンデシル（直鎖アルキルエステル）","フェニル酢酸ドデシル（直鎖アルキルエステル）","フェニル酢酸トリデシル（直鎖アルキルエステル）","フェニル酢酸テトラデシル（直鎖アルキルエステル）","フェニル酢酸ペンタデシル（直鎖アルキルエステル）","フェニル酢酸ヘキサデシル（直鎖アルキルエステル）","フェニル酢酸ヘプタデシル（直鎖アルキルエステル）","フェニル酢酸オクタデシル（直鎖アルキルエステル）"],"有機エステル・アクリル酸":["アクリル酸メチル（直鎖アルキルエステル）","アクリル酸エチル（直鎖アルキルエステル）","アクリル酸プロピル（直鎖アルキルエステル）","アクリル酸ブチル（直鎖アルキルエステル）","アクリル酸ペンチル（直鎖アルキルエステル）","アクリル酸ヘキシル（直鎖アルキルエステル）","アクリル酸ヘプチル（直鎖アルキルエステル）","アクリル酸オクチル（直鎖アルキルエステル）","アクリル酸ノニル（直鎖アルキルエステル）","アクリル酸デシル（直鎖アルキルエステル）","アクリル酸ウンデシル（直鎖アルキルエステル）","アクリル酸ドデシル（直鎖アルキルエステル）","アクリル酸トリデシル（直鎖アルキルエステル）","アクリル酸テトラデシル（直鎖アルキルエステル）","アクリル酸ペンタデシル（直鎖アルキルエステル）","アクリル酸ヘキサデシル（直鎖アルキルエステル）","アクリル酸ヘプタデシル（直鎖アルキルエステル）","アクリル酸オクタデシル（直鎖アルキルエステル）"],"有機エステル・メタクリル酸":["メタクリル酸メチル（直鎖アルキルエステル）","メタクリル酸エチル（直鎖アルキルエステル）","メタクリル酸プロピル（直鎖アルキルエステル）","メタクリル酸ブチル（直鎖アルキルエステル）","メタクリル酸ペンチル（直鎖アルキルエステル）","メタクリル酸ヘキシル（直鎖アルキルエステル）","メタクリル酸ヘプチル（直鎖アルキルエステル）","メタクリル酸オクチル（直鎖アルキルエステル）","メタクリル酸ノニル（直鎖アルキルエステル）","メタクリル酸デシル（直鎖アルキルエステル）","メタクリル酸ウンデシル（直鎖アルキルエステル）","メタクリル酸ドデシル（直鎖アルキルエステル）","メタクリル酸トリデシル（直鎖アルキルエステル）","メタクリル酸テトラデシル（直鎖アルキルエステル）","メタクリル酸ペンタデシル（直鎖アルキルエステル）","メタクリル酸ヘキサデシル（直鎖アルキルエステル）","メタクリル酸ヘプタデシル（直鎖アルキルエステル）","メタクリル酸オクタデシル（直鎖アルキルエステル）"],"有機エステル・クロトン酸":["クロトン酸メチル（直鎖アルキルエステル）","クロトン酸エチル（直鎖アルキルエステル）","クロトン酸プロピル（直鎖アルキルエステル）","クロトン酸ブチル（直鎖アルキルエステル）","クロトン酸ペンチル（直鎖アルキルエステル）","クロトン酸ヘキシル（直鎖アルキルエステル）","クロトン酸ヘプチル（直鎖アルキルエステル）","クロトン酸オクチル（直鎖アルキルエステル）","クロトン酸ノニル（直鎖アルキルエステル）","クロトン酸デシル（直鎖アルキルエステル）","クロトン酸ウンデシル（直鎖アルキルエステル）","クロトン酸ドデシル（直鎖アルキルエステル）","クロトン酸トリデシル（直鎖アルキルエステル）","クロトン酸テトラデシル（直鎖アルキルエステル）","クロトン酸ペンタデシル（直鎖アルキルエステル）","クロトン酸ヘキサデシル（直鎖アルキルエステル）","クロトン酸ヘプタデシル（直鎖アルキルエステル）","クロトン酸オクタデシル（直鎖アルキルエステル）"],"有機エステル・オレイン酸":["オレイン酸メチル（直鎖アルキルエステル）","オレイン酸エチル（直鎖アルキルエステル）","オレイン酸プロピル（直鎖アルキルエステル）","オレイン酸ブチル（直鎖アルキルエステル）","オレイン酸ペンチル（直鎖アルキルエステル）","オレイン酸ヘキシル（直鎖アルキルエステル）","オレイン酸ヘプチル（直鎖アルキルエステル）","オレイン酸オクチル（直鎖アルキルエステル）","オレイン酸ノニル（直鎖アルキルエステル）","オレイン酸デシル（直鎖アルキルエステル）","オレイン酸ウンデシル（直鎖アルキルエステル）","オレイン酸ドデシル（直鎖アルキルエステル）","オレイン酸トリデシル（直鎖アルキルエステル）","オレイン酸テトラデシル（直鎖アルキルエステル）","オレイン酸ペンタデシル（直鎖アルキルエステル）","オレイン酸ヘキサデシル（直鎖アルキルエステル）","オレイン酸ヘプタデシル（直鎖アルキルエステル）","オレイン酸オクタデシル（直鎖アルキルエステル）"],"有機エステル・リノール酸":["リノール酸メチル（直鎖アルキルエステル）","リノール酸エチル（直鎖アルキルエステル）","リノール酸プロピル（直鎖アルキルエステル）","リノール酸ブチル（直鎖アルキルエステル）","リノール酸ペンチル（直鎖アルキルエステル）","リノール酸ヘキシル（直鎖アルキルエステル）","リノール酸ヘプチル（直鎖アルキルエステル）","リノール酸オクチル（直鎖アルキルエステル）","リノール酸ノニル（直鎖アルキルエステル）","リノール酸デシル（直鎖アルキルエステル）","リノール酸ウンデシル（直鎖アルキルエステル）","リノール酸ドデシル（直鎖アルキルエステル）","リノール酸トリデシル（直鎖アルキルエステル）","リノール酸テトラデシル（直鎖アルキルエステル）","リノール酸ペンタデシル（直鎖アルキルエステル）","リノール酸ヘキサデシル（直鎖アルキルエステル）","リノール酸ヘプタデシル（直鎖アルキルエステル）","リノール酸オクタデシル（直鎖アルキルエステル）"],"有機エステル・リノレン酸":["リノレン酸メチル（直鎖アルキルエステル）","リノレン酸エチル（直鎖アルキルエステル）","リノレン酸プロピル（直鎖アルキルエステル）","リノレン酸ブチル（直鎖アルキルエステル）","リノレン酸ペンチル（直鎖アルキルエステル）","リノレン酸ヘキシル（直鎖アルキルエステル）","リノレン酸ヘプチル（直鎖アルキルエステル）","リノレン酸オクチル（直鎖アルキルエステル）","リノレン酸ノニル（直鎖アルキルエステル）","リノレン酸デシル（直鎖アルキルエステル）","リノレン酸ウンデシル（直鎖アルキルエステル）","リノレン酸ドデシル（直鎖アルキルエステル）","リノレン酸トリデシル（直鎖アルキルエステル）","リノレン酸テトラデシル（直鎖アルキルエステル）","リノレン酸ペンタデシル（直鎖アルキルエステル）","リノレン酸ヘキサデシル（直鎖アルキルエステル）","リノレン酸ヘプタデシル（直鎖アルキルエステル）","リノレン酸オクタデシル（直鎖アルキルエステル）"],"無機・有機塩類：塩化":["塩化リチウム","塩化ルビジウム","塩化セシウム","塩化ストロンチウム","塩化バリウム","塩化亜鉛","塩化カドミウム","塩化マンガン(II)","塩化鉄(II)","塩化鉄(III)","塩化コバルト(II)","塩化ニッケル(II)","塩化銅(II)","塩化アルミニウム","塩化鉛(II)"],"無機・有機塩類：臭化":["臭化リチウム","臭化ナトリウム","臭化カリウム","臭化ルビジウム","臭化セシウム","臭化マグネシウム","臭化カルシウム","臭化ストロンチウム","臭化バリウム","臭化亜鉛","臭化カドミウム","臭化マンガン(II)","臭化鉄(II)","臭化鉄(III)","臭化コバルト(II)","臭化ニッケル(II)","臭化銅(II)","臭化アルミニウム","臭化鉛(II)"],"無機・有機塩類：ヨウ化":["ヨウ化リチウム","ヨウ化ナトリウム","ヨウ化カリウム","ヨウ化ルビジウム","ヨウ化セシウム","ヨウ化マグネシウム","ヨウ化カルシウム","ヨウ化ストロンチウム","ヨウ化バリウム","ヨウ化亜鉛","ヨウ化カドミウム","ヨウ化マンガン(II)","ヨウ化鉄(II)","ヨウ化鉄(III)","ヨウ化コバルト(II)","ヨウ化ニッケル(II)","ヨウ化銅(II)","ヨウ化アルミニウム","ヨウ化銀","ヨウ化鉛(II)"],"無機・有機塩類：硝酸":["硝酸リチウム","硝酸ルビジウム","硝酸セシウム","硝酸マグネシウム","硝酸カルシウム","硝酸ストロンチウム","硝酸バリウム","硝酸亜鉛","硝酸カドミウム","硝酸マンガン(II)","硝酸鉄(II)","硝酸鉄(III)","硝酸コバルト(II)","硝酸ニッケル(II)","硝酸銅(II)","硝酸アルミニウム","硝酸銀","硝酸鉛(II)"],"無機・有機塩類：硫酸":["硫酸リチウム","硫酸カリウム","硫酸ルビジウム","硫酸セシウム","硫酸ストロンチウム","硫酸亜鉛","硫酸カドミウム","硫酸マンガン(II)","硫酸鉄(II)","硫酸鉄(III)","硫酸コバルト(II)","硫酸ニッケル(II)","硫酸銅(II)","硫酸銀","硫酸鉛(II)"],"無機・有機塩類：酢酸":["酢酸リチウム","酢酸ナトリウム","酢酸カリウム","酢酸ルビジウム","酢酸セシウム","酢酸マグネシウム","酢酸カルシウム","酢酸ストロンチウム","酢酸バリウム","酢酸亜鉛","酢酸カドミウム","酢酸マンガン(II)","酢酸鉄(II)","酢酸鉄(III)","酢酸コバルト(II)","酢酸ニッケル(II)","酢酸銅(II)","酢酸銀","酢酸鉛(II)"],"直鎖アルコール":["1-プロパンオール","1-ブタンオール","1-ペンタンオール","1-ヘキサンオール","1-ヘプタンオール","1-オクタンオール","1-ノナンオール","1-デカンオール","1-ウンデカンオール","1-ドデカンオール","1-トリデカンオール","1-テトラデカンオール","1-ペンタデカンオール","1-ヘキサデカンオール","1-ヘプタデカンオール","1-オクタデカンオール","1-ノナデカンオール","1-イコサンオール"],"医薬品成分（名称分類）":["アセトアミノフェン","イブプロフェン","ロキソプロフェン","ナプロキセン","ジクロフェナク","アスピリン","セレコキシブ","ファモチジン","オメプラゾール","ランソプラゾール","エソメプラゾール","ラベプラゾール","ボノプラザン","ロラタジン","セチリジン","フェキソフェナジン","ビラスチン","エピナスチン","クロルフェニラミン","ジフェンヒドラミン","アンブロキソール","カルボシステイン","ブロムヘキシン","デキストロメトルファン","アモキシシリン","アンピシリン","セファレキシン","セファゾリン","クラリスロマイシン","アジスロマイシン","ドキシサイクリン","ミノサイクリン","メトロニダゾール","アシクロビル","バラシクロビル","オセルタミビル","メトホルミン","アムロジピン","ロサルタン","テルミサルタン","バルサルタン","アトルバスタチン","ロスバスタチン","プラバスタチン","ヒドロコルチゾン","プレドニゾロン","デキサメタゾン"],"アルミニウム合金規格":["アルミニウム合金 1050","アルミニウム合金 1060","アルミニウム合金 1070","アルミニウム合金 1100","アルミニウム合金 1200","アルミニウム合金 2011","アルミニウム合金 2014","アルミニウム合金 2017","アルミニウム合金 2024","アルミニウム合金 2219","アルミニウム合金 3003","アルミニウム合金 3004","アルミニウム合金 3104","アルミニウム合金 3105","アルミニウム合金 4043","アルミニウム合金 4047","アルミニウム合金 5005","アルミニウム合金 5052","アルミニウム合金 5083","アルミニウム合金 5086","アルミニウム合金 5154","アルミニウム合金 5182","アルミニウム合金 5251","アルミニウム合金 5454","アルミニウム合金 5754","アルミニウム合金 6005","アルミニウム合金 6060","アルミニウム合金 6061","アルミニウム合金 6063","アルミニウム合金 6082","アルミニウム合金 6101","アルミニウム合金 6262","アルミニウム合金 6351","アルミニウム合金 7003","アルミニウム合金 7005","アルミニウム合金 7020","アルミニウム合金 7050","アルミニウム合金 7075","アルミニウム合金 7475"],"ステンレス鋼規格":["SUS201","SUS202","SUS301","SUS302","SUS303","SUS304L","SUS304N","SUS305","SUS309S","SUS310S","SUS316L","SUS316Ti","SUS317L","SUS321","SUS347","SUS403","SUS405","SUS409","SUS410","SUS420J1","SUS420J2","SUS429","SUS434","SUS436L","SUS439","SUS444","SUS630","SUS631","SUS329J1","SUS329J3L","SUS329J4L"],"銅合金規格":["銅合金 C1020","銅合金 C1100","銅合金 C1201","銅合金 C1220","銅合金 C1401","銅合金 C1720","銅合金 C1990","銅合金 C2100","銅合金 C2200","銅合金 C2300","銅合金 C2400","銅合金 C2600","銅合金 C2680","銅合金 C2720","銅合金 C2801","銅合金 C3601","銅合金 C3602","銅合金 C3604","銅合金 C3712","銅合金 C3771","銅合金 C4430","銅合金 C4621","銅合金 C4641","銅合金 C5050","銅合金 C5102","銅合金 C5111","銅合金 C5191","銅合金 C5210","銅合金 C5240","銅合金 C5441","銅合金 C6140","銅合金 C6161","銅合金 C6191","銅合金 C6241","銅合金 C6301","銅合金 C6782","銅合金 C6870","銅合金 C7060","銅合金 C7100","銅合金 C7150","銅合金 C7521","銅合金 C7541","銅合金 C7701"],"鋼材・工具鋼":["SS400","SM400","SM490","SM570","SN400","SN490","S10C","S15C","S20C","S25C","S30C","S35C","S40C","S45C","S50C","S55C","SCM415","SCM420","SCM435","SCM440","SCr415","SCr420","SCr440","SNCM220","SNCM439","SUJ2","SK85","SK95","SK105","SK120","SKS3","SKD11","SKD61","SKH51","SKH55","SUP6","SUP9","SUP10","SUP12"],"繊維・織物・加工布":["デニム","シャンブレー","オックスフォード布","ブロード布","ポプリン","ローン","ガーゼ織物","ダブルガーゼ","サテン","タフタ","シフォン","ジョーゼット","オーガンジー","クレープ","ちりめん","綸子","羽二重","紬","絣","絽","紗","帆布","ダック布","ツイル","ギャバジン","サージ","フランネル","ネル","コーデュロイ","ベルベット","ベロア","モケット","パイル布","テリークロス","ジャカード","ドビー","メッシュ布","リップストップ布","フリース","ボア","フェルト","スパンボンド不織布","メルトブロー不織布","ニードルパンチ不織布","スパンレース不織布","天竺編み","リブ編み","裏毛","裏起毛","インターロック編み","トリコット","ラッセル編み","レース布","チュール","接着芯","キルティング布"],"天然由来材料":["カルナウバ蝋","キャンデリラ蝋","木蝋","ラノリン","シェラック","ロジン","ダンマル樹脂","コーパル","乳香","没薬","天然漆","樹液","松脂","タンニン","ヘミセルロース","セルロースナノファイバー","キトサン","ケラチン繊維","羊毛脂","獣皮","牛革","豚革","馬革","山羊革","羊革","鹿革","魚皮革","スエード","ヌバック","床革","籐","竹ひご","麦わら","ヤシ繊維","ヘチマ繊維","サイザル麻","ラフィア"],"天然精油・芳香原料":["ラベンダー精油","ティーツリー精油","ユーカリ精油","ペパーミント精油","スペアミント精油","ローズマリー精油","レモン精油","オレンジ精油","グレープフルーツ精油","ベルガモット精油","ライム精油","マンダリン精油","ヒノキ精油","スギ精油","シダーウッド精油","サンダルウッド精油","パチュリ精油","ベチバー精油","イランイラン精油","ゼラニウム精油","ローズ精油","ネロリ精油","ジャスミンアブソリュート","フランキンセンス精油","ミルラ精油","クローブ精油","シナモン精油","カルダモン精油","ジンジャー精油","レモングラス精油","シトロネラ精油","パルマローザ精油","クラリセージ精油","カモミール精油","マジョラム精油","タイム精油","オレガノ精油","ジュニパーベリー精油","サイプレス精油","ブラックペッパー精油"],"樹脂・成形品追加":["ポリエチレンナフタレート","ポリブチレンナフタレート","ポリトリメチレンテレフタレート","ポリエチレンフラノエート","ポリブテン-1","ポリビニルホルマール","ポリビニルピロリドン","ポリビニルカプロラクタム","ポリオキシエチレン","ポリプロピレングリコール","ポリテトラメチレンエーテルグリコール","ポリグリコール酸","ポリヒドロキシ酪酸","ポリヒドロキシアルカン酸","ポリブチレンサクシネート","ポリブチレンアジペートテレフタレート","セルローストリアセテート","エチルセルロース","メチルセルロース","ヒドロキシエチルセルロース","ヒドロキシプロピルセルロース","ヒドロキシプロピルメチルセルロース","ポリアクリル酸","ポリアクリル酸ナトリウム","ポリアクリルアミド","ポリメタクリル酸","ポリエチレンイミン","ポリアリルアミン","ポリジアリルジメチルアンモニウムクロリド","ポリベンズイミダゾール","ポリベンゾチアゾール","ポリフェニレンスルフィド","ポリアミドイミド","ポリエーテルケトンケトン"],"香料・天然成分":["リモネン","リナロール","ゲラニオール","ネロール","シトロネロール","シトラール","ゲラニアール","ネラール","メントール","メントン","カルボン","カンファー","ボルネオール","イソボルネオール","テルピネオール","テルピネン-4-オール","α-ピネン","β-ピネン","ミルセン","サビネン","カンフェン","フェランドレン","テルピノレン","γ-テルピネン","α-テルピネン","1,8-シネオール","ユージノール","イソユージノール","アネトール","チモール","カルバクロール","バニリン","エチルバニリン","クマリン","ベンズアルデヒド","シンナムアルデヒド","フェニルエチルアルコール","ベンジルアルコール","酢酸リナリル","酢酸ゲラニル","酢酸ベンジル","酢酸ボルニル","β-カリオフィレン","フムレン","ファルネソール","ネロリドール","パチュロール","サンタロール","ビサボロール","スクアレン"],"水産加工・乾物":["鰹節","煮干し","干し椎茸","切り干し大根","高野豆腐","湯葉","麩","春雨","葛粉","わらび粉","タピオカ粉","米粉","上新粉","白玉粉","きな粉","おから","酒粕","米麹","麦麹","豆麹","塩麹","甘酒","魚醤","ナンプラー","オイスターソース","ウスターソース","ポン酢","練りごま","ピーナッツバター","アーモンドミルク","オーツミルク","ココナッツミルク","ココナッツ油","えごま油","ひまわり油","紅花油","綿実油","パーム油","パーム核油","カカオバター","シアバター","ラード","牛脂","魚油","肝油","粉乳","脱脂粉乳","乳清粉末","ホエイプロテイン","カゼインプロテイン","ソイプロテイン"],"野菜・山菜・食用部位":["本わさび","西洋わさび","わさび葉","わさび茎","キャベツ","春キャベツ","紫キャベツ","白菜","レタス","サニーレタス","ロメインレタス","玉レタス","サラダ菜","ほうれん草","小松菜","水菜","春菊","チンゲンサイ","ターサイ","空心菜","モロヘイヤ","つるむらさき","明日葉","ニラ","長ねぎ","万能ねぎ","九条ねぎ","玉ねぎ","赤玉ねぎ","エシャレット","らっきょう","にんにく","にんにくの芽","しょうが","新しょうが","みょうが","大葉","赤じそ","三つ葉","パセリ","セロリ","アスパラガス","ブロッコリー","カリフラワー","ロマネスコ","芽キャベツ","ケール","ルッコラ","クレソン","豆苗","かいわれ大根","もやし","緑豆もやし","大豆もやし","アルファルファ","トマト","ミニトマト","きゅうり","なす","米なす","水なす","ピーマン","赤パプリカ","黄パプリカ","ししとう","万願寺とうがらし","オクラ","ズッキーニ","ゴーヤ","冬瓜","かぼちゃ","バターナッツかぼちゃ","とうもろこし","ヤングコーン","枝豆","そら豆","さやえんどう","スナップえんどう","さやいんげん","大根","青首大根","聖護院大根","ラディッシュ","かぶ","赤かぶ","にんじん","金時にんじん","ごぼう","れんこん","じゃがいも","男爵いも","メークイン","さつまいも","紫いも","里芋","八つ頭","長芋","自然薯","大和芋","菊芋","たけのこ","ふき","ふきのとう","わらび","ぜんまい","こごみ","たらの芽","うど","行者にんにく","のびる","つくし","よもぎ","じゅんさい","つるな","食用菊","百合根","くわい","ちょろぎ","アーティチョーク","ビーツ","フェンネル","チコリ","エンダイブ","コールラビ","パースニップ","リーキ","ヤーコン","ハヤトウリ","青パパイヤ"],"果物・果実食品":["りんご","ふじ","つがる","王林","紅玉","シナノゴールド","梨","幸水","豊水","二十世紀梨","洋梨","ラ・フランス","桃","白桃","黄桃","ネクタリン","すもも","プルーン","あんず","さくらんぼ","佐藤錦","紅秀峰","ぶどう","巨峰","ピオーネ","デラウェア","シャインマスカット","ナガノパープル","いちご","あまおう","とちおとめ","紅ほっぺ","章姫","柿","富有柿","次郎柿","干し柿","温州みかん","ぽんかん","いよかん","はっさく","甘夏","文旦","日向夏","せとか","はるみ","不知火","清見","ゆず","すだち","かぼす","きんかん","シークヮーサー","オレンジ","ネーブルオレンジ","ブラッドオレンジ","グレープフルーツ","レモン","ライム","バナナ","パイナップル","マンゴー","パパイヤ","グアバ","ライチ","ランブータン","マンゴスチン","ドリアン","ジャックフルーツ","ドラゴンフルーツ","パッションフルーツ","スターフルーツ","アボカド","キウイフルーツ","ゴールドキウイ","メロン","マスクメロン","すいか","小玉すいか","いちじく","ざくろ","びわ","ブルーベリー","ラズベリー","ブラックベリー","クランベリー","カシス","桑の実","アサイー","アセロラ","デーツ","なつめ","ココナッツ果肉","干しぶどう","ドライマンゴー","ドライいちじく"],"肉・卵・食肉部位":["牛肩肉","牛肩ロース","牛リブロース","牛サーロイン","牛ヒレ","牛もも肉","牛ランプ","牛イチボ","牛バラ肉","牛すね肉","牛タン","牛ハラミ","牛サガリ","牛ミノ","牛ハチノス","牛センマイ","牛ギアラ","牛小腸","牛大腸","牛レバー","牛ハツ","牛テール","豚肩肉","豚肩ロース","豚ロース","豚ヒレ","豚バラ肉","豚もも肉","豚足","豚耳","豚タン","豚レバー","豚ハツ","豚小腸","豚大腸","鶏むね肉","鶏もも肉","鶏ささみ","鶏手羽先","鶏手羽元","鶏手羽中","鶏皮","鶏砂肝","鶏レバー","鶏ハツ","鶏せせり","鶏ぼんじり","鶏軟骨","鶏ひき肉","豚ひき肉","牛ひき肉","合いびき肉","ラム肉","マトン肉","鹿肉","猪肉","馬肉","合鴨肉","七面鳥肉","うずら肉","うずら卵","温泉卵","ゆで卵","ピータン","塩卵","生ハム","ロースハム","ボンレスハム","パンチェッタ","サラミ","ウインナー","フランクフルト","チョリソー","コンビーフ","ローストビーフ","焼豚"],"魚介・水産食材":["本まぐろ","めばちまぐろ","きはだまぐろ","びんながまぐろ","まぐろ赤身","中トロ","大トロ","かつお","さけ","紅鮭","銀鮭","秋鮭","トラウトサーモン","さば","真さば","ごまさば","あじ","真あじ","しまあじ","いわし","真いわし","片口いわし","さんま","ぶり","はまち","かんぱち","ひらまさ","さわら","太刀魚","真鯛","金目鯛","甘鯛","のどぐろ","ひらめ","かれい","たら","銀だら","ほっけ","きす","穴子","うなぎ","しらす","ちりめんじゃこ","わかさぎ","ししゃも","あゆ","いくら","筋子","たらこ","明太子","数の子","とびこ","キャビア","うに","あわび","さざえ","つぶ貝","ほたて","あさり","はまぐり","しじみ","牡蠣","赤貝","ほっき貝","みる貝","ムール貝","車えび","甘えび","ぼたんえび","桜えび","ブラックタイガー","バナメイえび","伊勢えび","ロブスター","ずわいがに","たらばがに","毛がに","わたりがに","するめいか","やりいか","剣先いか","ほたるいか","あおりいか","真だこ","水だこ","いいだこ","なまこ","ほや","くらげ","もずく","めかぶ","わかめ","昆布","ひじき","あおさ","青のり","焼き海苔","ところてん"],"香辛料・薬味・調味料":["練りわさび","粉わさび","おろしわさび","わさび漬け","わさび醤油","からし","練りからし","粉からし","粒マスタード","ディジョンマスタード","黒こしょう","白こしょう","緑こしょう","ピンクペッパー","山椒","花椒","七味唐辛子","一味唐辛子","鷹の爪","カイエンペッパー","パプリカパウダー","クミン","コリアンダーシード","ターメリック","カルダモン","クローブ","シナモン","ナツメグ","メース","オールスパイス","スターアニス","フェヌグリーク","マスタードシード","キャラウェイ","ディルシード","サフラン","ローリエ","バジル","オレガノ","タイム","セージ","ローズマリー","マジョラム","タラゴン","チャービル","チャイブ","ディル","パクチー","レモングラス","ガラムマサラ","五香粉","チリパウダー","柚子胡椒","かんずり","豆板醤","甜麺醤","コチュジャン","豆豉","ラー油","食べるラー油","濃口醤油","薄口醤油","たまり醤油","再仕込み醤油","白醤油","米味噌","麦味噌","豆味噌","赤味噌","白味噌","八丁味噌","合わせ味噌","米酢","穀物酢","黒酢","りんご酢","ワインビネガー","バルサミコ酢","すし酢","本みりん","みりん風調味料","料理酒","めんつゆ","白だし","昆布だし","かつおだし","煮干しだし","鶏ガラスープの素","コンソメ","ブイヨン","中濃ソース","とんかつソース","お好み焼きソース","焼肉のたれ","タルタルソース","チリソース","スイートチリソース","タバスコ","バーベキューソース","しょっつる","いしる","塩昆布","梅肉","梅干し","海塩","粗塩","上白糖","三温糖","グラニュー糖","黒糖","きび砂糖","てんさい糖","氷砂糖","水飴","メープルシロップ","アガベシロップ","はちみつ"]},{"クォーク":["アップクォーク","ダウンクォーク","チャームクォーク","ストレンジクォーク","トップクォーク","ボトムクォーク"],"レプトン":["電子","ミュー粒子","タウ粒子","電子ニュートリノ","ミューニュートリノ","タウニュートリノ"],"ゲージ粒子":["光子（フォトン）","グルーオン","W+ボソン","W-ボソン","Zボソン"],"スカラー粒子":["ヒッグス粒子"],"反粒子":["反アップクォーク","反ダウンクォーク","反チャームクォーク","反ストレンジクォーク","反トップクォーク","反ボトムクォーク","陽電子","反ミュー粒子","反タウ粒子","電子反ニュートリノ","ミュー反ニュートリノ","タウ反ニュートリノ","反陽子","反中性子"],"複合粒子":["陽子","中性子"],"準粒子":["フォノン","マグノン","プラズモン","励起子","ポラリトン"],"仮説・仮想":["重力子（仮説）","プランクスケール（仮想）","無限小構成単位（仮想）"]}]
        prior=old.get('material_groups',[]) if old.get('world_catalog_v2') else []
        for i,catalog in enumerate(catalogs):
            names=[n for items in catalog.values() for n in items]
            mapping={n:f for f,items in catalog.items() for n in items}
            prev=prior[i] if i<len(prior) else {}
            rates=prev.get('common_rates',{'transmission':'100','absorption':'0','reflection':'0'}) if i!=2 or old.get('materials_catalog_v3') else {'transmission':'100','absorption':'0','reflection':'0'}
            saved.append(dict(materials=names,registration_order=names,folders=list(catalog),folder_map=mapping,closed_folders=list(dict.fromkeys(prev.get('closed_folders',list(catalog))+[f for f in catalog if f not in prev.get('folders',[])])),organ_expansion_v1=True,common_rates=rates,layers=[]))
        self.anatomy22_initialized=True
        self.material_group_states=saved
        self.full_transmission=tk.BooleanVar(value=True)
        self.material_panels=[]
        self._body_job=None
        toolbar=ttk.Frame(parent); toolbar.grid(row=0,column=0,columnspan=4,sticky='ew')
        self.full_transmission_label=tk.StringVar()
        for i,label in enumerate(('G1（人体・一般生物）','G2（害虫・微生物等）','G3（世界の物質）','G4（最小構成単位・量子）')):
            parent.columnconfigure(i,weight=1,uniform='groups')
            box=ttk.LabelFrame(parent,text=label,padding=2)
            box.grid(row=1,column=i,sticky='nsew',padx=1,pady=1)
            panel=MaterialGroupPanel(box,self,i,saved[i])
            self.material_panels.append(panel)
            panel.pack(fill='both',expand=True)
        searchbar=ttk.Frame(toolbar); searchbar.pack(side='right',fill='x',expand=True,padx=4)
        ttk.Label(searchbar,text='検索').pack(side='left')
        self.material_search=tk.StringVar()
        ttk.Entry(searchbar,textvariable=self.material_search,width=20).pack(side='left',fill='x',expand=True)
        ttk.Button(searchbar,text='クリア',command=lambda:self.material_search.set('')).pack(side='left')
        self.material_search.trace_add('write',lambda *_:[panel.filter_materials(self.material_search.get()) for panel in self.material_panels])
        parent.rowconfigure(1,weight=1)
        self.update_full_transmission()

    def update_full_transmission(self):
        enabled=self.full_transmission.get()
        self.full_transmission_label.set('ON：基本 透過100%・吸収0%・反射0%／G1・G2・G3優先（仮想）' if enabled else 'OFF：基本完全透過なし／G1・G2・G3優先（仮想）')
        self.body_settings['full_transmission']=enabled
        for panel in self.material_panels:
            if panel._body_job is not None:
                panel.after_cancel(panel._body_job); panel._body_job=None
            panel.apply_body()
        self.persist()

    def transfer_material(self,source,name,target,var):
        if source==target: return
        src,dst=self.material_panels[source],self.material_panels[target]
        if name in dst.material_names:
            if not messagebox.askyesno('移動',f'G{target+1}に同名の物質があります。移動元の設定で上書きしますか？',parent=self):
                var.set(f'G{source+1}'); return
        ss,ds=src.material_snapshot(),dst.material_snapshot()
        ds[name]=ss.pop(name)
        if target==0: ds[name]['rates']=dict(dst.common_rates)
        elif target==2: ds[name]['rates']={'transmission':'100','absorption':'0','reflection':'0'}
        old_visible=[src.row_names[i] for i in src.visible_rows() if i in src.row_names]
        previous_index=old_visible.index(name) if name in old_visible else 0
        src.material_names.remove(name)
        src.material_registration.remove(name)
        if name not in dst.material_names:
            dst.material_names.append(name); dst.material_registration.append(name)
        for panel,snapshot in ((src,ss),(dst,ds)):
            if panel._body_job is not None:
                panel.after_cancel(panel._body_job); panel._body_job=None
            panel.render_materials(snapshot)
            panel.apply_body()
        rows=[i for i in src.visible_rows() if i in src.row_names]
        if rows:
            iid=rows[min(previous_index,len(rows)-1)]
            src.material_tree.selection_set(iid)
            src.material_tree.focus(iid)
            src.material_tree.see(iid)
        src.material_tree.focus_set()
        src.select_material()

    def sync_common_settings(self):
        if len(self.groups)!=1: return
        first=self.groups[0]
        for g in self.groups:
            g.angle_enabled.set(first.angle_enabled.get())
            g.angle_step=first.angle_step
            g.symbolic_angle=first.symbolic_angle
            g.spatial=first.spatial
            step=first.symbolic_angle or storage_fixed(first.angle_step)
            g.state_data.update(angle_enabled=first.angle_enabled.get(),angle_step_degrees=step,spatial_settings=first.spatial,phase_degrees={'start':0,'end_exclusive':360,'step':step,'per_frequency':first.angle_enabled.get()},magnetic_direction={'enabled':bool(first.spatial.get('enabled')),'azimuth':first.spatial.get('azimuth'),'elevation':first.spatial.get('elevation')})

    def refresh_common_bit(self):
        for g in self.groups: g.refresh()

    def refresh_visible_group(self,event=None):
        for g in self.groups:
            if g.group in self._dirty_groups:
                self._dirty_groups.discard(g.group)
                if getattr(g, "_parts_dirty", False): g.rebuild_detail_parts()
                else: g.reset_page()

    def make_shared_table(self,master,parent):
        frame=ttk.Frame(master); frame.pack(fill='both',expand=True)
        cols=('g1','name','memo') if parent else ('g1','group','name','start','end')
        t=ttk.Treeview(frame,columns=cols,show='headings',height=8,selectmode='browse')
        labels={'g1':'登録','g2':'G2 登録','g3':'G3 登録','name':'元の帯域' if parent else '帯域','count':'分割数','group':'分類','start':'開始 Hz','end':'終了未満 Hz','memo':'メモ（F2）'}
        for c in cols:
            t.heading(c,text=labels[c]); t.column(c,width=48 if c in ('g1','g2','g3','count','group') else (105 if parent else 120),minwidth=35,stretch=c in ('name','start','end','memo'),anchor='center' if c in ('g1','g2','g3','count') else 'w')
        y=ttk.Scrollbar(frame,orient='vertical',command=t.yview); y.pack(side='right',fill='y')
        t.pack(side='left',fill='both',expand=True); t.configure(yscrollcommand=y.set)
        for mask,(label,color) in {1: ('G1', '#BBD9FF'), 2: ('G2', '#FFD3A3'), 4: ('G3', '#BCE8BD'), 3: ('G1＋G2', '#DCC5FA'), 5: ('G1＋G3', '#A4E5E8'), 6: ('G2＋G3', '#FFF09A'), 7: ('G1＋G2＋G3', '#F4B4CD'), 0: ('未登録', '#EEEEEE')}.items():
            t.tag_configure(f'reg_{mask}',background=color,foreground='#172033')
        t.bind('<ButtonPress-1>',lambda e:self.shared_click(e,parent))
        t.bind('<ButtonRelease-1>',lambda e:self.shared_release(e,parent))
        def wheel(e):
            delta=getattr(e,'delta',0)
            direction=-1 if getattr(e,'num',0)==4 or delta>0 else 1
            t.yview_scroll(direction*max(1,abs(delta)//120)*3,'units')
            return 'break'
        for event in ('<MouseWheel>','<Button-4>','<Button-5>'):
            t.bind(event,wheel)
        for key,edge in (('Home',0),('End',-1)):
            t.bind(f'<{key}>',lambda e,i=edge:self.shared_edge(e,i))
        t.bind('<space>',lambda e:self.shared_key(e,parent,0))
        for key,group in (('Left',0),('Right',0),('1',0)):
            t.bind(f'<{key}>',lambda e,g=group:self.shared_key(e,parent,g))
        for key,delta in (('Up',-1),('Down',1)):
            t.bind(f'<{key}>',lambda e,d=delta:self.shared_move(e,parent,d))
        if parent:
            t.bind('<F2>',self.edit_band_memo)
        return t

    def memo_key(self,b):
        return json.dumps([b[1],str(b[2]),str(b[3])],ensure_ascii=False)

    def edit_band_memo(self,event):
        t=event.widget
        if event.keysym != 'F2':
            if t.identify_column(event.x) != '#3': return
            iid=t.identify_row(event.y)
        else:
            iid=t.focus()
        if not iid or not t.exists(iid): return 'break'
        from tkinter import simpledialog
        key=self.memo_key(ORIGINAL_BANDS[int(iid)])
        value=simpledialog.askstring('帯域メモ',ORIGINAL_BANDS[int(iid)][1]+' のメモ（空欄で削除）',initialvalue=self.band_memos.get(key,''),parent=self)
        if value is not None:
            old=dict(self.band_memos)
            if value.strip(): self.band_memos[key]=value.strip()
            else: self.band_memos.pop(key,None)
            try: self.persist()
            except OSError as exc:
                self.band_memos=old
                messagebox.showerror('保存エラー',str(exc),parent=self)
            t.set(iid,'memo',self.band_memos.get(key,''))
        t.focus_set()
        return 'break'

    def rebuild_shared(self):
        t = self.shared_parent
        y = t.yview()[0]
        selected = t.selection()
        name = t.set(selected[0], 'name') if selected else self.part_name_var.get()
        target = self.filter_var.get()
        if target != 'すべて':
            name = target
        for tree in (t,self.shared_sound,self.shared_other,self.shared_bands): tree.delete(*tree.get_children())
        selected_iid = None
        for i,b in enumerate(ORIGINAL_BANDS):
            tree=self.shared_sound if b[0]=='音波' else self.shared_other if b[0] in ('力学波','重力波','物質波','プラズマ波','スピン波','熱波','反応・興奮波') else t
            tree.insert('', 'end',iid=str(i),values=('',b[1],self.band_memos.get(self.memo_key(b),'')))
            if b[1] == name: selected_iid = str(i)
        self.populate_bands()
        t.yview_moveto(y)
        if selected_iid is not None:
            tree=self.shared_sound if self.shared_sound.exists(selected_iid) else self.shared_other if self.shared_other.exists(selected_iid) else t
            tree.selection_set(selected_iid)
            tree.focus(selected_iid)
            tree.see(selected_iid)

    def show_all_bands(self):
        if len(BANDS)>20000:
            messagebox.showinfo('表示制限','20,000帯域を超える場合は親帯域ごとに表示してください。',parent=self); return
        self.filter_var.set('すべて'); self.populate_bands()

    def populate_bands(self):
        self.shared_bands.delete(*self.shared_bands.get_children())
        for i,b in enumerate(BANDS):
            if self.filter_var.get() != 'すべて' and BAND_PARENT[b[1]] != self.filter_var.get(): continue
            self.shared_bands.insert('', 'end',iid=str(i),values=('',b[0],b[1],format_hz(band_ticks(b[2])),'上限なし（記号）' if b[3] is None else format_hz(band_ticks(b[3]))),tags=('reg_0',))
        self.refresh_shared()

    def refresh_shared(self):
        if getattr(self,'_syncing',False) or not hasattr(self,'shared_bands') or len(self.groups)!=1: return
        self.summary_var.set(f'表示：{self.filter_var.get()}　｜　登録 {len(self.groups[0].active):,} / {len(BANDS):,}')
        for g in self.groups:
            c=f'g{g.group}'
            for i,b in enumerate(ORIGINAL_BANDS):
                members=g.parent_members[b[1]]; n=sum(x in g.active for x in members)
                tree=self.shared_sound if b[0]=='音波' else self.shared_other if self.shared_other.exists(str(i)) else self.shared_parent
                tree.set(str(i),c,('☑' if n==len(members) else '◩' if n else '☐')+f' {n}/{len(members)}')
            for iid in self.shared_bands.get_children(): self.shared_bands.set(iid,c,'☑' if BANDS[int(iid)][1] in g.active else '☐')

        for t in (self.shared_parent,self.shared_sound,self.shared_other,self.shared_bands):
            for iid in t.get_children():
                self.update_row_color(t,iid)

    def shared_edge(self,event,edge):
        t=event.widget; rows=t.get_children()
        if rows:
            iid=rows[edge]; t.selection_set(iid); t.focus(iid); t.see(iid)
        return 'break'

    def shared_click(self,event,parent):
        t=event.widget
        t._band_press=None
        if t.identify_region(event.x,event.y) != 'cell': return
        iid=t.identify_row(event.y); col=t.identify_column(event.x)
        if not iid or not t.exists(iid): return 'break'
        t.focus_set(); t.selection_set(iid); t.focus(iid)
        if col=='#1' or (parent and col=='#2'):
            t._band_press=(iid,col)
        return 'break'

    def shared_release(self,event,parent):
        t=event.widget
        pressed=getattr(t,'_band_press',None); t._band_press=None
        if not pressed: return
        iid,col=pressed
        if t.identify_region(event.x,event.y)=='cell' and t.identify_row(event.y)==iid and t.identify_column(event.x)==col and t.exists(iid):
            t.selection_set(iid); t.focus(iid); t.focus_set()
            self.toggle_shared(parent,iid,0)
        return 'break'

    def shared_key(self,event,parent,group):
        t=event.widget
        selected=t.selection()
        iid=selected[0] if selected else t.focus()
        if not iid or not t.exists(iid):
            rows=t.get_children()
            if not rows: return 'break'
            iid=rows[0]
        t.selection_set(iid); t.focus(iid); t.see(iid)
        self.toggle_shared(parent,iid,group)
        return 'break'

    def shared_move(self,event,parent,delta):
        t=event.widget; rows=t.get_children()
        if not rows: return 'break'
        selected=t.selection(); iid=selected[0] if selected else t.focus()
        pos=rows.index(iid) if iid in rows else (-1 if delta>0 else len(rows))
        iid=rows[max(0,min(len(rows)-1,pos+delta))]
        t.selection_set(iid); t.focus(iid); t.see(iid)
        if parent:
            name=ORIGINAL_BANDS[int(iid)][1]
            if name!='静的 0Hz':
                self.part_name_var.set(name)
            pass
        return 'break'

    def toggle_shared(self,parent,iid,group):
        g=self.groups[group]
        names=g.parent_members[ORIGINAL_BANDS[int(iid)][1]] if parent else [BANDS[int(iid)][1]]
        if all(n in g.active for n in names): g.active.difference_update(names)
        else: g.active.update(names)
        try:
            g.save()
        except (ValueError,OSError) as exc:
            g.status.set(f"帯域は変更済み・保存エラー: {exc}")
        g.page=0
        self._dirty_groups.add(g.group)
        self.summary_var.set(f'表示：{self.filter_var.get()}　｜　登録 {len(self.groups[0].active):,} / {len(BANDS):,}')
        parent_name=ORIGINAL_BANDS[int(iid)][1] if parent else BAND_PARENT[BANDS[int(iid)][1]]
        pi=str(next(i for i,b in enumerate(ORIGINAL_BANDS) if b[1]==parent_name))
        members=g.parent_members[parent_name]
        n=sum(x in g.active for x in members)
        c=f'g{g.group}'
        tree=self.shared_sound if self.shared_sound.exists(pi) else self.shared_other if self.shared_other.exists(pi) else self.shared_parent
        tree.set(pi,c,('☑' if n==len(members) else '◩' if n else '☐')+f' {n}/{len(members)}')
        self.update_row_color(tree,pi)
        if parent:
            rows=(str(i) for i,b in enumerate(BANDS) if BAND_PARENT[b[1]]==parent_name)
        else:
            rows=(iid,)
        for row in rows:
            if self.shared_bands.exists(row):
                self.shared_bands.set(row,c,'☑' if BANDS[int(row)][1] in g.active else '☐')
                self.update_row_color(self.shared_bands,row)
        self.refresh_visible_group()

    def update_row_color(self,t,iid):
        mask=sum(1<<i for i in range(1) if not t.set(iid,f'g{i+1}').startswith('☐'))
        t.item(iid,tags=(f'reg_{mask}',))


    def persist(self):
        if len(self.groups)!=1: return
        self.refresh_linked_rates()
        DATA.mkdir(parents=True,exist_ok=True)
        value=validate_bit_index(self.groups[0].bit_index_var.get())
        for g in self.groups: g.state_data['bit_index_expression']=value
        tmp=self.path.with_suffix('.tmp')
        tmp.write_text(json.dumps({'band_parts':self.parts,'groups':[g.state_data for g in self.groups],'band_memos':self.band_memos,'parent_splits':PARENT_SPLITS,'split_history':self.split_history,'body_settings':self.body_settings,'continuous':self.continuous_var.get(),'special_waves':[n for n,v in self.special_wave_vars.items() if v.get()],'sound_modes':[name for name,var in self.sound_mode_vars.items() if var.get()]},ensure_ascii=False,indent=2),encoding='utf-8')
        os.replace(tmp,self.path)

    def start_phone(self, external=False):
        import socket, secrets, threading, queue
        from http.server import ThreadingHTTPServer, BaseHTTPRequestHandler
        if getattr(self, '_phone_server', None):
            if not external: messagebox.showinfo('スマホ接続', self._phone_url)
            return
        token=secrets.token_urlsafe(18)
        jobs=queue.Queue(maxsize=16)
        page='''<!doctype html><html lang="ja"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>XWAV bit指数</title><style>body{font:17px system-ui;max-width:650px;margin:auto;padding:16px}textarea,input,button,select{box-sizing:border-box;font:inherit;width:100%;padding:12px;margin:6px 0}textarea{height:180px;overflow-wrap:anywhere}button{background:#285a85;color:white;border:0;border-radius:8px}#status{overflow-wrap:anywhere}</style><h2>XWAV bit指数</h2><p>G1共通</p><button id="read">現在値を取得</button><label>bit指数<textarea id="v" spellcheck="false" autocapitalize="off"></textarea></label><button id="save">bit指数保存</button><p id="status"></p><script>const $=id=>document.getElementById(id);async function run(action){let buttons=document.querySelectorAll('button,select');buttons.forEach(b=>b.disabled=true);try{let r=await fetch(location.pathname,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({action,group:0,value:$('v').value,count:'1'})});let d=await r.json();if(!r.ok)throw Error(d.error);$('v').value=d.value;$('status').textContent=action==='save'?'保存しました':'現在値を取得しました';}catch(e){$('status').textContent=e.message;}finally{buttons.forEach(b=>b.disabled=false);}}$('read').onclick=()=>run('read');$('save').onclick=()=>run('save');run('read');</script></html>'''
        class Handler(BaseHTTPRequestHandler):
            def log_message(self,*args): pass
            def reply(self,code,body,kind='application/json'):
                self.send_response(code); self.send_header('Content-Type',kind+'; charset=utf-8'); self.send_header('Cache-Control','no-store'); self.send_header('Referrer-Policy','no-referrer'); self.send_header('Content-Length',str(len(body))); self.end_headers(); self.wfile.write(body)
            def do_GET(self):
                if self.path != '/'+token: self.send_error(404); return
                self.reply(200,page.encode(),'text/html')
            def do_POST(self):
                if self.path != '/'+token: self.send_error(404); return
                try:
                    n=int(self.headers.get('Content-Length','0'))
                    if not 0<n<=4200000: raise ValueError('入力サイズ超過')
                    self.connection.settimeout(10)
                    d=json.loads(self.rfile.read(n)); result=queue.Queue(1)
                    jobs.put_nowait((d,result))
                    code,data=result.get(timeout=20)
                except Exception as e: code,data=400,{'error':str(e) or '処理待ちタイムアウト'}
                self.reply(code,json.dumps(data,ensure_ascii=False).encode())
        try:
            server=ThreadingHTTPServer(('127.0.0.1' if external else '0.0.0.0',0),Handler)
            with socket.socket(socket.AF_INET,socket.SOCK_DGRAM) as s:
                try: s.connect(('192.0.2.1',80)); ip=s.getsockname()[0]
                except OSError: ip=socket.gethostbyname(socket.gethostname())
        except OSError as e:
            messagebox.showerror('スマホ接続',str(e)); return
        self._phone_server=server
        self._phone_token=token
        self._phone_url=f'http://{ip}:{server.server_port}/{token}'
        threading.Thread(target=server.serve_forever,daemon=True).start()
        def poll():
            if getattr(self,'_phone_server',None) is not server: return
            try:
                d,result=jobs.get_nowait()
                try:
                    if d['group'] != 0: raise ValueError('グループ不正')
                    g=self.groups[0]; action=d['action']
                    if action=='save':
                        value=validate_bit_index(d['value'])
                        old=g.bit_index_var.get()
                        try:
                            g.bit_index_var.set(value)
                            g.save()
                        except Exception:
                            g.bit_index_var.set(old); raise
                        for panel in self.groups: panel.refresh()
                    elif action!='read': raise ValueError('操作不正')
                    result.put((200,{'value':g.bit_index_var.get()}))
                except Exception as e: result.put((400,{'error':str(e)}))
            except queue.Empty: pass
            self.after(80,poll)
        self.after(80,poll)
        if external: return
        self.clipboard_clear(); self.clipboard_append(self._phone_url)
        messagebox.showinfo('スマホ接続','同じWi-Fiのスマホで開いてください。URLはコピー済みです。\n'+self._phone_url+'\n信頼できるLAN内のみで使用してください。')

    def start_external_phone(self):
        import shutil, subprocess, threading, queue, time
        proc=getattr(self,'_tunnel_proc',None)
        if proc and proc.poll() is None:
            url=getattr(self,'_tunnel_url',None)
            if url:
                self.clipboard_clear(); self.clipboard_append(url)
                messagebox.showinfo('外部接続',url+'\nURLコピー済み')
            else: messagebox.showinfo('外部接続','接続準備中です。')
            return
        exe=ROOT / 'cloudflared.exe'
        exe=str(exe) if exe.is_file() else shutil.which('cloudflared')
        if not exe:
            messagebox.showinfo('初回設定','cloudflared が必要です。公式Windows版をインストールするか、cloudflared.exe をアプリと同じフォルダに置いてください。\nhttps://developers.cloudflare.com/cloudflare-one/connections/connect-networks/downloads/')
            return
        self.stop_phone()
        self.start_phone(external=True)
        server=getattr(self,'_phone_server',None)
        if not server: return
        try:
            proc=subprocess.Popen([exe,'tunnel','--url',f'http://127.0.0.1:{server.server_port}','--no-autoupdate'],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding='utf-8',errors='replace',creationflags=getattr(subprocess,'CREATE_NO_WINDOW',0))
        except OSError as e:
            self.stop_phone(); messagebox.showerror('外部接続',str(e)); return
        self._tunnel_proc=proc; self._tunnel_url=None
        results=queue.Queue()
        def reader():
            found=False
            for line in proc.stdout:
                m=re.search(r'https://[a-z0-9-]+\.trycloudflare\.com',line)
                if m and not found:
                    found=True; results.put(m.group(0))
        threading.Thread(target=reader,daemon=True).start()
        deadline=time.monotonic()+60
        def check():
            if getattr(self,'_tunnel_proc',None) is not proc: return
            try: base=results.get_nowait()
            except queue.Empty: base=None
            if proc.poll() is not None or time.monotonic()>deadline:
                self.stop_phone(); messagebox.showerror('外部接続','接続できませんでした。インターネット接続とcloudflaredを確認してください。'); return
            if base:
                self._tunnel_url=base+'/'+self._phone_token
                self.clipboard_clear(); self.clipboard_append(self._tunnel_url)
                messagebox.showinfo('外部接続','スマホで開いてください。URLコピー済み。第三者に共有しないでください。\n'+self._tunnel_url)
            else: self.after(250,check)
        self.after(250,check)

    def stop_phone(self):
        proc=getattr(self,'_tunnel_proc',None)
        self._tunnel_proc=None; self._tunnel_url=None
        if proc and proc.poll() is None:
            proc.terminate()
        server=getattr(self,'_phone_server',None)
        if server:
            self._phone_server=None
            server.shutdown(); server.server_close()

    def close(self):
        for panel in self.material_panels:
            if panel._body_job is not None:
                panel.after_cancel(panel._body_job); panel.apply_body()
        try:
            for g in self.groups:
                if g._settings_save_job is not None:
                    g.after_cancel(g._settings_save_job); g._settings_save_job=None
                g.save()
        except (OSError,ValueError) as exc:
            messagebox.showerror('保存エラー',str(exc),parent=self); return
        self.stop_phone()
        self.destroy()


def cloud_crypt(data, decrypt=False):
    import ctypes as c
    from ctypes import wintypes as w
    class Blob(c.Structure):
        _fields_=[('cbData',w.DWORD),('pbData',c.POINTER(c.c_ubyte))]
    buf=(c.c_ubyte*len(data)).from_buffer_copy(data)
    src=Blob(len(data),buf); dst=Blob()
    fn=c.windll.crypt32.CryptUnprotectData if decrypt else c.windll.crypt32.CryptProtectData
    if not fn(c.byref(src),None,None,None,None,1,c.byref(dst)):
        raise OSError('Windows認証情報の暗号化・復号に失敗')
    try: return c.string_at(dst.pbData,dst.cbData)
    finally: c.windll.kernel32.LocalFree(c.cast(dst.pbData,c.c_void_p))


class CloudDualApp(DualApp):
    def __init__(self):
        super().__init__()
        import queue
        self.cloud_queue=queue.Queue()
        self.cloud_stop=None
        self.cloud_out=None; self.cloud_ready=False; self.cloud_baseline=None
        self.cloud_email_path=DATA / 'xwav_cloud_email.json'
        self.cloud_token_path=DATA / 'xwav_cloud_token.dpapi'
        self.cloud_remember=tk.BooleanVar(value=self.cloud_token_path.exists())
        self.cloud_email=tk.StringVar(); self.cloud_password=tk.StringVar(); self.cloud_status=tk.StringVar(value='未ログイン')
        try: self.cloud_email.set(json.loads(self.cloud_email_path.read_text(encoding='utf-8')).get('email',''))
        except (OSError,ValueError,AttributeError): pass
        bar=ttk.Frame(self,padding=4); bar.pack(fill='x',before=self.winfo_children()[0])
        ttk.Label(bar,text='クラウド同期').pack(side='left',padx=4)
        ttk.Label(bar,text='メール').pack(side='left')
        ttk.Entry(bar,textvariable=self.cloud_email,width=23).pack(side='left',padx=4)
        ttk.Label(bar,text='パスワード').pack(side='left')
        pw=ttk.Entry(bar,textvariable=self.cloud_password,show='*',width=12); pw.pack(side='left',padx=4); pw.bind('<Return>',lambda e:self.cloud_login())
        ttk.Button(bar,text='ログイン',command=self.cloud_login).pack(side='left',padx=3)
        statusbar=ttk.Frame(bar.master); statusbar.pack(fill='x',after=bar)
        ttk.Label(statusbar,textvariable=self.cloud_status).pack(side='left',padx=4)
        ttk.Checkbutton(statusbar,text='自動ログイン',variable=self.cloud_remember,command=self.cloud_remember_changed).pack(side='left')
        self.after(300,self.cloud_check)
        self.after(800,self.cloud_auto_login)
        ttk.Label(statusbar,text='v43').pack(side='left',padx=4)
        ttk.Button(statusbar,text='更新確認',command=lambda:self.update_check(True)).pack(side='left',padx=3)
        self.after(5000,lambda:self.update_check(False))

    def update_check(self,manual=False,remote=False):
        import threading, queue
        if getattr(self,'update_running',False): return
        self.update_running=True
        q=queue.Queue()
        def worker():
            import urllib.request, hashlib, time
            try:
                bases=['https://hnashisei-droid.github.io/xwav/','https://raw.githubusercontent.com/hnashisei-droid/xwav/main/']
                def fresh(base,name,timeout):
                    req=urllib.request.Request(base+name+'?t='+str(time.time_ns()),headers={'Cache-Control':'no-cache, no-store','Pragma':'no-cache'})
                    return urllib.request.urlopen(req,timeout=timeout)
                candidates=[]; errors=[]
                for base in bases:
                    try:
                        with fresh(base,'windows-version.json',15) as r: m=json.loads(r.read(16384))
                        if not isinstance(m['version'],int) or m['file']!='XWAV_Windows.pyw': raise ValueError('更新情報不正')
                        candidates.append((m,base))
                    except Exception as exc: errors.append(str(exc))
                if not candidates: raise ValueError(' / '.join(errors))
                candidates.sort(key=lambda x:x[0]['version'],reverse=True)
                m,base=candidates[0]
                if m['version']<=43: q.put(('none',m['version'])); return
                data=None
                for url in dict.fromkeys([base]+bases):
                    try:
                        with fresh(url,m['file'],30) as r: candidate=r.read(10000001)
                        if len(candidate)>10000000 or hashlib.sha256(candidate).hexdigest()!=m['sha256']: raise ValueError('更新ファイル検証失敗')
                        data=candidate; break
                    except Exception as exc: errors.append(str(exc))
                if data is None: raise ValueError(' / '.join(errors))
                compile(data,m['file'],'exec'); q.put(('ok',(m,data)))
            except Exception as exc: q.put(('error',str(exc)))
        def poll():
            try: kind,value=q.get_nowait()
            except queue.Empty: self.after(200,poll); return
            self.update_running=False
            if kind!='ok':
                if remote: self.cloud_status.set('遠隔更新：最新版' if kind=='none' else '遠隔更新失敗')
                if manual: messagebox.showinfo('更新確認',f'現在 v43 / 配信 v{value}：最新版です' if kind=='none' else '更新確認不可: '+value,parent=self)
                return
            m,data=value
            if not remote and not messagebox.askyesno('XWAV更新',f"現在 v43 / 配信 v{m['version']} へ更新してアプリを再起動しますか？旧版はバックアップします。",parent=self): return
            import shutil
            target=Path(__file__).resolve(); tmp=target.with_suffix('.update.tmp'); backup=target.with_suffix('.pyw.bak')
            try:
                tmp.write_bytes(data); shutil.copy2(target,backup); os.replace(tmp,target)
                self.restart_after_update()

            except Exception as exc:
                if remote: self.cloud_status.set('遠隔更新失敗: '+str(exc))
                else: messagebox.showerror('更新失敗',str(exc),parent=self)
        threading.Thread(target=worker,daemon=True).start(); self.after(200,poll)


    def restart_after_update(self):
        import subprocess
        try:
            for panel in self.material_panels:
                if panel._body_job is not None:
                    panel.after_cancel(panel._body_job)
                    panel.apply_body()
            for g in self.groups:
                if g._settings_save_job is not None:
                    g.after_cancel(g._settings_save_job)
                    g._settings_save_job=None
                g.save()
            # Wait for the old Windows process to exit before starting the new one.
            helper = (
                "import ctypes, subprocess, sys; "
                "k=ctypes.windll.kernel32; "
                "k.OpenProcess.restype=ctypes.c_void_p; "
                "k.WaitForSingleObject.argtypes=[ctypes.c_void_p,ctypes.c_ulong]; "
                "k.CloseHandle.argtypes=[ctypes.c_void_p]; "
                "h=k.OpenProcess(0x100000,False,int(sys.argv[1])); "
                "k.WaitForSingleObject(h,0xffffffff) if h else None; "
                "k.CloseHandle(h) if h else None; "
                "subprocess.Popen([sys.executable,sys.argv[2]],cwd=sys.argv[3])"
            )
            subprocess.Popen([sys.executable,'-c',helper,str(os.getpid()),str(Path(__file__).resolve()),str(ROOT)],cwd=str(ROOT))
        except Exception as exc:
            messagebox.showerror('再起動エラー',str(exc),parent=self)
            return
        if self.cloud_stop: self.cloud_stop.set()
        try:
            self.stop_phone()
        finally:
            self.destroy()

    def cloud_remember_changed(self):
        if not self.cloud_remember.get():
            self.cloud_token_path.unlink(missing_ok=True)

    def cloud_auto_login(self):
        if self.cloud_stop or not self.cloud_remember.get(): return
        try: token=cloud_crypt(self.cloud_token_path.read_bytes(),True).decode()
        except Exception:
            self.cloud_status.set('自動ログイン不可・手動ログインしてください'); return
        self.cloud_start(self.cloud_email.get(),None,token)

    def cloud_logout(self):
        if self.cloud_stop: self.cloud_stop.set()
        self.cloud_stop=None; self.cloud_ready=False; self.cloud_password.set(''); self.cloud_status.set('未ログイン')
        self.cloud_token_path.unlink(missing_ok=True); self.cloud_remember.set(False)

    def cloud_login(self):
        import threading
        email=self.cloud_email.get().strip(); password=self.cloud_password.get()
        if not email or not password:
            self.cloud_status.set('メールとパスワードを入力してください'); return
        if self.cloud_stop: self.cloud_stop.set()
        try: self.cloud_email_path.write_text(json.dumps({'email':email},ensure_ascii=False),encoding='utf-8')
        except OSError: pass
        self.cloud_start(email,password)

    def cloud_start(self,email,password,refresh_token=None):
        import threading
        if self.cloud_stop: self.cloud_stop.set()
        self.cloud_password.set(''); self.cloud_status.set('接続中…')
        stop=threading.Event(); self.cloud_stop=stop
        import queue
        self.cloud_out=queue.Queue(maxsize=1); self.cloud_ready=False; self.cloud_baseline=None
        threading.Thread(target=self.cloud_worker,args=(email,password,stop,self.cloud_out,refresh_token),daemon=True).start()

    def cloud_worker(self,email,password,stop,out,refresh_token=None):
        import urllib.request, urllib.parse, urllib.error, time
        api='AIzaSyDBXgzBUuGZeAuNPUOWe9iktIzda79ghsA'
        def request(url,data=None,form=False,method=None):
            body=None if data is None else (urllib.parse.urlencode(data).encode() if form else json.dumps(data).encode())
            headers={'Content-Type':'application/x-www-form-urlencoded' if form else 'application/json'}
            try:
                with urllib.request.urlopen(urllib.request.Request(url,data=body,headers=headers,method=method),timeout=15) as response: return json.load(response)
            except urllib.error.HTTPError as exc:
                try:
                    payload=json.loads(exc.read(65536))
                    detail=payload.get('error', '')
                    if isinstance(detail,dict): detail=detail.get('message','')
                    detail=str(detail)[:300]
                except Exception: detail='詳細取得不可'
                stage='ログイン' if 'signInWithPassword' in url else ('認証更新' if 'securetoken' in url else 'データベース')
                raise RuntimeError(f'{stage}: HTTP {exc.code} / {detail}') from None
        try:
            if refresh_token:
                a=request('https://securetoken.googleapis.com/v1/token?key='+api,dict(grant_type='refresh_token',refresh_token=refresh_token),True)
                token=a['id_token']; refresh=a['refresh_token']; uid=a['user_id']; expiry=time.monotonic()+int(a['expires_in'])-120
            else:
                a=request('https://identitytoolkit.googleapis.com/v1/accounts:signInWithPassword?key='+api,dict(email=email.strip(),password=password,returnSecureToken=True)); password=None
                token=a['idToken']; refresh=a['refreshToken']; uid=a['localId']; expiry=time.monotonic()+int(a['expiresIn'])-120
            self.cloud_queue.put((stop,'token',refresh))
            last=None; remote_seen=None; heartbeat=0
            self.cloud_queue.put((stop,'status','ログイン済み・同期確認中'))
            while not stop.is_set():
                if time.monotonic()>=expiry:
                    a=request('https://securetoken.googleapis.com/v1/token?key='+api,dict(grant_type='refresh_token',refresh_token=refresh),True); token=a['id_token']; refresh=a['refresh_token']; expiry=time.monotonic()+int(a['expires_in'])-120
                    self.cloud_queue.put((stop,'token',refresh))
                url='https://xwav-553ad-default-rtdb.asia-southeast1.firebasedatabase.app/users/'+urllib.parse.quote(uid,safe='')+'/settings.json?'+urllib.parse.urlencode({'auth':token})
                v=request(url)
                if v != last or last is None:
                    self.cloud_queue.put((stop,'data',v)); last=v
                    # Remote changes win over pending local edits.
                    try: out.get_nowait()
                    except __import__('queue').Empty: pass
                else:
                    try: pending=out.get_nowait()
                    except __import__('queue').Empty: pending=None
                    if pending is not None and not stop.is_set():
                        pending['updatedAt']=int(time.time()*1000)
                        last=request(url,pending,method='PUT')
                        self.cloud_queue.put((stop,'sent',None))
                try:
                    remote_url=url.replace('/settings.json?', '/remoteUpdate.json?')
                    now=int(time.time()*1000)
                    if now-heartbeat>=15000:
                        request(remote_url,{'pcVersion':43,'heartbeat':now},method='PATCH'); heartbeat=now
                    cmd=request(remote_url)
                    if isinstance(cmd,dict) and isinstance(cmd.get('requestId'),str) and type(cmd.get('requestedAt')) is int and 0<=now-cmd['requestedAt']<=60000 and cmd['requestId']!=cmd.get('ackId') and cmd['requestId']!=remote_seen:
                        remote_seen=cmd['requestId']
                        request(remote_url,{'ackId':remote_seen,'ackAt':now},method='PATCH')
                        self.cloud_queue.put((stop,'remote_update',None))
                except Exception: pass  # Remote control must not interrupt normal sync.
                stop.wait(3)
        except Exception as exc:
            self.cloud_queue.put((stop,'error',str(exc) if isinstance(exc,RuntimeError) else type(exc).__name__+' '+str(getattr(exc,'code',''))))

    def cloud_check(self):
        import queue
        try:
            while True:
                stop,kind,v=self.cloud_queue.get_nowait()
                if stop is not self.cloud_stop: continue
                if kind=='token':
                    if self.cloud_remember.get():
                        try:
                            tmp=self.cloud_token_path.with_suffix('.tmp'); tmp.write_bytes(cloud_crypt(v.encode())); tmp.replace(self.cloud_token_path)
                        except Exception: self.cloud_status.set('認証情報保存不可')
                    continue
                if kind=='status': self.cloud_status.set(v); continue
                if kind=='error': self.cloud_ready=False; self.cloud_status.set('接続エラー'); messagebox.showerror('クラウド同期',v,parent=self); continue
                if kind=='sent': self.cloud_status.set('送信済み'); continue
                if kind=='remote_update':
                    self.cloud_status.set('遠隔更新確認中'); self.update_check(remote=True); continue
                try:
                    if v is not None: self.cloud_apply(v)
                    self.cloud_baseline=self.cloud_snapshot(); self.cloud_ready=v is not None
                    self.cloud_status.set('双方向同期ON' if self.cloud_ready else 'Web版で初回保存してください')
                except Exception as exc: messagebox.showerror('同期設定エラー',str(exc),parent=self)
        except queue.Empty: pass
        if self.cloud_ready and self.cloud_stop and not self.cloud_stop.is_set():
            try:
                current=self.cloud_snapshot()
                if current!=self.cloud_baseline:
                    try: self.cloud_out.get_nowait()
                    except queue.Empty: pass
                    self.cloud_out.put_nowait(current); self.cloud_baseline=current
            except Exception: self.cloud_status.set('設定確認エラー')
        self.after(300,self.cloud_check)

    def linked_material_rates(self, band=None):
        # Frequency-independent symbolic model shared by every registered band.
        return [dict(p.common_rates) for p in self.material_panels]

    def refresh_linked_rates(self):
        if not hasattr(self,'linked_rates_label'): return
        rates=self.linked_material_rates()
        self.linked_rates_label.set('電磁波・音波 共通（仮想） T/A/R%：'+' / '.join(f"G{i+1}: {r['transmission']}/{r['absorption']}/{r['reflection']}" for i,r in enumerate(rates)))

    def cloud_snapshot(self):
        g=self.groups[0]; w=g._wave_selected
        names=[WAVEFORM_NAMES[i] for i in sorted(w.indices)]
        f=dict(bit=g.bit_index_var.get(),bands=[b[1] for b in BANDS if b[1] in g.active],waves=[],composite=[],modes=[n for n,v in self.sound_mode_vars.items() if v.get()],special=[n for n,v in self.special_wave_vars.items() if v.get()],continuous=self.continuous_var.get())
        validate_bit_index(f['bit'])
        def num(x):
            v=float(x); return int(v) if v.is_integer() else v
        rates=[[num(p['transmission']),num(p['absorption'])] for p in self.linked_material_rates()]
        return dict(frequency=json.dumps(f,ensure_ascii=False,separators=(',',':')),rates=json.dumps(rates,separators=(',',':')))

    def special_wave_changed(self):
        self.persist()
        for g in self.groups: g.reset_page()

    def cloud_apply(self,v):
        f=json.loads(v['frequency']); rates=json.loads(v['rates']); bit=validate_bit_index(f['bit'])
        bands={ '音波：超音波（20kHz超・上限なし）' if n in ["音波：超音波（20kHz超〜1MHz未満）","音波：高周波超音波（1MHz〜1GHz未満）","音波：極超音波（1GHz〜1THz未満）","音波：テラヘルツ音響波（1〜10THz）","音波：高周波フォノン（THz帯・仮想）","音波：極超音波（1GHz以上）"] else n for n in f['bands'] }; waves=set(); composite=set(); modes=set()
        if not bands <= {b[1] for b in BANDS} or not (waves|composite)<=set(WAVEFORM_NAMES) or not modes<=set(self.sound_mode_vars): raise ValueError('未対応の分類があります')
        if composite and (len(composite)<2 or (waves and waves!=composite)): raise ValueError('Windows版では個別波形と合成波の構成を共通にしてください')
        if len(rates)==3: rates=list(rates)+[[100,0]]
        if len(rates)!=4: raise ValueError('グループ数が不正です')
        checked=[]
        for t,a in rates:
            r=derived_material_rates(str(t),str(a))
            if r is None: raise ValueError('透過設定が不正です')
            checked.append(r)
        g=self.groups[0]; g.active=bands; g.bit_index_var.set(bit)
        g.state_data.update(composite_wave=bool(composite),individual_wave=bool(waves))
        g._wave_selected=SelectedWaves(False,[i for i,n in enumerate(WAVEFORM_NAMES) if n in (waves|composite)],bool(composite),bool(waves))
        for name,var in self.sound_mode_vars.items(): var.set(name in modes)
        self.continuous_var.set(bool(f.get('continuous',False)))
        for name,var in self.special_wave_vars.items(): var.set(name in f.get('special',['波形指定なし']))
        for panel,r in zip(self.material_panels,checked):
            panel.loading_editor=True
            try:
                panel.common_rates=r
                for k,value in r.items(): panel.edit_rates[k].set(value)
            finally: panel.loading_editor=False
            panel.apply_body()
        g.save(); self.rebuild_shared(); g.refresh(); self.title('XWAV - クラウド受信済み')

if __name__ == '__main__':
    CloudDualApp().mainloop()
