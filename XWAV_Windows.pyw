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

APP_VERSION = 212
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
# Curated simulation labels: associations are not proof of causation.
CARIES_ASSOCIATED = frozenset("streptococcus mutans|streptococcus sobrinus|scardovia wiggsiae|bifidobacterium dentium|parascardovia denticolens|propionibacterium acidifaciens|lactobacillus gasseri|lactobacillus fermentum|limosilactobacillus fermentum|lactobacillus casei|lacticaseibacillus casei|lactobacillus rhamnosus|lacticaseibacillus rhamnosus|actinomyces naeslundii|actinomyces viscosus|actinomyces gerencseriae".split('|'))
CARIES_CORE = frozenset(('streptococcus mutans','streptococcus sobrinus'))
def caries_taxon(name):
    return ' '.join(str(name).casefold().split()[:2])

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
from fractions import Fraction
from decimal import Decimal, localcontext

SOUND_BANDS = [
    ('音波','音波：超低周波音（20Hz未満）',1,20),
    ('音波','音波：可聴音（20Hz〜20kHz）',20,20001),
    ('音波','音波：超音波（20kHz超・上限なし）',20001,None),
]
BANDS.extend(SOUND_BANDS)
# Symbolic registration domains, not physical frequency limits.
BANDS.extend([("力学波","力学波：弾性波",1,None),("力学波","力学波：地震波",1,None),("力学波","力学波：水面波",1,None),("力学波","力学波：内部波",1,None),("力学波","力学波：衝撃波",1,None),("重力波","重力波：時空の変動",1,None),("物質波","物質波：電子波",1,None),("物質波","物質波：中性子波",1,None),("物質波","物質波：原子波",1,None),("プラズマ波","プラズマ波：電子波",1,None),("プラズマ波","プラズマ波：イオン波",1,None),("スピン波","スピン波：磁性体",1,None),("熱波","熱波：温度変動",1,None),("反応・興奮波","反応・興奮波：化学波",1,None),("反応・興奮波","反応・興奮波：神経興奮波",1,None)])
BAND_NAMES = {name for _, name, _, _ in BANDS}


BAND_SIGNS = {'正のみ': (1,), '負のみ': (-1,), '両方': (1, -1)}
SIGN_MODE = {signs: mode for mode, signs in BAND_SIGNS.items()}
STATIC_BAND = '静的 0Hz'


def registered_signs(name, modes):
    return (1,) if name == STATIC_BAND else BAND_SIGNS.get(modes.get(name), (1, -1))


FIXED_BIT_INDEX = '0'
def registered_resonance_enabled(settings):
    return not (isinstance(settings, dict) and settings.get('mode') == 'registered' and settings.get('enabled') is False)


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
    whole_hz = abs(ticks) // SCALE
    if whole_hz.bit_length() > 330:
        exponent = len(str(whole_hz)) - 1
        return f'約{"-" if ticks < 0 else ""}10^{exponent}（桁概算）'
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
    # 旧15帯域版から移行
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


SINE_WAVE = '正弦波'


def base_band_name(name):
    return re.sub(r' \[\d+/\d+\]$', '', name).split(' / ')[0]


def promote_bands(names, modes, aliases=None):
    promoted = {}
    for name in names:
        base = base_band_name(name)
        if aliases:
            base = aliases.get(base, base)
        promoted.setdefault(base, set()).update(registered_signs(name, modes))
    return {name: SIGN_MODE[tuple(sign for sign in (1, -1) if sign in signs)]
            for name, signs in promoted.items()}


def normalize_harmonics(settings):
    return {
        'enabled': settings.get('enabled') is True,
        'count': validate_registration_multiplier(settings.get('count', '1')),
        'step': validate_harmonic_step(settings.get('step', '1')),
    }


class App(ttk.Frame):
    def __init__(self, master, group, state, coordinator):
        super().__init__(master)
        self.group = group
        self.coordinator = coordinator
        # self.title('XWAV DEPTH・可変分割・基本24波形・仮想待機')
        self.state_data = state
        self.resonance_enabled = tk.BooleanVar(value=registered_resonance_enabled(state.get('resonance')))
        self.state_data.pop('wave_growth_level', None)
        self.active = {name for name in state.get('active', ()) if name in BAND_NAMES}
        self.band_signs = dict(state.get('band_signs', {}))
        self.page = 0
        try:
            self.harmonics = normalize_harmonics({
                'enabled': state.get('harmonic_enabled', False),
                'count': state.get('harmonic_count', '1'),
                'step': state.get('harmonic_step', '1'),
            })
        except ValueError:
            self.harmonics = normalize_harmonics({})
        self.harmonic_enabled = tk.BooleanVar(value=self.harmonics['enabled'])
        self.harmonic_count_var = tk.StringVar(value=self.harmonics['count'])
        self.harmonic_step_var = tk.StringVar(value=self.harmonics['step'])
        self.scope = tk.StringVar(value='すべて')
        self.status = tk.StringVar()
        self.page_info = tk.StringVar()
        self._audio_callback_status = ''
        self._wobble_phase = 0.0
        self._make_ui()
        self._settings_save_job = None
        self.refresh()


    def _make_ui(self):
        root = ttk.Frame(self, padding=5)
        root.pack(fill='both', expand=True)
        ttk.Checkbutton(self.coordinator.resonance_controls, text='仮想共鳴', variable=self.resonance_enabled,
                        command=self.save_frequency_selection).pack(side='left', padx=(0, 5))
        ttk.Label(root, text='正弦波・完全連続（Δf→0）').pack(anchor='w', pady=(0, 2))
        self.make_harmonic_controls(root)

        info = ttk.LabelFrame(root, text='現在の設定情報', padding=2)
        info.pack(fill='x', pady=1)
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
        self.tree = ttk.Treeview(listing, columns=('number','band','hz','wave','state','resonance'),
                                 show='headings', selectmode='browse', height=4)
        for col, label, width in [('number','番号',55),('band','帯域',125),('hz','周波数（Hz）',155),
                                  ('wave','波形',110),('state','状態',130),('resonance','共鳴応答',80)]:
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
        for key in ('band_parts', 'angle_enabled', 'angle_step_degrees', 'phase_degrees', 'magnetic_direction',
                    'spatial_settings', 'frequency_step_hz', 'remote_key', 'custom_wave_components',
                    'bit_audio_enabled', 'tone_peak_percent', 'output_gain_db', 'output_gain_unit', 'wobble_enabled',
                    'wobble_rate_hz', 'wobble_phase', 'composite_wave', 'individual_wave'):
            self.state_data.pop(key, None)
        self.state_data.update(
            version=1, basic_waves=[SINE_WAVE],
            waiting_waveforms={'fixed24': True, 'indices': [0]},
            active=[b[1] for b in BANDS if b[1] in self.active],
            band_signs={name: SIGN_MODE[self.signs(name)] for name in self.active if name != STATIC_BAND},
            bit_index_expression=FIXED_BIT_INDEX,
            harmonic_enabled=self.harmonics['enabled'], harmonic_count=self.harmonics['count'],
            harmonic_step=self.harmonics['step'], resonance=self.resonance_settings(),
        )
        self.coordinator.persist()

    def resonance_settings(self):
        return {'enabled': self.resonance_enabled.get(), 'mode': 'registered'}

    def save_frequency_selection(self):
        try:
            self.save()
        except (ValueError, OSError) as exc:
            messagebox.showerror('保存エラー', str(exc), parent=self)
        self.reset_page()

    def make_harmonic_controls(self, parent):
        harmonics = ttk.LabelFrame(parent, text='高調波（仮想）', padding=4)
        harmonics.pack(fill='x', pady=2)
        ttk.Checkbutton(harmonics, text='高調波を登録', variable=self.harmonic_enabled,
                        command=self.apply_harmonics).grid(row=0, column=0, columnspan=5, sticky='w')
        for col, (label, variable) in enumerate((('最大次数', self.harmonic_count_var), ('次数刻み', self.harmonic_step_var))):
            ttk.Label(harmonics, text=label).grid(row=1, column=2*col, padx=2, sticky='w')
            ttk.Entry(harmonics, textvariable=variable, width=8).grid(row=1, column=2*col+1, sticky='w')
        ttk.Button(harmonics, text='保存', command=self.apply_harmonics).grid(row=1, column=4, padx=2)

    def set_harmonics(self, settings):
        self.harmonics = settings
        self.harmonic_enabled.set(settings['enabled'])
        self.harmonic_count_var.set(settings['count'])
        self.harmonic_step_var.set(settings['step'])

    def apply_harmonics(self):
        old = self.harmonics
        try:
            self.set_harmonics(normalize_harmonics({
                'enabled': self.harmonic_enabled.get(),
                'count': self.harmonic_count_var.get(),
                'step': self.harmonic_step_var.get(),
            }))
            self.save()
        except (ValueError, OSError) as exc:
            self.set_harmonics(old)
            messagebox.showerror('高調波設定エラー', str(exc), parent=self)
            return
        self.reset_page()

    def harmonic_description(self):
        return '高調波 1～' + operand_hint(self.harmonics['count']) + '倍 / 刻み ' + operand_hint(self.harmonics['step'])

    def register_group(self, group):
        for b in BANDS:
            if group is None or b[0] == group:
                self.active.add(b[1])
        self.save()
        self.reset_page()




    def set_all_for_sign(self, sign, checked):
        for _, name, _, _ in BANDS:
            if name == STATIC_BAND:
                continue
            signs = set(self.signs(name))
            self.set_signs(name, signs | {sign} if checked else signs - {sign})
        try:
            self.save()
        except (ValueError, OSError) as exc:
            self.reset_page()
            self.status.set(f'帯域は変更済み・保存エラー: {exc}')
            return
        self.reset_page()

    def clear_all(self):
        if messagebox.askyesno('確認', '全帯域の待機登録をすべて解除しますか？\n元のXWAV登録データには影響しません。'):
            self.active.clear()
            self.save()
            self.reset_page()

    def signs(self, name):
        return registered_signs(name, self.band_signs) if name in self.active else ()

    def set_signs(self, name, signs):
        ordered = tuple(sign for sign in (1, -1) if sign in signs)
        if ordered:
            self.active.add(name)
            if name != STATIC_BAND:
                self.band_signs[name] = SIGN_MODE[ordered]
        else:
            self.active.discard(name)

    def refresh(self):
        self.coordinator.refresh_shared()
        resonance = self.resonance_enabled.get()
        columns = ('number', 'band', 'hz', 'wave', 'state')
        if resonance:
            columns += ('resonance',)
            targets = sum(len(self.signs(name)) for name in self.active if name != STATIC_BAND)
            self.coordinator.resonance_summary.set(f'ON：登録済み全帯域（{targets:,} 帯域・符号）')
        else:
            self.coordinator.resonance_summary.set('OFF')
        self.tree.configure(displaycolumns=columns)
        scope = self.scope.get()
        intervals = [(band, sign) for band in BANDS
                     if scope in ('すべて', band[0], band[1])
                     for sign in self.signs(band[1])]
        dynamic = any(band[1] != STATIC_BAND for band, _ in intervals)
        total = '𝔠 = 2^ℵ₀（非可算無限）' if dynamic else str(len(intervals))
        status = ['完全連続（Δf→0・仮想）', '登録総数：' + total]
        if self.harmonics['enabled']:
            status.append(self.harmonic_description())
        self.status.set('\n'.join(status))

        self.tree.delete(*self.tree.get_children())
        count = len(intervals)
        pages = max(1, (count + PAGE_SIZE - 1) // PAGE_SIZE)
        self.page = min(self.page, pages - 1)
        start = PAGE_SIZE * self.page
        for i, ((_, name, lo, hi), sign) in enumerate(intervals[start:start + PAGE_SIZE], start + 1):
            if name == STATIC_BAND:
                hz, wave, state, response = '0', '静的成分', '静的成分', '—'
            else:
                lower = band_text(lo)
                upper = '∞' if hi is None else band_text(hi)
                if sign == -1:
                    hz = f'(-{upper}, {"-" if lo else ""}{lower}' + (']' if lo else ')') + ' Hz'
                else:
                    hz = ('[' if lo else '(') + f'{lower}, {upper}) Hz'
                wave = SINE_WAVE
                state = self.harmonic_description() if self.harmonics['enabled'] else '連続区間'
                response = '100.00%' if resonance else '—'
            self.tree.insert('', 'end', values=(i, name, hz, wave, state, response), tags=('pos',))
        self.page_info.set(f'連続区間：{count}件 ｜ ページ {self.page+1}/{pages}')

    def reset_page(self):
        self.set_page(0)

    def set_page(self, page):
        self.page = max(0, page)
        self.refresh()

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

def normalize_material_rates(rates):
    return derived_material_rates(rates.get('transmission','100'), rates.get('absorption','0')) or derived_material_rates('100','0')


def derived_material_rates(t, a):
    try:
        t, a = Decimal(str(t)), Decimal(str(a))
        if not (t.is_finite() and a.is_finite() and 0 <= t <= 100 and 0 <= a <= 100 and t+a <= 100):
            return None
        return dict(transmission=str(t), absorption=str(a), reflection=str(100-t-a))
    except (InvalidOperation, ValueError):
        return None


AUTO_DIFFRACTION = '全周波数に自動'
AUTO_WIDTH_RATIO = 0.1
DIFFRACTION_MODES = ('固定回折', '障害物幅から計算', '広帯域・多尺度回折', AUTO_DIFFRACTION)
WIDE_DIFFRACTION_PRESET = {
    'diffraction_mode': AUTO_DIFFRACTION,
    'obstacle_width': '0.001',
    'diffraction_wavelength': '0.01',
    'diffraction_angle': '45',
    'wide_diffraction_preset_v1': True,
}


def strip_diffraction(width, wavelength, angle):
    """Normalized far-field intensity of the diffracted component from a thin strip."""
    if not all(math.isfinite(v) for v in (width, wavelength, angle)) or width <= 0 or wavelength <= 0 or not 0 <= angle <= 90:
        raise ValueError('幅・波長は正の有限値、観測角は 0〜90° を入力してください。')
    sine = math.sin(math.radians(angle))
    x = math.pi * (width * sine / wavelength)
    if not x:
        intensity = 100.0
    elif x > 1e8:
        intensity = 0.0  # The envelope is below the display precision.
    else:
        intensity = 100 * (math.sin(x) / x) ** 2
    first_zero = math.degrees(math.asin(wavelength / width)) if wavelength <= width else None
    return intensity, first_zero


MAX_PROPAGATION_BOUNCES = 256
PROPAGATION_FLAGS = (
    ('enabled', '空間伝搬モード'),
    ('omni', '全方向伝搬'),
    ('diffraction', '自動回折'),
    ('reflection', '多重反射'),
    ('transmission', '多層透過'),
    ('scattering', '散乱'),
    ('refraction', '屈折'),
)


def normalize_propagation(raw):
    raw = raw if isinstance(raw, dict) else {}
    result = {name: raw.get(name, name == 'omni') is True for name, _ in PROPAGATION_FLAGS}
    for key, maximum in (('layers', 8), ('bounces', MAX_PROPAGATION_BOUNCES)):
        value = raw.get(key, 2)
        result[key] = value if type(value) is int and 1 <= value <= maximum else 2
    return result


def propagation_bins(settings, details, transmission, reflection):
    """Relative power at 36 equal sectors of one virtual receiver ring."""
    bins = 36
    power = [0.0] * bins
    layers = settings['layers'] if settings['transmission'] else 0
    reflect = reflection if settings['reflection'] else 0
    transmit = transmission if layers else 1 - reflect
    scatter = float(details['scattering']) / 100 if settings['scattering'] else 0
    shift = float(details['refraction']) / 10 if settings['refraction'] else 0
    kernel = [(0, 1.0)]
    if settings['diffraction']:
        if details.get('diffraction_mode') == AUTO_DIFFRACTION:
            width, wavelength = AUTO_WIDTH_RATIO, 1.0
        else:
            width = float(details['obstacle_width'])
            wavelength = float(details['diffraction_wavelength'])
        samples = [(i, strip_diffraction(width, wavelength, abs(i)*10)[0]) for i in range(-9, 10)]
        total = sum(weight for _, weight in samples)
        kernel = [(i, weight / total) for i, weight in samples]

    directions = range(bins) if settings['omni'] else (0,)
    def send(amount, turn):
        if not amount:
            return
        unit = amount / len(directions)
        diffuse = amount * scatter / bins
        weights = [diffuse] * bins
        for source in directions:
            for delta, fraction in kernel:
                target = (source + delta + turn + shift) % bins
                lower = int(target)
                part = target - lower
                value = unit * (1 - scatter) * fraction
                weights[lower % bins] += value * (1 - part)
                weights[(lower + 1) % bins] += value * part
        for i, weight in enumerate(weights):
            power[i] += weight

    send(transmit ** max(1, layers), 0)
    pool = reflect * sum(transmit ** i for i in range(max(1, layers)))
    for bounce in range(1, settings['bounces'] + 1):
        if not pool or reflect == 1:
            break
        send(pool * (1 - reflect), 18 + 4*(bounce-1))
        pool *= reflect
    return power


MATERIAL_GROUP_LABELS = ('G5 水分子', 'G6 金属原子', 'G7 大気・気体')


class MaterialGroupPanel(ttk.Frame):
    def __init__(self, parent, owner, index, settings):
        super().__init__(parent, padding=2)
        self.owner=owner
        self.index=index
        self.body_settings=settings
        self.build_body_panel(self)

    def persist(self):
        self.owner.material_group_states[self.index]=self.body_settings
        self.owner.body_settings={'model':'g5_g7','material_groups':self.owner.material_group_states}
        if len(self.owner.material_panels) == len(MATERIAL_GROUP_LABELS):
            self.owner.persist()

    def build_body_panel(self, parent):
        self.material_names=list(dict.fromkeys(self.body_settings.get('materials',[])))
        material_set=set(self.material_names)
        self.material_registration=list(dict.fromkeys(n for n in self.body_settings.get("registration_order",self.material_names) if n in material_set))
        registered=set(self.material_registration)
        self.material_registration.extend(n for n in self.material_names if n not in registered)
        materials=material_set
        self.folders=list(dict.fromkeys(['未分類']+[x for x in self.body_settings.get('folders',[]) if isinstance(x,str) and x]))
        self.folder_map=dict(self.body_settings.get('folder_map',{}))
        self.closed_folders=set(self.body_settings.get('closed_folders',[]))
        self.merge_aliases=dict(self.body_settings.get('merge_aliases',{}))
        self.folder_aliases=dict(self.body_settings.get('folder_aliases',{}))
        old=self.body_settings
        self.body_enabled=tk.BooleanVar(value=bool(old.get('enabled',True)))
        self.rate_defaults={'transmission':'100','absorption':'0','reflection':'0'}
        self.rate_defaults.update({k:str(v) for k,v in old.get('common_rates',{}).items() if k in self.rate_defaults})
        self.rate_defaults=normalize_material_rates(self.rate_defaults)
        self.common_rates=dict(self.rate_defaults)
        detail_path = self.owner.path.with_name('wave_details_g%d.json' % (self.index+5))
        self.wave_detail_path = detail_path
        raw_details = old.get('wave_details', {})
        try:
            if detail_path.exists():
                raw_details = json.loads(detail_path.read_text(encoding='utf-8'))
        except (OSError, ValueError):
            pass
        self.wave_details = self.normalize_wave_details(raw_details)
        if not isinstance(raw_details, dict) or raw_details.get('wide_diffraction_preset_v1') is not True:
            self.wave_details.update(WIDE_DIFFRACTION_PRESET)
        if raw_details != self.wave_details:
            try:
                self.write_wave_details(self.wave_details)
            except OSError as exc:
                self._wave_detail_save_error = str(exc)
        rate_panel = ttk.LabelFrame(parent, text='グループの透過設定', padding=6)
        rate_panel.pack(fill='x', pady=(0, 4))
        ttk.Checkbutton(rate_panel, text=f'G{self.index+5} を有効', variable=self.body_enabled,
                        command=self.apply_body).pack(anchor='w', pady=(0, 4))
        ratebar = ttk.Frame(rate_panel)
        ratebar.pack(fill='x')
        self.edit_rates={k:tk.StringVar(value=self.common_rates[k]) for k in ('transmission','absorption','reflection')}
        for j,(k,label) in enumerate(zip(self.edit_rates,('透過%','吸収%','反射%'))):
            ttk.Label(ratebar,text=label).grid(row=0,column=j)
            entry=ttk.Entry(ratebar,textvariable=self.edit_rates[k],width=6,state='readonly' if j==2 else 'normal')
            entry.grid(row=1,column=j,sticky='ew'); ratebar.columnconfigure(j,weight=1)
            if j!=2: entry.bind('<Return>',self.edit_rate_changed); entry.bind('<FocusOut>',self.edit_rate_changed)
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
        self._rate_job=None
        for k in ('transmission','absorption'):
            self.edit_rates[k].trace_add('write',self.schedule_rate_change)
        # Group checkbox saves immediately via its command.
        self._initial_material_render=True
        try:
            self.render_materials(saved)
        finally:
            self._initial_material_render=False
        self.apply_body()
        if getattr(self, '_wave_detail_save_error', None):
            self.body_result.set('回折設定を保存できません：' + self._wave_detail_save_error)

    WAVE_DETAILS = (('scattering','散乱率 (%)','0',0,100),('refraction','屈折角 (°)','0',-180,180),('diffraction','回折強度 (%)','0',0,100),('reemission','再放射率 (%)','0',0,100),('resonance','共振倍率','1',0,None))

    DIFFRACTION_FIELDS = (
        ('obstacle_width', '障害物幅 (m)', WIDE_DIFFRACTION_PRESET['obstacle_width']),
        ('diffraction_wavelength', '波長 (m)', WIDE_DIFFRACTION_PRESET['diffraction_wavelength']),
        ('diffraction_angle', '観測角 (°)', WIDE_DIFFRACTION_PRESET['diffraction_angle']),
    )

    @classmethod
    def normalize_wave_details(cls, values):
        values = values if isinstance(values, dict) else {}
        result = {}
        for key, label, default, lo, hi in cls.WAVE_DETAILS:
            try:
                v = Decimal(str(values.get(key, default)))
                if not v.is_finite() or v < lo or (hi is not None and v > hi):
                    raise ValueError(label)
                result[key] = str(v)
            except (InvalidOperation, ValueError, TypeError):
                result[key] = default
        mode = values.get('diffraction_mode', AUTO_DIFFRACTION)
        result['diffraction_mode'] = mode if mode in DIFFRACTION_MODES else DIFFRACTION_MODES[0]
        for key, _, default in cls.DIFFRACTION_FIELDS:
            try:
                v = float(values.get(key, default))
                valid = math.isfinite(v) and (0 <= v <= 90 if key == 'diffraction_angle' else v > 0)
            except (TypeError, ValueError, OverflowError):
                valid = False
            result[key] = str(v) if valid else default
        if (values.get('auto_diffraction_v1') is not True and mode == DIFFRACTION_MODES[1]
                and all(float(result[key]) == float(default) for key, _, default in cls.DIFFRACTION_FIELDS)):
            result['diffraction_mode'] = AUTO_DIFFRACTION
        result['auto_diffraction_v1'] = True
        result['propagation'] = normalize_propagation(values.get('propagation'))
        result['wide_diffraction_preset_v1'] = values.get('wide_diffraction_preset_v1') is True
        return result

    def write_wave_details(self, details):
        path = self.wave_detail_path
        path.parent.mkdir(parents=True, exist_ok=True)
        tmp = path.with_suffix('.tmp')
        tmp.write_text(json.dumps(details, ensure_ascii=False), encoding='utf-8')
        os.replace(tmp, path)

    def build_wave_details(self, parent):
        form = ttk.LabelFrame(parent, text='波の詳細設定', padding=3)
        form.pack(fill='x', pady=(4, 0))
        form.columnconfigure(1, weight=1)
        fields, entries, labels = {}, {}, {}
        definitions = [(k, label, default) for k, label, default, _, _ in self.WAVE_DETAILS]
        for i, (key, label, _) in enumerate(definitions + list(self.DIFFRACTION_FIELDS)):
            row = i if i < len(definitions) else i + 2
            labels[key] = ttk.Label(form, text=label)
            labels[key].grid(row=row, column=0, sticky='w', padx=2, pady=1)
            fields[key] = tk.StringVar(value=self.wave_details[key])
            entries[key] = ttk.Entry(form, textvariable=fields[key], width=7)
            entries[key].grid(row=row, column=1, sticky='ew', padx=2, pady=1)
        mode = tk.StringVar(value=self.wave_details['diffraction_mode'])
        ttk.Label(form, text='回折方式').grid(row=6, column=0, columnspan=2, sticky='w', padx=2)
        ttk.Combobox(form, textvariable=mode, values=DIFFRACTION_MODES, state='readonly', width=10).grid(row=7, column=0, columnspan=2, sticky='ew', padx=2, pady=1)
        result = tk.StringVar()
        ttk.Label(form, textvariable=result, wraplength=150, justify='left').grid(row=11, columnspan=2, sticky='w', padx=2, pady=5)

        def preview(*_):
            choice = mode.get()
            for key, _, _ in self.DIFFRACTION_FIELDS:
                visible = choice in DIFFRACTION_MODES[1:3] and (key != 'obstacle_width' or choice == DIFFRACTION_MODES[1])
                for widget in (labels[key], entries[key]):
                    if visible:
                        widget.grid()
                    else:
                        widget.grid_remove()
            for widget in (labels['diffraction'], entries['diffraction']):
                if choice == DIFFRACTION_MODES[0]:
                    widget.grid()
                else:
                    widget.grid_remove()
            if choice == AUTO_DIFFRACTION:
                result.set('0 Hz を除く全周波数に適用。仮想障害物幅は波長の1/10。')
                return
            if choice == DIFFRACTION_MODES[0]:
                result.set('固定回折では入力した回折強度を保存します。')
                return
            try:
                wavelength = float(fields['diffraction_wavelength'].get())
                angle = float(fields['diffraction_angle'].get())
                if choice == DIFFRACTION_MODES[1]:
                    intensity, zero = strip_diffraction(float(fields['obstacle_width'].get()), wavelength, angle)
                    minimum = f'{zero:.4g}°' if zero is not None else '0〜90°に無し'
                    result.set(f'相対回折強度：{intensity:.2f}%｜最初の暗点：{minimum}\n薄い帯状障害物の遠方回折。正面の回折成分を100%とします。')
                else:
                    values = [strip_diffraction(10.0**i, wavelength, angle)[0] for i in range(-9, 3)]
                    result.set(f'相対回折強度：{min(values):.2f}〜{max(values):.2f}%\n薄い帯状障害物を1 nm〜100 mの12寸法で試算。')
            except (ValueError, OverflowError):
                result.set('幅と波長は正の有限値、観測角は0〜90°を入力してください。')

        mode.trace_add('write', preview)
        for key, _, _ in self.DIFFRACTION_FIELDS:
            fields[key].trace_add('write', preview)
        preview()

        def save():
            try:
                for key,label,default,lo,hi in self.WAVE_DETAILS:
                    if key == 'diffraction' and mode.get() != DIFFRACTION_MODES[0]:
                        continue
                    v = Decimal(fields[key].get())
                    if not v.is_finite() or v < lo or (hi is not None and v > hi):
                        raise ValueError(label)
                if mode.get() in DIFFRACTION_MODES[1:3]:
                    width = float(fields['obstacle_width'].get()) if mode.get() == DIFFRACTION_MODES[1] else 1
                    strip_diffraction(width, float(fields['diffraction_wavelength'].get()), float(fields['diffraction_angle'].get()))
            except (InvalidOperation, ValueError):
                messagebox.showerror('入力エラー','設定範囲内の有限数を入力してください。',parent=form)
                return
            next_details = self.normalize_wave_details({
                **self.wave_details,
                **{k: v.get() for k, v in fields.items()},
                'diffraction_mode': mode.get(),
                'wide_diffraction_preset_v1': True,
                'auto_diffraction_v1': True,
            })
            try:
                self.write_wave_details(next_details)
            except OSError as exc:
                messagebox.showerror('保存エラー',str(exc),parent=form)
                return
            self.wave_saved = True
            self.wave_details = next_details
            self.body_settings['wave_details'] = dict(next_details)
            refresh = getattr(self, '_refresh_propagation', None)
            if refresh:
                refresh()
            result.set('保存済み')
        ttk.Button(form,text='保存',command=save).grid(row=12,column=0,pady=3)
        def reset():
            for key, _, default in definitions + list(self.DIFFRACTION_FIELDS):
                fields[key].set(default)
            mode.set(WIDE_DIFFRACTION_PRESET['diffraction_mode'])
        ttk.Button(form,text='初期値',command=reset).grid(row=12,column=1,pady=3)

        def sync_wave_fields():
            for key, field in fields.items():
                field.set(self.wave_details[key])
            mode.set(self.wave_details['diffraction_mode'])
            preview()
        self._sync_wave_fields = sync_wave_fields

    @classmethod
    def cloud_wave_row(cls, values):
        if not isinstance(values, dict) or values.get('diffraction_mode') not in DIFFRACTION_MODES:
            raise ValueError('回折方式が不正です')
        row = {'diffraction_mode': values['diffraction_mode']}
        for key, label, _, lo, hi in cls.WAVE_DETAILS + tuple(
            (k, label, default, 0, 90 if k == 'diffraction_angle' else None)
            for k, label, default in cls.DIFFRACTION_FIELDS
        ):
            try:
                value = float(values[key])
            except (KeyError, TypeError, ValueError, OverflowError):
                raise ValueError(label + 'の同期値が不正です') from None
            if (isinstance(values[key], bool) or not math.isfinite(value) or value < lo
                    or (hi is not None and value > hi)
                    or (key in ('obstacle_width','diffraction_wavelength') and value == 0)):
                raise ValueError(label + 'の同期値が不正です')
            row[key] = value
        return row

    def apply_cloud_wave(self, settings, row):
        details = dict(self.wave_details)
        if settings is not None:
            details['propagation'] = normalize_propagation(settings)
        changed = row is not None and row != self.cloud_wave_row(details)
        if changed:
            details.update({key: str(value) for key, value in row.items()})
        if details != self.wave_details:
            self.write_wave_details(details)
            self.wave_details = details
            self.body_settings['wave_details'] = dict(details)
            if changed:
                self._sync_wave_fields()
            self._sync_propagation_controls()
        self.wave_saved = row is not None

    def build_propagation_controls(self, parent):
        controls = ttk.Frame(parent)
        controls.pack(fill='x')
        settings = self.wave_details['propagation']
        flags = {key: tk.BooleanVar(value=settings[key]) for key, _ in PROPAGATION_FLAGS}
        for i, (key, label) in enumerate(PROPAGATION_FLAGS):
            ttk.Checkbutton(controls, text='空間伝搬を有効' if key == 'enabled' else label, variable=flags[key]).grid(row=i, column=0, columnspan=2, sticky='w')
        counts = {}
        for row, (key, label, maximum) in enumerate((('layers','層数',8),('bounces','最大反射回数',MAX_PROPAGATION_BOUNCES)), len(PROPAGATION_FLAGS)):
            ttk.Label(controls, text=label).grid(row=row, column=0, sticky='w')
            counts[key] = tk.StringVar(value=str(settings[key]))
            ttk.Combobox(controls, textvariable=counts[key], values=tuple(range(1, maximum+1)),
                         state='readonly', width=4).grid(row=row, column=1, sticky='w')
        self.build_wave_details(parent)
        canvas = tk.Canvas(parent, width=122, height=106, background='#f3f6f9', highlightthickness=0)
        canvas.pack(pady=(3, 0))
        summary = tk.StringVar()
        ttk.Label(parent, textvariable=summary, wraplength=146).pack(fill='x', pady=2)
        pending = None
        updating = False
        def render():
            settings = self.wave_details['propagation']
            canvas.delete('all')
            cx, cy, radius = 58, 53, 43
            canvas.create_oval(cx-radius, cy-radius, cx+radius, cy+radius, outline='#9aa8b7')
            canvas.create_text(cx+radius+9, cy, text='0°', fill='#233044')
            if not settings['enabled']:
                summary.set('空間伝搬 OFF')
                return
            t = float(self.common_rates['transmission']) / 100
            r = float(self.common_rates['reflection']) / 100
            power = propagation_bins(settings, self.wave_details, t, r)
            scale = max(power, default=0)
            if self.body_enabled.get() and scale:
                for i, value in enumerate(power):
                    if value <= 0:
                        continue
                    angle = math.radians(i*10)
                    distance = radius * math.sqrt(value / scale)
                    canvas.create_line(cx, cy, cx+distance*math.cos(angle), cy-distance*math.sin(angle), fill='#0a6880', width=2)
            total = sum(power) if self.body_enabled.get() else 0
            maximum = power.index(scale)
            peak = f'｜最大 {maximum*10}°・{scale:.2%}' if total else ''
            summary.set(f'仮想到達率 {total:.2%}{peak}')

        def flush():
            nonlocal pending
            if pending is None:
                return
            parent.after_cancel(pending)
            pending = None
            try:
                self.write_wave_details(self.wave_details)
            except OSError as exc:
                summary.set('自動保存エラー：' + str(exc))
            else:
                render()
        def changed(*_):
            nonlocal pending
            if updating:
                return
            updated = {key: var.get() for key, var in flags.items()}
            updated.update({key: int(var.get()) for key, var in counts.items()})
            self.wave_details['propagation'] = normalize_propagation(updated)
            self.body_settings['wave_details'] = dict(self.wave_details)
            if pending is not None:
                parent.after_cancel(pending)
            pending = parent.after(200, flush)
        def sync_controls():
            nonlocal updating
            updating = True
            settings = self.wave_details['propagation']
            try:
                for key, var in flags.items():
                    var.set(settings[key])
                for key, var in counts.items():
                    var.set(str(settings[key]))
            finally:
                updating = False
            render()
        self._flush_propagation = flush
        self._sync_propagation_controls = sync_controls
        for var in (*flags.values(), *counts.values()):
            var.trace_add('write', changed)
        self._refresh_propagation = render
        render()

    def material_snapshot(self):
        return {n:{'enabled':self.material_data[n]['enabled'],'rates':dict(self.common_rates)} for n in self.material_names if n in self.material_data}

    def render_materials(self,saved):
        tree=self.material_tree
        previous=self.editing
        self.editing=None
        self.material_data={n:{'enabled':True,'rates':dict(self.common_rates)} for n in self.material_names}
        self.filter_materials()
        if previous in self.material_data: self.restore_names([previous])

    def filter_materials(self, query=''):
        tree=self.material_tree
        tree.delete(*tree.get_children())
        self.row_names={}
        self.folder_rows={}
        self.pending_material_rows={}
        self.loading_material_folders = set()
        row_budget = 500
        q=query.strip().casefold()
        self.search_active=bool(q)
        visible=0
        grouped = {}
        folder_matches={f for f in self.folders if q and q in f.casefold()}
        for n in self.material_names:
            f = self.folder_map.get(n, '未分類')
            if not q or q in n.casefold() or f in folder_matches:
                grouped.setdefault(f, []).append(n)
        for f in self.folders:
            names = grouped.get(f, [])
            if not names: continue
            # Large categories start collapsed and populate only when opened.
            expanded=(bool(q) or f not in self.closed_folders) and len(names)<=row_budget and not getattr(self,'_initial_material_render',False)
            parent=tree.insert('', 'end',text=f+' ('+str(len(names))+')',open=expanded)
            self.folder_rows[parent]=f
            if not expanded:
                self.pending_material_rows[parent]=names
                tree.insert(parent,'end',text='展開して表示')
            else:
                row_budget -= len(names)
                for n in names:
                    iid=tree.insert(parent,'end',text=self.material_display_name(n),values=(n,*self.material_data[n]['rates'].values()))
                    self.row_names[iid]=n
            visible+=len(names)
        self.select_material()
        self.material_count.set(f'{visible}/{len(self.material_names)}項目・仮想計算')

    def material_display_name(self,n):
        return n

    def select_material(self,event=None):
        sel=self.material_tree.selection(); self.editing=self.row_names.get(sel[0]) if sel else None
        names=self.selected_names() if sel else []
        self.loading_editor=True
        try:
            self.edit_name.set(self.editing if len(names)==1 and self.editing else f'{len(names)}件選択' if names else '物質・分類を選択')
        finally: self.loading_editor=False

    def schedule_rate_change(self,*args):
        if self.loading_editor: return
        if self._rate_job is not None: self.after_cancel(self._rate_job)
        self._rate_job=self.after(600,self.edit_rate_changed)

    def edit_rate_changed(self,*args):
        if self._rate_job is not None:
            self.after_cancel(self._rate_job); self._rate_job=None
        if self.loading_editor: return
        r=derived_material_rates(self.edit_rates['transmission'].get(),self.edit_rates['absorption'].get())
        if r is None:
            self.body_result.set('透過＋吸収は0〜100%にしてください（未適用）'); return
        if r==self.common_rates: return
        self.common_rates=r
        self.edit_rates['reflection'].set(r['reflection'])
        self.apply_body()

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

    def material_folder_batch(self, parent, offset=0, immediate=False):
        tree = self.material_tree
        names = self.pending_material_rows.get(parent)
        if names is None or not tree.exists(parent):
            return
        if offset == 0:
            children = tree.get_children(parent)
            for iid in children:
                self.row_names.pop(iid, None)
            tree.delete(*children)
        end = len(names) if immediate else min(offset + 100, len(names))
        for n in names[offset:end]:
            iid = tree.insert(parent, 'end', text=self.material_display_name(n),
                              values=(n, *self.material_data[n]['rates'].values()))
            self.row_names[iid] = n
        if end == len(names):
            self.pending_material_rows.pop(parent, None)
            self.loading_material_folders.discard(parent)
        else:
            self.after(10, lambda: self.material_folder_batch(parent, end))

    def folder_open(self,opened):
        tree=self.material_tree
        parent=tree.focus()
        if opened and parent in self.pending_material_rows and parent not in self.loading_material_folders:
            self.loading_material_folders.add(parent)
            self.material_folder_batch(parent)
        if getattr(self,'search_active',False): return
        f=self.folder_rows.get(self.material_tree.focus())
        if f:
            was_closed=f in self.closed_folders
            if opened: self.closed_folders.discard(f)
            else: self.closed_folders.add(f)
            if was_closed==opened: self.schedule_body()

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
        names=set(names)
        for parent, pending in list(self.pending_material_rows.items()):
            if names.intersection(pending):
                self.material_tree.focus(parent)
                self.material_folder_batch(parent, immediate=True)
                self.material_tree.item(parent,open=True)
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
        return 'break'

    def move_selected(self,target):
        if target==self.index: return
        names=self.selected_names()
        if len(names)>1 and not messagebox.askyesno('一括移動',f'{len(names)}項目をG{target+5}へ移動しますか？',parent=self): return
        for n in names: self.owner.transfer_material(self.index,n,target,tk.StringVar(value=f'G{self.index+5}'))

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
        prompt=f'「{next(iter(selected))}」を削除しますか？' if len(selected)==1 else f'G{self.index+5}の選択した{len(selected)}項目を削除しますか？'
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
        dialog.title(f'G{self.index+5} 一括削除')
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
            if not messagebox.askyesno('一括削除',f'G{self.index+5}の{len(selected)}項目を削除しますか？',parent=dialog): return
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
            self.body_settings={'disabled_materials':[],'enabled':bool(self.body_enabled.get()),'layers':[],'materials':list(self.material_names),'registration_order':list(self.material_registration),'model':'group_rates','organ_expansion_v1':True,'common_rates':dict(self.common_rates) if True else {}}
            if True: self.body_settings.update(folders=self.folders,folder_map=self.folder_map,closed_folders=list(self.closed_folders),merge_aliases=dict(self.merge_aliases),folder_aliases=dict(self.folder_aliases))
            self.body_settings['wave_details']=dict(self.wave_details)
            self.persist()
            refresh = getattr(self, '_refresh_propagation', None)
            if refresh:
                refresh()
            self.body_result.set(f'有効 {len(names) if self.body_enabled.get() else 0}/{len(names)}件：'+('透過/吸収/反射 '+ '/'.join(self.common_rates.values())+'%' if self.body_enabled.get() else 'グループOFF'))
        except (ValueError,TypeError,OSError,OverflowError): self.body_result.set('設定または保存を確認してください')


LEGACY_STATES = (
    'em_material_world_catalog_materials_v3.json',
    'em_material_world_catalog_search_v2.json',
    'em_material_world_catalog.json',
    'em_material_three_override.json',
    'em_material_six_mixed_rates.json',
    'em_material_four_mixed_rates.json',
    'em_material_three_mixed_rates.json',
    'em_material_three_independent_groups.json',
    'em_single_material_fixed_bands.json',
    'em_single_material_waiting.json',
    'em_harmonic_trial_basic34_waiting.json',
    'em_harmonic_trial_waiting.json',
    'em_dual_group_waiting.json',
)

def clean_legacy_data(path):
    # Never remove the source until all three panels have been persisted.
    body = json.loads(path.read_text(encoding='utf-8'))['body_settings']
    if body.get('model') != 'g5_g7' or len(body['material_groups']) != 3:
        raise ValueError('移行後の設定を確認できません')
    obsolete = [*LEGACY_STATES, 'em_uv_3hz_waiting.json','em_all_3hz_waiting.json',
                'auto_catalog_preferences.json', 'auto_catalog.sqlite3',
                'auto_catalog.sqlite3-shm','auto_catalog.sqlite3-wal','auto_catalog.sqlite3-journal']
    obsolete.extend(f'wave_details_g{i}.json' for i in range(1,5))
    for name in obsolete:
        (path.parent/name).unlink(missing_ok=True)
        if name.endswith('.json'):
            (path.parent/Path(name).with_suffix('.tmp')).unlink(missing_ok=True)


class DualApp(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title(f'XWAV v{APP_VERSION}｜周波数登録 試験版（仮想）')
        screen_width = self.winfo_screenwidth()
        width = min(screen_width, max(800, screen_width//2-20))
        self.geometry(f'{width}x{max(500,self.winfo_screenheight()-100)}+{max(0, screen_width-width)}+0')
        self.minsize(min(800, screen_width), 500)
        self.groups=[]
        self.path=DATA / 'em_material_g5_g7.json'
        source=next((DATA / name for name in (self.path.name,*LEGACY_STATES) if (DATA / name).exists()),None)
        if source:
            try:
                data=json.loads(source.read_text(encoding='utf-8'))
                if not isinstance(data.get('groups'),list):
                    raise ValueError('設定の形式が不正です')
            except (ValueError,AttributeError,OSError) as exc:
                messagebox.showerror('設定の読み込み失敗',f'{source}\n{exc}\n旧データは削除していません。',parent=self)
                raise
        else:
            data={'groups':[load_state()]}
        self.sound_modes_saved = data.get("sound_modes", [])
        self.sound_mode_vars = {}
        self.body_settings = dict(data.get('body_settings', {}))
        if self.body_settings.get('model') != 'g5_g7' and not self.body_settings.get('world_catalog_v2'): self.body_settings = {}
        self.band_memos = dict(data.get('band_memos', {}))
        states=data['groups']
        states=states[:1] or [{'version':1,'active':[],'band_signs':{}}]
        old_ultrasound = ["音波：超音波（20kHz超〜1MHz未満）","音波：高周波超音波（1MHz〜1GHz未満）","音波：極超音波（1GHz〜1THz未満）","音波：テラヘルツ音響波（1〜10THz）","音波：高周波フォノン（THz帯・仮想）","音波：極超音波（1GHz以上）"]
        new_ultrasound = '音波：超音波（20kHz超・上限なし）'
        merged = promote_bands(states[0].get('active', ()), states[0].get('band_signs', {}),
                               dict.fromkeys(old_ultrasound, new_ultrasound))
        states[0].update(active=list(merged), band_signs=merged)
        notes=[v for k,v in self.band_memos.items() if v and any(n in k for n in old_ultrasound)]
        if notes: self.band_memos.setdefault(self.memo_key(SOUND_BANDS[-1]),' / '.join(dict.fromkeys(notes)))
        tabs=ttk.Notebook(self); tabs.pack(fill='both',expand=True,padx=3,pady=3)
        frequency_tab=ttk.Frame(tabs); body_tab=ttk.Frame(tabs,padding=8)
        tabs.add(frequency_tab, text='周波数・波形設定')
        tabs.add(body_tab, text='透過設定')
        top=ttk.Frame(frequency_tab,padding=3); top.pack(fill='x')
        ttk.Label(top, text='BIT指数：0（固定）').pack(anchor='w')
        self.resonance_controls = ttk.Frame(top)
        self.resonance_controls.pack(anchor='w')
        self.resonance_summary = tk.StringVar()
        ttk.Label(self.resonance_controls, textvariable=self.resonance_summary).pack(side='right')
        main=ttk.Panedwindow(frequency_tab,orient='horizontal'); main.pack(fill='both',expand=True)
        shared=ttk.Frame(main,padding=2); main.add(shared,weight=2)
        side=ttk.Frame(main,padding=2); main.add(side,weight=3)
        detail=ttk.Frame(side); self.detail=detail
        detail.pack(fill='both',expand=True)
        panels=ttk.Frame(detail); panels.pack(fill='both',expand=True)
        for i,state in enumerate(states[:1],1):
            panel=App(panels,i,state,self); self.groups.append(panel); panel.grid(row=0,column=i-1,sticky='nsew'); panels.columnconfigure(i-1,weight=1,uniform='groups')
        panels.rowconfigure(0,weight=1)
        bar=ttk.Frame(shared); bar.pack(fill='x',pady=(0,4))
        for g in self.groups:
            ttk.Button(bar,text='全登録',command=lambda g=g:g.register_group(None)).pack(side='left',padx=3)
            ttk.Button(bar,text='全解除',command=g.clear_all).pack(side='left',padx=3)
        sign_bar = ttk.Frame(shared)
        sign_bar.pack(fill='x', pady=(0, 4))
        for sign, label in ((1, '正'), (-1, '負')):
            for checked, action in ((True, '全登録'), (False, '全解除')):
                ttk.Button(sign_bar, text=f'{label}：{action}',
                           command=lambda s=sign, c=checked: self.groups[0].set_all_for_sign(s, c)).pack(side='left', padx=3)
        self.summary_var=tk.StringVar(); ttk.Label(shared,textvariable=self.summary_var).pack(anchor='w',pady=1)
        ttk.Label(shared,text='↑↓ 移動 / Space・1 正 / 2 負').pack(anchor='w')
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
        try:
            clean_legacy_data(self.path)
        except (OSError,KeyError,ValueError) as exc:
            messagebox.showwarning('旧データの整理未完了',str(exc),parent=self)

    def build_body_panel(self, parent):
        old=self.body_settings
        saved=[]
        catalogs=[]
        catalogs.append({'水': ['水分子（H₂O）']})
        catalogs.append({'実用金属': ['鉄原子（Fe）', 'アルミニウム原子（Al）', '銅原子（Cu）', '亜鉛原子（Zn）', 'チタン原子（Ti）', 'ニッケル原子（Ni）', 'クロム原子（Cr）', 'コバルト原子（Co）', 'マンガン原子（Mn）', 'スズ原子（Sn）', '鉛原子（Pb）', 'マグネシウム原子（Mg）'], '貴金属': ['金原子（Au）', '銀原子（Ag）', '白金原子（Pt）', 'パラジウム原子（Pd）', 'ロジウム原子（Rh）', 'イリジウム原子（Ir）', 'ルテニウム原子（Ru）', 'オスミウム原子（Os）'], 'その他の金属': ['リチウム原子（Li）', 'ナトリウム原子（Na）', 'カリウム原子（K）', 'カルシウム原子（Ca）', 'タングステン原子（W）', 'モリブデン原子（Mo）', 'バナジウム原子（V）', '水銀原子（Hg）', 'ビスマス原子（Bi）', 'ガリウム原子（Ga）'], '電子・産業用金属': ['インジウム原子（In）', 'タンタル原子（Ta）', 'ニオブ原子（Nb）', 'ジルコニウム原子（Zr）', 'ハフニウム原子（Hf）'], '希土類金属': ['ネオジム原子（Nd）', 'ランタン原子（La）', 'セリウム原子（Ce）', 'イットリウム原子（Y）', 'ジスプロシウム原子（Dy）']})
        catalogs.append({'主要成分': ['窒素分子（N₂）', '酸素分子（O₂）', 'アルゴン原子（Ar）', '二酸化炭素分子（CO₂）'], '微量の希ガス': ['ネオン原子（Ne）', 'ヘリウム原子（He）', 'クリプトン原子（Kr）', 'キセノン原子（Xe）'], 'その他の微量成分': ['メタン分子（CH₄）', '水素分子（H₂）', 'オゾン分子（O₃）', '一酸化二窒素分子（N₂O）']})
        prior=old.get('material_groups',[])
        if old.get('model') != 'g5_g7':
            prior=prior[4:7]
        for i,catalog in enumerate(catalogs):
            names=[n for items in catalog.values() for n in items]
            mapping={n:f for f,items in catalog.items() for n in items}
            prev=prior[i] if i<len(prior) else {}
            for n in prev.get('materials', []):
                if n not in mapping:
                    names.append(n); mapping[n]=prev.get('folder_map', {}).get(n, '未分類')
            mapping.update({n:f for n,f in prev.get('folder_map', {}).items() if n in mapping and isinstance(f,str) and f})
            aliases={a:b for a,b in prev.get('merge_aliases',{}).items() if a!=b and b in mapping}
            names=[n for n in names if n not in aliases]
            mapping={n:f for n,f in mapping.items() if n not in aliases}
            folder_aliases=dict(prev.get("folder_aliases",{}))
            mapping={n:folder_aliases.get(f,f) for n,f in mapping.items()}
            catalog=dict.fromkeys(mapping.values())
            rates=prev.get('common_rates',{'transmission':'100','absorption':'0','reflection':'0'})
            saved.append(dict(enabled=bool(prev.get('enabled',True)),disabled_materials=prev.get('disabled_materials',[]),materials=names,registration_order=names,folders=list(catalog),folder_map=mapping,closed_folders=list(dict.fromkeys(prev.get('closed_folders',list(catalog))+[f for f in catalog if f not in prev.get('folders',[])])),organ_expansion_v1=True,common_rates=rates,layers=[],merge_aliases=aliases,folder_aliases=folder_aliases))
            saved[-1]['wave_details']=prev.get('wave_details',{})
        self.material_group_states=saved
        self.material_panels=[]
        self._body_job=None
        panes = ttk.Panedwindow(parent, orient='vertical')
        panes.pack(fill='both', expand=True)
        settings = ttk.LabelFrame(panes, text='空間伝搬・波の詳細設定', padding=3)
        panes.add(settings, weight=3)
        view = tk.Canvas(settings, height=285, highlightthickness=0, background=self.cget('background'))
        scrollbar = ttk.Scrollbar(settings, orient='vertical', command=view.yview)
        scrollbar.pack(side='right', fill='y')
        view.pack(side='left', fill='both', expand=True)
        view.configure(yscrollcommand=scrollbar.set)
        forms = ttk.Frame(view)
        forms_id = view.create_window((0, 0), window=forms, anchor='nw')
        forms.bind('<Configure>', lambda event: view.configure(scrollregion=view.bbox(forms_id)))
        view.bind('<Configure>', lambda event: view.itemconfigure(forms_id, width=event.width))
        def reveal_settings(event):
            widget = event.widget
            if not str(widget).startswith(str(forms) + '.') or not widget.winfo_ismapped():
                return
            top = widget.winfo_rooty() - forms.winfo_rooty()
            current = view.canvasy(0)
            if top < current or top + widget.winfo_height() > current + view.winfo_height():
                view.yview_moveto(max(0, top - 4) / max(1, forms.winfo_height()))
        self.bind('<FocusIn>', reveal_settings, add='+')
        def scroll_settings(event):
            if event.widget is view or str(event.widget).startswith(str(forms) + '.'):
                view.yview_scroll(-int(event.delta / 120), 'units')
                return 'break'
        self.bind('<MouseWheel>', scroll_settings, add='+')

        materials = ttk.Frame(panes)
        panes.add(materials, weight=2)
        searchbar = ttk.Frame(materials)
        ttk.Label(searchbar, text='全グループを検索').pack(side='left', padx=(0, 4))
        self.material_search = tk.StringVar()
        ttk.Entry(searchbar, textvariable=self.material_search, width=16).pack(side='left', fill='x', expand=True)
        ttk.Button(searchbar, text='クリア', command=lambda: self.material_search.set('')).pack(side='left', padx=(4, 0))
        self.material_search.trace_add('write', self.material_search_changed)
        searchbar.pack(fill='x', pady=(4, 2))
        grid = ttk.Frame(materials)
        grid.pack(fill='both', expand=True)
        grid.rowconfigure(0, weight=1)
        for i, label in enumerate(MATERIAL_GROUP_LABELS):
            grid.columnconfigure(i, weight=1, uniform='groups')
            forms.columnconfigure(i, weight=1, uniform='groups')
            box = ttk.LabelFrame(grid, text=label, padding=3)
            box.grid(row=0, column=i, sticky='nsew', padx=1)
            panel = MaterialGroupPanel(box, self, i, saved[i])
            self.material_panels.append(panel)
            panel.pack(fill='both', expand=True)
            controls = ttk.LabelFrame(forms, text=label, padding=3)
            controls.grid(row=0, column=i, sticky='nsew', padx=1)
            panel.build_propagation_controls(controls)

    def material_search_changed(self, *_):
        job=getattr(self,"_material_search_job",None)
        if job is not None: self.after_cancel(job)
        self._material_search_job=self.after(300,self._run_material_search)

    def _run_material_search(self):
        self._material_search_job=None
        query=self.material_search.get().strip()
        for panel in self.material_panels: panel.filter_materials(query)

    def transfer_material(self,source,name,target,var):
        if source==target: return
        src,dst=self.material_panels[source],self.material_panels[target]
        if name in dst.material_names:
            if not messagebox.askyesno('移動',f'G{target+5}に同名の物質があります。移動元の設定で上書きしますか？',parent=self):
                var.set(f'G{source+5}'); return
        ss,ds=src.material_snapshot(),dst.material_snapshot()
        ds[name]=ss.pop(name)
        ds[name]['rates']=dict(dst.common_rates)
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

    def make_shared_table(self,master,parent):
        frame=ttk.Frame(master); frame.pack(fill='both',expand=True)
        cols=('g1','negative','name','memo') if parent else ('g1','negative','group','name','start','end')
        t=ttk.Treeview(frame,columns=cols,show='headings',height=8,selectmode='browse')
        labels={'g1':'正 / 0','negative':'負','name':'元の帯域' if parent else '帯域','count':'分割数','group':'分類','start':'開始 Hz','end':'終了未満 Hz','memo':'メモ（F2）'}
        for c in cols:
            t.heading(c,text=labels[c]); t.column(c,width=48 if c in ('g1','negative','g2','g3','count','group') else (105 if parent else 120),minwidth=35,stretch=c in ('name','start','end','memo'),anchor='center' if c in ('g1','negative','g2','g3','count') else 'w')
        y=ttk.Scrollbar(frame,orient='vertical',command=t.yview); y.pack(side='right',fill='y')
        t.pack(side='left',fill='both',expand=True); t.configure(yscrollcommand=y.set)
        for mask,color in ((0,'#EEEEEE'),(1,'#BBD9FF')):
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
        t.bind('<Key-2>',lambda e:self.shared_key(e,parent,0,-1))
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
            if t.identify_column(event.x) != '#4': return
            iid=t.identify_row(event.y)
        else:
            iid=t.focus()
        if not iid or not t.exists(iid): return 'break'
        from tkinter import simpledialog
        key=self.memo_key(BANDS[int(iid)])
        value=simpledialog.askstring('帯域メモ',BANDS[int(iid)][1]+' のメモ（空欄で削除）',initialvalue=self.band_memos.get(key,''),parent=self)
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
        name = t.set(selected[0], 'name') if selected else BANDS[1][1]
        for tree in (t,self.shared_sound,self.shared_other): tree.delete(*tree.get_children())
        selected_iid = None
        for i,b in enumerate(BANDS):
            tree=self.shared_sound if b[0]=='音波' else self.shared_other if b[0] in ('力学波','重力波','物質波','プラズマ波','スピン波','熱波','反応・興奮波') else t
            tree.insert('', 'end',iid=str(i),values=('','',b[1],self.band_memos.get(self.memo_key(b),'')))
            if b[1] == name: selected_iid = str(i)
        self.refresh_shared()
        t.yview_moveto(y)
        if selected_iid is not None:
            tree=self.shared_sound if self.shared_sound.exists(selected_iid) else self.shared_other if self.shared_other.exists(selected_iid) else t
            tree.selection_set(selected_iid)
            tree.focus(selected_iid)
            tree.see(selected_iid)

    def refresh_shared(self):
        if getattr(self,'_syncing',False) or not hasattr(self,'shared_parent') or len(self.groups)!=1: return
        self.summary_var.set(f'登録 {len(self.groups[0].active):,} / {len(BANDS):,}')
        g = self.groups[0]
        for tree in (self.shared_parent,self.shared_sound,self.shared_other,):
            for iid in tree.get_children():
                name = BANDS[int(iid)][1]
                self.update_band_checks(tree, iid, name)
    def update_band_checks(self, tree, iid, name):
        signs = self.groups[0].signs(name)
        tree.set(iid, 'g1', '☑' if 1 in signs else '☐')
        tree.set(iid, 'negative', '—' if name == STATIC_BAND else '☑' if -1 in signs else '☐')
        tree.item(iid, tags=(f'reg_{int(bool(signs))}',))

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
        if col in ('#1', '#2') or (parent and col=='#3'):
            t._band_press=(iid,col)
        return 'break'

    def shared_release(self,event,parent):
        t=event.widget
        pressed=getattr(t,'_band_press',None); t._band_press=None
        if not pressed: return
        iid,col=pressed
        if t.identify_region(event.x,event.y)=='cell' and t.identify_row(event.y)==iid and t.identify_column(event.x)==col and t.exists(iid):
            t.selection_set(iid); t.focus(iid); t.focus_set()
            self.toggle_shared(parent, iid, 0, -1 if col == '#2' else 1)
        return 'break'

    def shared_key(self,event,parent,group,sign=1):
        t=event.widget
        selected=t.selection()
        iid=selected[0] if selected else t.focus()
        if not iid or not t.exists(iid):
            rows=t.get_children()
            if not rows: return 'break'
            iid=rows[0]
        t.selection_set(iid); t.focus(iid); t.see(iid)
        self.toggle_shared(parent,iid,group,sign)
        return 'break'

    def shared_move(self,event,parent,delta):
        t=event.widget; rows=t.get_children()
        if not rows: return 'break'
        selected=t.selection(); iid=selected[0] if selected else t.focus()
        pos=rows.index(iid) if iid in rows else (-1 if delta>0 else len(rows))
        iid=rows[max(0,min(len(rows)-1,pos+delta))]
        t.selection_set(iid); t.focus(iid); t.see(iid)
        return 'break'

    def toggle_shared(self, parent, iid, group, sign):
        g = self.groups[group]
        name = BANDS[int(iid)][1]
        if sign == -1 and name == STATIC_BAND:
            return
        signs = set(g.signs(name))
        g.set_signs(name, signs ^ {sign})
        try:
            g.save()
        except (ValueError, OSError) as exc:
            g.reset_page()
            g.status.set(f"帯域は変更済み・保存エラー: {exc}")
            return
        g.reset_page()

    def persist(self):
        if len(self.groups)!=1 or self.body_settings.get("model")!="g5_g7": return
        self.refresh_linked_rates()
        DATA.mkdir(parents=True,exist_ok=True)
        tmp=self.path.with_suffix('.tmp')
        serialized=json.dumps({'groups':[g.state_data for g in self.groups],'band_memos':self.band_memos,'body_settings':self.body_settings,'continuous':True,'sound_modes':[name for name,var in self.sound_mode_vars.items() if var.get()]},ensure_ascii=False,separators=(',',':'))
        if getattr(self,'_last_saved_serialized',None)==serialized and self.path.exists(): return
        tmp.write_text(serialized,encoding='utf-8')
        os.replace(tmp,self.path)
        self._last_saved_serialized=serialized

    def close(self):
        for panel in self.material_panels:
            flush = getattr(panel, '_flush_propagation', None)
            if flush:
                flush()
            if panel._body_job is not None:
                panel.after_cancel(panel._body_job); panel.apply_body()
        try:
            for g in self.groups:
                if g._settings_save_job is not None:
                    g.after_cancel(g._settings_save_job); g._settings_save_job=None
                g.save()
        except (OSError,ValueError) as exc:
            messagebox.showerror('保存エラー',str(exc),parent=self); return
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


def open_xwav_browser():
    import subprocess
    import webbrowser
    import winreg

    url = 'https://hnashisei-droid.github.io/xwav/'
    key_path = r'SOFTWARE\Microsoft\Windows\CurrentVersion\App Paths\chrome.exe'
    candidates = []
    for hive in (winreg.HKEY_CURRENT_USER, winreg.HKEY_LOCAL_MACHINE):
        for view in (0, winreg.KEY_WOW64_64KEY, winreg.KEY_WOW64_32KEY):
            try:
                with winreg.OpenKey(hive, key_path, 0, winreg.KEY_READ | view) as key:
                    value, _ = winreg.QueryValueEx(key, '')
            except OSError:
                continue
            if isinstance(value, str) and value.strip():
                candidates.append(Path(os.path.expandvars(value.strip().strip('"'))))
    for variable in ('LOCALAPPDATA', 'PROGRAMFILES', 'PROGRAMFILES(X86)'):
        directory = os.environ.get(variable)
        if directory:
            candidates.append(Path(directory) / 'Google' / 'Chrome' / 'Application' / 'chrome.exe')
    for path in dict.fromkeys(candidates):
        if path.is_absolute() and path.is_file():
            try:
                subprocess.Popen([str(path), url])
                return True
            except OSError:
                continue
    return webbrowser.open(url)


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
        footer = ttk.Frame(self, padding=4)
        footer.pack(fill='x', before=self.winfo_children()[0])
        ttk.Button(footer, text='今すぐ同期', command=self.cloud_sync_now).pack(side='left', padx=(0, 4))
        ttk.Button(footer, text='クラウド設定', command=self.open_cloud_settings).pack(side='left')
        ttk.Label(footer, textvariable=self.cloud_status, width=24).pack(side='left', fill='x', expand=True, padx=4)
        ttk.Button(footer, text='更新確認', command=lambda: self.update_check(True)).pack(side='right')
        ttk.Label(footer, text=f'v{APP_VERSION}').pack(side='right', padx=4)
        self.after(300,self.cloud_check)
        self.after(800,self.cloud_auto_login)
        self.after(5000,lambda:self.update_check(False))

    def open_cloud_settings(self):
        current = getattr(self, '_cloud_settings_window', None)
        if current is not None and current.winfo_exists():
            current.lift()
            return
        win = tk.Toplevel(self)
        self._cloud_settings_window = win
        win.title('クラウド同期')
        win.transient(self)
        form = ttk.Frame(win, padding=10)
        form.pack(fill='both', expand=True)
        ttk.Label(form, text='メール').grid(row=0, column=0, sticky='w')
        ttk.Entry(form, textvariable=self.cloud_email, width=26).grid(row=0, column=1, sticky='ew')
        ttk.Label(form, text='パスワード').grid(row=1, column=0, sticky='w')
        password = ttk.Entry(form, textvariable=self.cloud_password, show='*', width=26)
        password.grid(row=1, column=1, sticky='ew')
        password.bind('<Return>', lambda event: self.cloud_login())
        ttk.Checkbutton(form, text='自動ログイン', variable=self.cloud_remember,
                        command=self.cloud_remember_changed).grid(row=2, columnspan=2, sticky='w')
        ttk.Label(form, textvariable=self.cloud_status, wraplength=310).grid(row=3, columnspan=2, sticky='w')
        actions = ttk.Frame(form)
        actions.grid(row=4, columnspan=2, sticky='w', pady=(6, 0))
        ttk.Button(actions, text='ログイン', command=self.cloud_login).pack(side='left', padx=(0, 4))
        ttk.Button(actions, text='ログアウト', command=self.cloud_logout).pack(side='left')
        ttk.Button(actions, text='ブラウザ版', command=open_xwav_browser).pack(side='left', padx=4)

    def update_check(self,manual=False,remote=False):
        import threading, queue
        if getattr(self,'update_running',False):
            if remote: self.update_remote_pending=True
            if manual: self.update_manual_pending=True
            return
        self.update_running=True
        q=queue.Queue()
        def worker():
            import urllib.request, hashlib, time
            try:
                bases=['https://raw.githubusercontent.com/hnashisei-droid/xwav/main/','https://hnashisei-droid.github.io/xwav/']
                def fresh(base,name,timeout):
                    req=urllib.request.Request(base+name+('&' if '?' in name else '?')+'t='+str(time.time_ns()),headers={'Cache-Control':'no-cache, no-store','Pragma':'no-cache','User-Agent':'XWAV-Updater','Accept':'application/vnd.github.raw+json' if '/contents/' in base else 'application/json' if 'api.github.com' in base else '*/*'})
                    return urllib.request.urlopen(req,timeout=timeout)
                def manifest(base):
                    with fresh(base,'windows-version.json?ref=main' if '/contents/' in base else 'windows-version.json',15) as r: m=json.loads(r.read(16384))
                    if type(m['version']) is not int or m['file']!='XWAV_Windows.pyw' or not __import__('re').fullmatch('[a-f0-9]{64}',m['sha256']): raise ValueError('更新情報不正')
                    return m
                sources=['https://api.github.com/repos/hnashisei-droid/xwav/contents/']+bases
                errors=[]
                def read_manifests():
                    results=queue.Queue()
                    def read(base):
                        try: results.put((manifest(base),base,None))
                        except Exception as exc: results.put((None,base,str(exc)))
                    for base in sources:
                        threading.Thread(target=read,args=(base,),daemon=True).start()
                    deadline=time.monotonic()+10
                    found=[]
                    for _ in sources:
                        try: item,base,error=results.get(timeout=max(0,deadline-time.monotonic()))
                        except queue.Empty: break
                        if item: found.append((item,base))
                        else: errors.append(error)
                    return found
                for attempt in range(3):
                    try:
                        candidates=read_manifests()
                        if not candidates: raise ValueError('配信情報取得失敗')
                        m,source=max(candidates,key=lambda x:x[0]['version'])
                        base=source if source in bases else bases[0]
                        if m['version']<=APP_VERSION:
                            if not any(b in sources[:2] for _,b in candidates): raise ValueError('最新版確認不可')
                            q.put(('none',m['version'])); return
                        pinned=[]
                        try:
                            api='https://api.github.com/repos/hnashisei-droid/xwav/'
                            with fresh(api,'git/ref/heads/main',8) as response: commit=json.loads(response.read(65536))['object']['sha']
                            if not __import__('re').fullmatch('[a-f0-9]{40}',commit): raise ValueError('固定配信情報不正')
                            fixed='https://raw.githubusercontent.com/hnashisei-droid/xwav/'+commit+'/'
                            if manifest(fixed)!=m: raise ValueError('固定配信情報更新中')
                            pinned.append(fixed)
                        except Exception as exc: errors.append(str(exc))
                        for url in dict.fromkeys(pinned+[base]+bases):
                            try:
                                with fresh(url,m['file']+'?v='+str(m['version'])+'&sha='+m['sha256'],30) as r: data=r.read(10000001)
                                if len(data)>10000000 or hashlib.sha256(data).hexdigest()!=m['sha256']: raise ValueError('更新ファイル検証失敗')
                                if not __import__('re').search(rb'^APP_VERSION\s*=\s*'+str(m['version']).encode()+rb'\s*$',data,__import__('re').M): raise ValueError('バージョン不一致')
                                compile(data,m['file'],'exec')
                                checks=[item for item,_ in read_manifests()]
                                if not checks: raise ValueError('配信情報再確認不可')
                                latest=max(checks,key=lambda x:x['version'])
                                if latest!=m: raise ValueError('配信更新中')
                                q.put(('ok',(m,data))); return
                            except Exception as exc: errors.append(str(exc))
                    except Exception as exc: errors.append(str(exc))
                    if attempt<2: time.sleep(2*(attempt+1))
                raise ValueError(' / '.join(errors[-6:]))
            except Exception as exc: q.put(('error',str(exc)))
        def poll():
            nonlocal remote, manual
            try: kind,value=q.get_nowait()
            except queue.Empty: self.after(200,poll); return
            remote = remote or getattr(self,'update_remote_pending',False)
            manual = manual or getattr(self,'update_manual_pending',False)
            self.update_remote_pending=self.update_manual_pending=False
            self.update_running=False
            if kind!='ok':
                if remote:
                    self.remote_result={'state':'current' if kind=='none' else 'error','targetVersion':value if kind=='none' else APP_VERSION,'detail':'' if kind=='none' else str(value)[:240]}
                    self.cloud_status.set('遠隔更新：最新版' if kind=='none' else '遠隔更新失敗')
                if manual: messagebox.showinfo('更新確認',f'現在 v{APP_VERSION} / 配信 v{value}：最新版です' if kind=='none' else '更新確認不可: '+value,parent=self)
                return
            m,data=value
            if remote: self.cloud_status.set('更新ファイル検証済み')
            if not remote and not messagebox.askyesno('XWAV更新',f"現在 v{APP_VERSION} / 配信 v{m['version']} へ更新してアプリを再起動しますか？旧版はバックアップします。",parent=self): return
            import shutil
            target=Path(__file__).resolve(); tmp=target.with_suffix('.update.tmp'); backup=target.with_suffix('.pyw.bak')
            try:
                tmp.write_bytes(data); shutil.copy2(target,backup); os.replace(tmp,target)
                if remote: self.remote_result={'state':'installing','targetVersion':m['version'],'detail':''}
                self.restart_after_update(remote)

            except Exception as exc:
                if remote:
                    self.remote_result={'state':'error','targetVersion':APP_VERSION,'detail':str(exc)[:240]}
                    self.cloud_status.set('遠隔更新失敗: '+str(exc))
                else: messagebox.showerror('更新失敗',str(exc),parent=self)
        threading.Thread(target=worker,daemon=True).start(); self.after(200,poll)


    def restart_after_update(self,remote=False):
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
            if remote:
                self.remote_result={'state':'error','targetVersion':APP_VERSION,'detail':'更新済み。PCでXWAVを再起動してください。'+str(exc)[:120]}
                self.cloud_status.set('手動で再起動してください')
            messagebox.showerror('再起動エラー','更新済みです。XWAVを手動で再起動してください。\n'+str(exc),parent=self)
            return
        if self.cloud_stop: self.cloud_stop.set()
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

    def cloud_sync_now(self):
        if self.cloud_stop is None or self.cloud_stop.is_set():
            self.open_cloud_settings()
            return
        self.cloud_check(schedule=False)
        self.cloud_status.set('同期確認中…')
        self.cloud_wake.set()

    def cloud_start(self,email,password,refresh_token=None):
        import threading
        if self.cloud_stop: self.cloud_stop.set()
        self.cloud_password.set(''); self.cloud_status.set('接続中…')
        stop=threading.Event(); self.cloud_stop=stop
        self.cloud_wake = threading.Event()
        import queue
        self.cloud_out=queue.Queue(maxsize=1); self.cloud_ready=False; self.cloud_baseline=None
        threading.Thread(target=self.cloud_worker,args=(email,password,stop,self.cloud_wake,self.cloud_out,refresh_token),daemon=True).start()

    def cloud_worker(self,email,password,stop,wake,out,refresh_token=None):
        import urllib.request, urllib.parse, urllib.error, time
        api='AIzaSyDBXgzBUuGZeAuNPUOWe9iktIzda79ghsA'
        def request(url,data=None,form=False,method=None):
            body=None if data is None else (urllib.parse.urlencode(data).encode() if form else json.dumps(data).encode())
            headers={'Content-Type':'application/x-www-form-urlencoded' if form else 'application/json'}
            try:
                for attempt in range(4):
                    try:
                        with urllib.request.urlopen(urllib.request.Request(url,data=body,headers=headers,method=method),timeout=15) as response: return json.load(response)
                    except urllib.error.HTTPError: raise
                    except (urllib.error.URLError, TimeoutError, OSError) as exc:
                        if attempt==3: raise RuntimeError('通信失敗: '+str(getattr(exc,'reason',exc))[:160]) from None
                        self.cloud_queue.put((stop,'status','通信再試行中…'))
                        if stop.wait(2**attempt): raise RuntimeError('接続中止')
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
            last=None; remote_seen=None; heartbeat=0; manual_check=False
            self.cloud_queue.put((stop,'status','ログイン済み・同期確認中'))
            while not stop.is_set():
                if time.monotonic()>=expiry:
                    a=request('https://securetoken.googleapis.com/v1/token?key='+api,dict(grant_type='refresh_token',refresh_token=refresh),True); token=a['id_token']; refresh=a['refresh_token']; expiry=time.monotonic()+int(a['expires_in'])-120
                    self.cloud_queue.put((stop,'token',refresh))
                url='https://xwav-553ad-default-rtdb.asia-southeast1.firebasedatabase.app/users/'+urllib.parse.quote(uid,safe='')+'/settings.json?'+urllib.parse.urlencode({'auth':token})
                v=request(url)
                changed = v != last or last is None
                pending = None
                if changed:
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
                if manual_check and not changed and pending is None:
                    self.cloud_queue.put((stop,'status','同期済み'))
                try:
                    remote_url=url.replace('/settings.json?', '/remoteUpdate.json?')
                    now=int(time.time()*1000)
                    if now-heartbeat>=15000:
                        request(remote_url,{'pcVersion':APP_VERSION,'heartbeat':now},method='PATCH'); heartbeat=now
                    cmd=request(remote_url)
                    result=getattr(self,'remote_result',None)
                    if result and remote_seen and isinstance(cmd,dict) and cmd.get('requestId')==remote_seen:
                        request(remote_url,dict(result,resultId=remote_seen),method='PATCH')
                        if getattr(self,'remote_result',None) is result: self.remote_result=None
                    if isinstance(cmd,dict) and isinstance(cmd.get('requestId'),str) and type(cmd.get('requestedAt')) is int and 0<=now-cmd['requestedAt']<=60000 and cmd['requestId']!=cmd.get('ackId') and cmd['requestId']!=remote_seen:
                        remote_seen=cmd['requestId']
                        self.remote_result=None
                        request(remote_url,{'ackId':remote_seen,'ackAt':now,'state':'checking','resultId':remote_seen,'startVersion':APP_VERSION,'targetVersion':None,'detail':''},method='PATCH')
                        self.cloud_queue.put((stop,'remote_update',None))
                except Exception: pass  # Remote control must not interrupt normal sync.
                if wake.wait(3):
                    wake.clear()
                    self.cloud_queue.put((stop,'status','同期確認中…'))
                    manual_check = True
                else:
                    manual_check = False
        except Exception as exc:
            self.cloud_queue.put((stop,'error',str(exc) if isinstance(exc,RuntimeError) else type(exc).__name__+' '+str(getattr(exc,'reason',exc))[:160]))

    def cloud_check(self, schedule=True):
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
                if kind=='error': self.cloud_ready=False; self.cloud_status.set('接続エラー: '+v[:120]); continue
                if kind=='sent': self.cloud_status.set('送信済み'); continue
                if kind=='remote_update':
                    self.cloud_status.set('遠隔更新確認中'); self.update_check(remote=True); continue
                try:
                    if v is not None: self.cloud_apply(v)
                    legacy = v is not None and json.loads(v['frequency']).get('material_layout') != 'g5-g7'
                    self.cloud_baseline = None if legacy else self.cloud_snapshot()
                    self.cloud_ready = v is not None
                    self.cloud_status.set('双方向同期ON' if self.cloud_ready else 'ブラウザ版でログインしてください')
                except Exception as exc:
                    self.cloud_ready = False
                    self.cloud_status.set('同期設定エラー：' + str(exc))
        except queue.Empty: pass
        if self.cloud_ready and self.cloud_stop and not self.cloud_stop.is_set():
            try:
                current=self.cloud_snapshot()
                if current!=self.cloud_baseline:
                    try: self.cloud_out.get_nowait()
                    except queue.Empty: pass
                    self.cloud_out.put_nowait(current); self.cloud_baseline=current
            except Exception: self.cloud_status.set('設定確認エラー')
        if schedule:
            self.after(300,self.cloud_check)

    def linked_material_rates(self, band=None):
        # Frequency-independent symbolic model shared by every registered band.
        return [dict(p.common_rates) if p.body_enabled.get() else dict.fromkeys(('transmission','absorption','reflection'),'0') for p in self.material_panels]

    def refresh_linked_rates(self):
        if not hasattr(self,'linked_rates_label'): return
        rates=self.linked_material_rates()
        self.linked_rates_label.set('電磁波・音波 共通（仮想） T/A/R%：'+' / '.join(f"G{i+5}: {r['transmission']}/{r['absorption']}/{r['reflection']}" for i,r in enumerate(rates)))

    def cloud_snapshot(self):
        g = self.groups[0]
        f = dict(bit=FIXED_BIT_INDEX, bands=[b[1] for b in BANDS if b[1] in g.active],
                 basic_waves=[SINE_WAVE], waves=[SINE_WAVE], composite=[], modes=[n for n,v in self.sound_mode_vars.items() if v.get()],
                 continuous=True, harmonics=dict(g.harmonics), resonance=g.resonance_settings())
        propagation = [panel.wave_details['propagation'] for panel in self.material_panels]
        f['material_layout'] = 'g5-g7'
        f['wave_details'] = [
            p.cloud_wave_row(p.wave_details) if getattr(p, 'wave_saved', False) else None
            for p in self.material_panels
        ]
        f['band_signs'] = {name: SIGN_MODE[g.signs(name)] for name in f['bands'] if name != STATIC_BAND}
        def num(x):
            v=float(x); return int(v) if v.is_integer() else v
        rates=[[num(p[k]) for k in ('transmission','absorption','reflection')] for p in self.linked_material_rates()]
        # The legacy rate field requires four rows. Never send retired settings.
        f['additional_groups'] = {'rates': rates, 'propagation': propagation}
        return dict(frequency=json.dumps(f,ensure_ascii=False,separators=(',',':')),rates=json.dumps([[0,0,0]]*4,separators=(',',':')))

    def cloud_apply(self,v):
        f=json.loads(v['frequency']); rates=json.loads(v['rates'])
        old_ultrasound = ["音波：超音波（20kHz超〜1MHz未満）","音波：高周波超音波（1MHz〜1GHz未満）","音波：極超音波（1GHz〜1THz未満）","音波：テラヘルツ音響波（1〜10THz）","音波：高周波フォノン（THz帯・仮想）","音波：極超音波（1GHz以上）"]
        aliases = dict.fromkeys(old_ultrasound, '音波：超音波（20kHz超・上限なし）')
        bands = promote_bands(f['bands'], f.get('band_signs') or {}, aliases)
        if not bands.keys() <= BAND_NAMES:
            raise ValueError('未対応の帯域があります')
        harmonics = normalize_harmonics(f['harmonics']) if 'harmonics' in f else None
        modes = set(f.get('modes', ()))
        if not isinstance(rates, list) or not 3 <= len(rates) <= 7:
            raise ValueError('グループ数が不正です')
        extra = f.get('additional_groups', {})
        if not isinstance(extra, dict) or any(
            not isinstance(rows, list) or len(rows) > len(self.material_panels)
            for rows in (extra.get('rates', []), extra.get('propagation', []))
        ):
            raise ValueError('追加グループの同期設定が不正です')
        rates = rates[4:] if len(rates)>4 else extra.get('rates', [])
        checked=[]
        for row in rates:
            if not isinstance(row, list):
                raise ValueError('透過設定が不正です')
            if len(row)==2:
                r=derived_material_rates(*map(str,row))
                if r is None: raise ValueError('旧透過設定が不正です')
            elif len(row)==3:
                if row==[0,0,0]: r=derived_material_rates('100','0')
                else:
                    r=derived_material_rates(str(row[0]),str(row[1]))
                    if r is None or Decimal(r['reflection'])!=Decimal(str(row[2])): raise ValueError('透過設定が不正です')
            else: raise ValueError('透過設定が不正です')
            checked.append(normalize_material_rates(r))
        propagation = f.get('propagation', [])
        if 'propagation' in f and (not isinstance(propagation, list) or not 4 <= len(propagation) <= 7):
            raise ValueError('空間伝搬設定の形式が不正です')
        extra_propagation = extra.get('propagation', [])
        if not all(isinstance(item, dict) for item in propagation + extra_propagation):
            raise ValueError('空間伝搬設定の形式が不正です')
        rows = f.get('wave_details', [])
        if not isinstance(rows, list) or len(rows) > 7:
            raise ValueError('波の詳細設定の形式が不正です')
        if f.get('material_layout') != 'g5-g7':
            rows = rows[4:]
        if len(rows) > len(self.material_panels):
            raise ValueError('波の詳細設定のグループ数が不正です')
        waves = [MaterialGroupPanel.cloud_wave_row(row) if row is not None else None for row in rows]
        active_settings = propagation[4:] or extra_propagation
        for i, panel in enumerate(self.material_panels):
            settings = active_settings[i] if i < len(active_settings) else None
            panel.apply_cloud_wave(settings, waves[i] if i < len(waves) else None)
        g = self.groups[0]
        g.active = set(bands)
        g.resonance_enabled.set(registered_resonance_enabled(f.get('resonance')))
        g.band_signs = bands
        if harmonics is not None:
            g.set_harmonics(harmonics)
        for name,var in self.sound_mode_vars.items():
            var.set(name in modes)
        for panel,r in zip(self.material_panels,checked):
            panel.loading_editor=True
            try:
                enabled = len(rates[panel.index])==2 or any(float(v)>0 for v in rates[panel.index])
                if enabled == panel.body_enabled.get() and r == panel.common_rates:
                    continue
                panel.body_enabled.set(enabled)
                panel.common_rates=r
                for k,value in r.items():
                    if k in panel.edit_rates: panel.edit_rates[k].set(value)
            finally: panel.loading_editor=False
            panel.apply_body()
        g.save()
        self.rebuild_shared()
        g.reset_page()
        self.title('XWAV - クラウド受信済み')

if __name__ == '__main__':
    CloudDualApp().mainloop()
