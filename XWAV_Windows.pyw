# -*- coding: utf-8 -*-
"""XWAV Windows 版。波の設定と伝搬を仮想的に計算する。"""
import json
import sys
import re
from decimal import Decimal, InvalidOperation
import os
import math
from functools import lru_cache
import tkinter as tk
from tkinter import ttk, messagebox
from pathlib import Path

APP_VERSION = 274
ROOT = Path(__file__).resolve().parent
DATA = ROOT / 'xwav_binary_entries'
STORE = DATA / 'em_all_3hz_waiting.json'
PRECISION = 10000

def symbolic_tiny_step(raw):
    value = str(raw).strip().replace('＾', '^').replace(' ', '')
    value = value.replace(r'\(', '(').replace(r'\)', ')')
    if value.startswith('10^-(') and value.endswith(')') and valid_operand(value[5:-1], MAX_HARMONIC_STEP_CHARS):
        return value
    match = re.fullmatch(r'10\^-(\d{1,100})', value)
    if match and int(match.group(1)) > PRECISION:
        return '10^-' + str(int(match.group(1)))
    return None

# 境界は概算。通常は [start, end)、0Hzは別処理、可聴音のみ上端20kHzを含む。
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

SOUND_BANDS = [
    ('音波','音波：超低周波音（20Hz未満）',0,20),
    ('音波','音波：可聴音（20Hz〜20kHz）',20,20000),
    ('音波','音波：超音波（20kHz超・上限なし）',20000,None),
]
BANDS.extend(SOUND_BANDS)
# Symbolic registration domains, not physical frequency limits.
BANDS.extend([("力学波","力学波：弾性波",0,None),("力学波","力学波：地震波",0,None),("力学波","力学波：水面波",0,None),("力学波","力学波：内部波",0,None),("力学波","力学波：衝撃波",0,None),("重力波","重力波：時空の変動",0,None),("物質波","物質波：電子波",0,None),("物質波","物質波：中性子波",0,None),("物質波","物質波：原子波",0,None),("プラズマ波","プラズマ波：電子波",0,None),("プラズマ波","プラズマ波：イオン波",0,None),("スピン波","スピン波：磁性体",0,None),("熱波","熱波：温度変動",0,None),("反応・興奮波","反応・興奮波：化学波",0,None),("反応・興奮波","反応・興奮波：神経興奮波",0,None)])
BANDS.extend([
    ("力学波", "力学波：縦波", 0, None),
    ("力学波", "力学波：横波", 0, None),
    ("力学波", "力学波：ねじり波", 0, None),
    ("力学波", "力学波：曲げ波", 0, None),
    ("力学波", "力学波：レイリー波", 0, None),
    ("力学波", "力学波：ラブ波", 0, None),
    ("力学波", "力学波：ラム波", 0, None),
    ("流体波", "流体波：毛細管波", 0, None),
    ("流体波", "流体波：重力表面波", 0, None),
    ("流体波", "流体波：ロスビー波", 0, None),
    ("物質波", "物質波：陽子波", 0, None),
    ("物質波", "物質波：分子波", 0, None),
    ("物質波", "物質波：イオン物質波", 0, None),
    ("プラズマ波", "プラズマ波：アルヴェーン波", 0, None),
    ("プラズマ波", "プラズマ波：磁気音波", 0, None),
    ("結晶格子波", "結晶格子波：音響フォノン", 0, None),
    ("結晶格子波", "結晶格子波：光学フォノン", 0, None),
    ("量子集団波", "量子集団波：第二音波", 0, None),
])
# Reference taxonomy: symbolic registration only; no measured frequencies.
BANDS.extend([
    ("物質波", "物質波：陽電子波", 0, None),
    ("物質波", "物質波：反陽子波", 0, None),
    ("物質波", "物質波：ミューオン波", 0, None),
    ("物質波", "物質波：ニュートリノ波", 0, None),
    ("物質波", "物質波：原子核の物質波", 0, None),
    ("量子波", "量子波：ディラック波（方程式による分類）", 0, None),
    ("量子波", "量子波：クライン・ゴルドン波（方程式による分類）", 0, None),
    ("量子集団波", "量子集団波：ゼロ音波（零音波）", 0, None),
    ("量子集団波", "量子集団波：第三音波", 0, None),
    ("量子集団波", "量子集団波：第四音波", 0, None),
    ("量子集団波", "量子集団波：ボゴリューボフ励起", 0, None),
    ("プラズマ波", "プラズマ波：ラングミュア波", 0, None),
    ("プラズマ波", "プラズマ波：イオン音波", 0, None),
    ("プラズマ波", "プラズマ波：ホイッスラー波", 0, None),
    ("プラズマ波", "プラズマ波：電子サイクロトロン波", 0, None),
    ("プラズマ波", "プラズマ波：イオンサイクロトロン波", 0, None),
    ("プラズマ波", "プラズマ波：バーンスタイン波", 0, None),
    ("プラズマ波", "プラズマ波：ダスト音波", 0, None),
    ("プラズマ波", "プラズマ波：下部混成波", 0, None),
    ("プラズマ波", "プラズマ波：上部混成波", 0, None),
    ("固体内の波", "固体内の波：電荷密度波", 0, None),
    ("固体内の波", "固体内の波：スピン密度波", 0, None),
    ("固体内の波", "固体内の波：プラズモン", 0, None),
    ("固体内の波", "固体内の波：励起子波", 0, None),
    ("固体内の波", "固体内の波：磁気弾性波", 0, None),
    ("結合波", "結合波：フォノンポラリトン", 0, None),
    ("結合波", "結合波：励起子ポラリトン", 0, None),
    ("結合波", "結合波：マグノンポラリトン", 0, None),
    ("結合波", "結合波：表面プラズモンポラリトン", 0, None),
    ("流体波", "流体波：ケルビン波", 0, None),
    ("流体波", "流体波：慣性波", 0, None),
    ("流体波", "流体波：音響重力波", 0, None),
    ("流体波", "流体波：大気重力波", 0, None),
    ("力学波", "力学波：圧縮波", 0, None),
    ("力学波", "力学波：せん断波", 0, None),
    ("力学波", "力学波：ストーンリー波", 0, None),
    ("力学波", "力学波：ショルテ波", 0, None),
    ("力学波", "力学波：ブレースタイン・グリャーエフ波", 0, None),
    ("非線形波", "非線形波：ソリトン", 0, None),
    ("非線形波", "非線形波：ローグ波", 0, None),
    ("非線形波", "非線形波：変調波", 0, None),
])
BAND_NAMES = {name for _, name, _, _ in BANDS}

def integer_band_bounds(name, lo, hi):
    if name == STATIC_BAND:
        return 0, 0
    first = max(1, lo + (name == SOUND_BANDS[2][1]))
    last = None if hi is None else hi - (name != SOUND_BANDS[1][1])
    return first, last

def integer_band_label(name, lo, hi, sign):
    first, last = integer_band_bounds(name, lo, hi)
    def short(n):
        t = str(n)
        return t if len(t) <= 24 else t[:10] + '…（' + str(len(t)) + '桁）'
    if sign < 0:
        return ('-∞' if last is None else '-' + short(last)) + ' ～ -' + short(first) + ' Hz / 1 Hz'
    return short(first) + ' ～ ' + ('∞' if last is None else short(last)) + ' Hz / 1 Hz'



BAND_SIGNS = {'正のみ': (1,), '負のみ': (-1,), '両方': (1, -1)}
SIGN_MODE = {signs: mode for mode, signs in BAND_SIGNS.items()}
STATIC_BAND = '静的 0Hz'


def registered_signs(name, modes):
    return (1,) if name == STATIC_BAND else BAND_SIGNS.get(modes.get(name), (1, -1))


FIXED_BIT_INDEX = '0'
def registered_resonance_enabled(settings):
    return not (isinstance(settings, dict) and settings.get('mode') == 'registered' and settings.get('enabled') is False)


GROUPS = list(dict.fromkeys(group for group, _, _, _ in BANDS))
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
MAX_HARMONIC_STEP_CHARS = 1000000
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


def operand_hint(value):
    if value.startswith(('NEST[', 'NESTDEPTH', 'SUPERDEPTH', 'HYPERDEPTH', 'ULTRADEPTH', 'DEPTH', 'DEPTHREPEAT')):
        return value if len(value) <= 65 else value[:45] + '…' + value[-12:]
    if value.startswith('10^'):
        return value if len(value) < 65 else value[:45] + '…' + value[-12:]
    return compact_number(value)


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


def coverage_runs(rows, selected):
    # Catalog families are contiguous partitions with complementary endpoints.
    runs = []
    for i, (_, name, _, _) in enumerate(rows):
        active = name in selected
        if runs and runs[-1][0] == active:
            runs[-1] = (active, runs[-1][1], i)
        else:
            runs.append((active, i, i))
    return runs


def coverage_label(rows, first, last, continuous, sign):
    _, a, lo, hi0 = rows[first]
    _, b, lo1, hi = rows[last]
    def short(n):
        if n is None:
            return '∞'
        t = str(n)
        return t if len(t) <= 24 else ('10^'+str(len(t)-1) if t[0]=='1' and not t[1:].strip('0') else t[:10]+'…('+str(len(t))+'桁)')
    if not continuous:
        lo = integer_band_bounds(a, lo, hi0)[0]
        hi = integer_band_bounds(b, lo1, hi)[1]
        return (('-'+short(hi)+' ～ -'+short(lo)) if sign < 0 else (short(lo)+' ～ '+short(hi)))+' Hz（1Hz刻み）'
    left = '[' if lo and a != SOUND_BANDS[2][1] else '('
    right = ']' if b == SOUND_BANDS[1][1] else ')'
    if sign < 0:
        return ('[' if right == ']' else '(')+'-'+short(hi)+', '+('-'+short(lo) if lo else '0')+(']' if left == '[' else ')')+' Hz'
    return left+short(lo)+', '+short(hi)+right+' Hz'


def exact_coverage_segments(intervals, continuous):
    """Partition positive magnitudes by exact integer endpoints, not floating point.
    Each input is (lo, hi or None, includes_lo, includes_hi).
    The output counts registration multiplicity over disjoint segments.
    """
    atoms = []
    def add(count, lo, hi, left, right):
        if atoms and atoms[-1][0] == count:
            old = atoms[-1]
            atoms[-1] = (count, old[1], hi, old[3], right)
        else:
            atoms.append((count, lo, hi, left, right))

    if not continuous:
        # Closed integer ranges become half-open ranges, including huge endpoints.
        ranges = [(lo, None if hi is None else hi+1) for lo,hi,_,_ in intervals]
        edges = sorted({1, *(lo for lo,_ in ranges), *(hi for _,hi in ranges if hi is not None)})
        for i, lo in enumerate(edges):
            hi = edges[i+1] if i+1 < len(edges) else None
            count = sum(a <= lo and (b is None or lo < b) for a,b in ranges)
            add(count, lo, None if hi is None else hi-1, True, hi is not None)
        return atoms

    edges = sorted({0, *(lo for lo,_,_,_ in intervals), *(hi for _,hi,_,_ in intervals if hi is not None)})
    for i, lo in enumerate(edges):
        if lo > 0:
            count = sum((a < lo or (a == lo and lc)) and
                        (b is None or lo < b or (lo == b and rc))
                        for a,b,lc,rc in intervals)
            add(count, lo, lo, True, True)
        hi = edges[i+1] if i+1 < len(edges) else None
        count = sum(a <= lo and (b is None or lo < b) for a,b,_,_ in intervals)
        add(count, lo, hi, False, False)
    return atoms


def exact_coverage_label(segment, continuous, sign):
    _, lo, hi, lc, rc = segment
    def fmt(n):
        if n is None:
            return '∞'
        t = str(n)
        if len(t) > 24 and t[0]=='1' and not t[1:].strip('0'):
            return '10^'+str(len(t)-1)
        if len(t) > 24 and not t.strip('9'):
            return '(10^'+str(len(t))+'−1)'
        return t
    a,b = fmt(lo),fmt(hi)
    if sign < 0:
        a,b = '-'+b, '-'+a if lo else '0'
        lc,rc = rc,lc
    if lo == hi:
        return a+' Hz（1点）'
    if not continuous:
        return a+' ～ '+b+' Hz（1Hz刻み）'
    return ('[' if lc else '(')+a+', '+b+(']' if rc else ')')+' Hz'


def exact_family_coverage(rows, selected, continuous):
    intervals = []
    for _,name,lo,hi in rows:
        if name not in selected:
            continue
        if continuous:
            intervals.append((lo,hi,bool(lo) and name != SOUND_BANDS[2][1],name == SOUND_BANDS[1][1]))
        else:
            a,b = integer_band_bounds(name,lo,hi)
            intervals.append((a,b,True,b is not None))
    return exact_coverage_segments(intervals,continuous)


def frequency_coverage(active, signs, continuous):
    lines = ['基本帯域・カタログ範囲の検査（高調波は別扱い）',
             '検査対象：'+('連続実数区間（仮想）' if continuous else '整数Hz格子（非整数Hzは対象外）'),
             '0Hz：'+('登録済み（1件）' if STATIC_BAND in active else '未登録（静的成分）')]
    summaries = []
    other = BANDS[37:]
    for title, rows in (('電磁波', BANDS[1:34]), ('音波', SOUND_BANDS)):
        family_ok = True
        for sign in (1, -1):
            selected = {name for _,name,_,_ in rows if name in active and sign in registered_signs(name, signs)}
            segments = exact_family_coverage(rows, selected, continuous)
            gaps = sum(n==0 for n,_,_,_,_ in segments)
            points = sum(n==0 and lo==hi for n,lo,hi,_,_ in segments)
            overlaps = sum(n>1 for n,_,_,_,_ in segments)
            family_ok = family_ok and gaps == 0
            if not continuous:
                missing = [(lo,hi) for n,lo,hi,_,_ in segments if n==0]
                count = 'ℵ₀' if any(hi is None for _,hi in missing) else str(sum(hi-lo+1 for lo,hi in missing))
                if len(count)>24:
                    count = count[:10]+'…（'+str(len(count))+'桁）'
                lines.append(f'{title} {"正" if sign==1 else "負"}：未登録の整数Hz点数 {count}')
            lines.append(f'{title} {"正" if sign==1 else "負"}：{len(selected)}/{len(rows)}帯域｜欠落{gaps}区間（1点欠落{points}）｜重複{overlaps}区間')
            for segment in segments:
                n = segment[0]
                lines.append('  '+('欠落 ' if n==0 else '登録 ' if n==1 else f'重複×{n} ')+exact_coverage_label(segment,continuous,sign))
        summaries.append(title+' 正負：'+('登録範囲に欠落なし' if family_ok else '未登録区間あり'))
    lines[2:2] = summaries
    for sign in (1,-1):
        selected = [name for _,name,_,_ in other if name in active and sign in registered_signs(name,signs)]
        lines.append(f'その他の波（仮想・種類別）{"正" if sign==1 else "負"}：{len(selected)}/{len(other)}種')
        missing = [name for _,name,_,_ in other if name not in selected]
        if missing:
            lines.append('  未登録：'+'、'.join(missing))
    lines.append('境界は整数Hz値と開閉端点で厳密検査（浮動小数点不使用）。隣接区間は表示上統合。異なる波の種類・正負は混合しません。登録設定は変更しません。')
    lines.append('注意：登録の完全性は実際の出力や伝搬の保証ではありません。整数Hz格子の欠落0は実数軸の完全連続を意味しません。')
    return '\n'.join(lines)


def resonance_demo():
    """Illustrative normalized Lorentzian response; no material or output model."""
    return [(i/20, 1/(1+(2*2*i/20)**2), 1/(1+(2*5*i/20)**2),
             1/(1+(2*10*i/20)**2)) for i in range(-10,11)]


def normalize_moving_receiver(raw):
    raw = raw if isinstance(raw, dict) else {}
    # Preserve the previous selected model; the new second model starts disabled.
    if 'sound' not in raw and 'light' not in raw:
        kind = raw.get('kind')
        kind = kind if kind in ('sound', 'light') else 'sound'
        raw = {kind: raw}
    result = {}
    for kind in ('sound', 'light'):
        row = raw.get(kind)
        row = row if isinstance(row, dict) else {}
        speed = row.get('speed')
        result[kind] = {'enabled': row.get('enabled') is not False if kind in raw else False,
                        'speed': speed if type(speed) is int and -3 <= speed <= 3 else -2}
    return result


def moving_receiver_demo(kind, speed):
    """Standalone radial-motion lesson; no hardware or propagation settings."""
    if kind not in ('sound', 'light') or speed not in (-3, -2, -1, 0, 1, 2, 3):
        raise ValueError('invalid demo setting')
    f, c = (1000.0, 343.0) if kind == 'sound' else (5e14, 299792458.0)
    beta = speed/c
    ratio = 1-beta if kind == 'sound' else math.sqrt((1-beta)/(1+beta))
    # 20 m starting radius, 4 seconds, never crosses source.
    return [(t/2, 20+speed*t/2, f*ratio, (20/(20+speed*t/2))**2)
            for t in range(9)]


def normalize_duty(value):
    return value if type(value) is int and 0 <= value <= 100 else 100


class App(ttk.Frame):
    def __init__(self, master, state, coordinator):
        super().__init__(master)
        self.coordinator = coordinator
        self.state_data = {}
        self.continuous = tk.BooleanVar(value=state.get('continuous') is not False)
        self.duty_percent = tk.IntVar(value=normalize_duty(state.get('duty_percent')))
        self.moving_receiver = normalize_moving_receiver(state.get('moving_receiver'))
        self.resonance_enabled = tk.BooleanVar(value=registered_resonance_enabled(state.get('resonance')))
        self.active = {name for name in state.get('active', ()) if name in BAND_NAMES}
        self.band_signs = dict(state.get('band_signs', {}))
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
        self.interval_info = tk.StringVar()
        self._make_ui()
        self.refresh()


    def _make_ui(self):
        root = ttk.Frame(self, padding=5)
        root.pack(fill='both', expand=True)
        ttk.Checkbutton(self.coordinator.resonance_controls, text='仮想共鳴', variable=self.resonance_enabled,
                        command=self.save_frequency_selection).pack(side='left', padx=(0, 5))
        ttk.Label(root, text='正弦波・周波数刻み').pack(anchor='w')
        frequency_mode = ttk.Frame(root)
        frequency_mode.pack(anchor='w', pady=(0, 2))
        for title, value in (('完全連続（Δf→0）', True), ('1Hz刻み', False)):
            ttk.Radiobutton(frequency_mode, text=title, value=value, variable=self.continuous,
                            command=self.save_frequency_selection).pack(side='left', padx=(0, 4))
        timing = ttk.Frame(root)
        timing.pack(anchor='w', pady=(0, 2))
        ttk.Label(timing, text='時間連続性（仮想）').pack(side='left')
        duty = ttk.Combobox(timing, textvariable=self.duty_percent, values=tuple(range(100,-1,-1)), state='readonly', width=5)
        duty.pack(side='left', padx=4)
        duty.bind('<<ComboboxSelected>>', lambda _: self.save_frequency_selection())
        ttk.Label(timing, text='%（100%＝時間完全連続）').pack(side='left')
        ttk.Label(root, text='非干渉モデル（強度加算・固定）／位相・時間波形は未計算', wraplength=290).pack(anchor='w')
        ttk.Button(root, text='周波数連続性・欠落チェック', command=self.show_coverage).pack(anchor='w', pady=2)
        ttk.Button(root, text='移動受信点の設定（仮想モデル）', command=self.show_moving_receiver).pack(anchor='w', pady=2)
        ttk.Button(root, text='共鳴応答曲線（学習用）', command=self.show_resonance_demo).pack(anchor='w', pady=2)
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
        scope_box.pack(side='left', padx=5)
        scope_box.bind('<<ComboboxSelected>>', lambda e: self.refresh())
        ttk.Button(controls, text='選択行コピー', command=self.copy_selected).pack(side='left', padx=4)
        listing = ttk.Frame(bottom)
        listing.pack(fill='both', expand=True)
        self.tree = ttk.Treeview(listing, columns=('number','band','hz','wave','state','resonance'),
                                 show='headings', selectmode='browse', height=4)
        for col, label, width in [('number','番号',55),('band','帯域',125),('hz','周波数（Hz）',155),
                                  ('wave','波形',110),('state','状態',130),('resonance','共鳴登録',100)]:
            self.tree.heading(col, text=label)
            self.tree.column(col, width=width, anchor='w', stretch=col=='hz')
        self.tree.tag_configure('pos', background='#e7f2ff')
        tree_x = ttk.Scrollbar(listing, orient='horizontal', command=self.tree.xview)
        tree_x.pack(side='bottom', fill='x')
        ybar = ttk.Scrollbar(listing, orient='vertical', command=self.tree.yview)
        ybar.pack(side='right', fill='y')
        self.tree.pack(side='left', fill='both', expand=True)
        self.tree.configure(xscrollcommand=tree_x.set, yscrollcommand=ybar.set)
        ttk.Label(bottom, textvariable=self.interval_info).pack(anchor='w',pady=1)

    def save(self):
        self.state_data = dict(
            version=1,
            continuous=self.continuous.get(), duty_percent=self.duty_percent.get(), interference_model='incoherent',
            moving_receiver=dict(self.moving_receiver),
            active=[b[1] for b in BANDS if b[1] in self.active],
            band_signs={name: SIGN_MODE[self.signs(name)] for name in self.active if name != STATIC_BAND},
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
        self.refresh()

    def make_harmonic_controls(self, parent):
        harmonics = ttk.LabelFrame(parent, text='高調波（仮想）', padding=4)
        harmonics.pack(fill='x', pady=2)
        ttk.Checkbutton(harmonics, text='高調波を登録', variable=self.harmonic_enabled,
                        command=self.apply_harmonics).grid(row=0, column=0, columnspan=5, sticky='w')
        for col, (label, variable) in enumerate((('最大次数', self.harmonic_count_var), ('次数刻み', self.harmonic_step_var))):
            ttk.Label(harmonics, text=label).grid(row=1, column=2*col, padx=2, sticky='w')
            ttk.Entry(harmonics, textvariable=variable, width=8).grid(row=1, column=2*col+1, sticky='w')
        ttk.Label(harmonics, text='変更時に自動保存').grid(row=2, column=0, columnspan=5, sticky='w')
        pending = None
        def apply_now(event=None):
            nonlocal pending
            if pending is not None:
                harmonics.after_cancel(pending)
                pending = None
            self.apply_harmonics(quiet=True)
        def schedule(event=None):
            nonlocal pending
            if pending is not None:
                harmonics.after_cancel(pending)
            pending = harmonics.after(500, apply_now)
        for widget in harmonics.winfo_children():
            if isinstance(widget, ttk.Entry):
                widget.bind('<KeyRelease>', schedule, add='+')
                widget.bind('<FocusOut>', apply_now, add='+')
                widget.bind('<Return>', apply_now, add='+')

    def set_harmonics(self, settings):
        self.harmonics = settings
        self.harmonic_enabled.set(settings['enabled'])
        self.harmonic_count_var.set(settings['count'])
        self.harmonic_step_var.set(settings['step'])

    def apply_harmonics(self, quiet=False):
        old = self.harmonics
        try:
            next_settings = normalize_harmonics({
                'enabled': self.harmonic_enabled.get(),
                'count': self.harmonic_count_var.get(),
                'step': self.harmonic_step_var.get(),
            })
            if next_settings == old:
                return
            self.set_harmonics(next_settings)
            self.save()
        except (ValueError, OSError) as exc:
            if quiet:
                self.harmonics = old
                self.status.set('高調波：入力または自動保存を確認してください')
            else:
                self.set_harmonics(old)
                messagebox.showerror('高調波設定エラー', str(exc), parent=self)
            return
        self.refresh()

    def harmonic_description(self):
        return '高調波 1～' + operand_hint(self.harmonics['count']) + '倍 / 刻み ' + operand_hint(self.harmonics['step'])

    def register_group(self, group):
        for b in BANDS:
            if group is None or b[0] == group:
                self.active.add(b[1])
        self.save()
        self.refresh()


    def set_all_for_sign(self, sign, checked):
        for _, name, _, _ in BANDS:
            if name == STATIC_BAND:
                continue
            signs = set(self.signs(name))
            self.set_signs(name, signs | {sign} if checked else signs - {sign})
        try:
            self.save()
        except (ValueError, OSError) as exc:
            self.refresh()
            self.status.set(f'帯域は変更済み・保存エラー: {exc}')
            return
        self.refresh()

    def clear_all(self):
        if messagebox.askyesno('確認', '全帯域の待機登録をすべて解除しますか？\n元のXWAV登録データには影響しません。'):
            self.active.clear()
            self.save()
            self.refresh()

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
            self.coordinator.resonance_summary.set(f'ON：登録対象 {targets:,} 帯域・符号（応答未計算）')
        else:
            self.coordinator.resonance_summary.set('OFF')
        self.tree.configure(displaycolumns=columns)
        scope = self.scope.get()
        intervals = [(band, sign) for band in BANDS
                     if scope in ('すべて', band[0], band[1])
                     for sign in self.signs(band[1])]
        dynamic = any(band[1] != STATIC_BAND for band, _ in intervals)
        continuous = self.continuous.get()
        if continuous:
            total = '𝔠 = 2^ℵ₀（非可算無限）' if dynamic else str(len(intervals))
        else:
            bounds = [integer_band_bounds(name, lo, hi) for (_, name, lo, hi), _ in intervals]
            if any(last is None for _, last in bounds):
                total = 'ℵ₀（可算無限）'
            else:
                digits = str(sum(last-first+1 for first, last in bounds))
                total = digits if len(digits) <= 24 else digits[:10] + '…（' + str(len(digits)) + '桁）'
        status = ['完全連続（Δf→0・仮想）' if continuous else '1Hz刻み（整数Hz・仮想）',
                  '基本周波数登録総数（帯域・符号別）：' + total,
                  f'時間：{self.duty_percent.get()}%（仮想デューティ比）｜非干渉（強度加算）']
        if self.harmonics['enabled']:
            status.append(self.harmonic_description())
        self.status.set('\n'.join(status))

        self.tree.delete(*self.tree.get_children())
        count = len(intervals)
        for i, ((_, name, lo, hi), sign) in enumerate(intervals,1):
            if name == STATIC_BAND:
                hz, wave, state, response = '0', '静的成分', '静的成分', '—'
            else:
                lower = str(lo)
                upper = '∞' if hi is None else str(hi)
                lower_closed = bool(lo) and name != SOUND_BANDS[2][1]
                upper_closed = name == SOUND_BANDS[1][1]
                if sign == -1:
                    hz = ('[' if upper_closed else '(') + f'-{upper}, {"-" if lo else ""}{lower}' + (']' if lower_closed else ')') + ' Hz'
                else:
                    hz = ('[' if lower_closed else '(') + f'{lower}, {upper}' + (']' if upper_closed else ')') + ' Hz'
                if not continuous:
                    hz = integer_band_label(name, lo, hi, sign)
                wave = SINE_WAVE
                state = ('連続区間' if continuous else '1Hz刻み') + (' / ' + self.harmonic_description() if self.harmonics['enabled'] else '')
                response = '登録対象' if resonance else '—'
            self.tree.insert('', 'end', values=(i, name, hz, wave, state, response), tags=('pos',))
        self.interval_info.set(f'{"連続区間" if continuous else "整数Hz範囲"}：{count}件')
        for panel in getattr(self.coordinator, 'material_panels', ()):
            refresh = getattr(panel, '_refresh_propagation', None)
            if refresh:
                refresh()

    def show_resonance_demo(self):
        dialog = tk.Toplevel(self)
        dialog.title('共鳴応答曲線（学習用）')
        dialog.geometry('620x390')
        frame = ttk.Frame(dialog, padding=8)
        frame.pack(fill='both', expand=True)
        ttk.Label(frame,text='規格化ローレンツ型の模式曲線。横軸：無次元離調、縦軸：相対応答（中心=1）。',wraplength=580).pack(anchor='w')
        canvas = tk.Canvas(frame,width=560,height=250,background='white',highlightthickness=0)
        canvas.pack(pady=5)
        canvas.create_line(45,215,545,215,fill='#64748b')
        canvas.create_line(45,15,45,215,fill='#64748b')
        for x,label in [(45,'−0.5'),(295,'0'),(545,'0.5')]:
            canvas.create_text(x,230,text=label)
        for y,label in [(15,'1'),(115,'0.5'),(215,'0')]:
            canvas.create_text(25,y,text=label)
        rows = resonance_demo()
        for col,(q,color) in enumerate(((2,'#2563eb'),(5,'#059669'),(10,'#9333ea')),1):
            points = [v for row in rows for v in (295+500*row[0],215-200*row[col])]
            canvas.create_line(*points,fill=color,width=2)
            canvas.create_text(110+155*(col-1),245,text=f'Q={q}',fill=color)
        ttk.Label(frame,text='架空の応答を比較する独立教材です。物質固有周波数、G設定、共振倍率、発信・生体作用とは連動しません。',wraplength=580).pack(anchor='w')

    def show_moving_receiver(self):
        dialog = tk.Toplevel(self)
        dialog.title('移動受信点の設定（仮想モデル）')
        dialog.geometry('760x580')
        frame = ttk.Frame(dialog, padding=8)
        frame.pack(fill='both', expand=True)
        ttk.Label(frame, text='静止点源・半径方向の等速移動。開始20m、4秒。実際の発信・追跡・生体反応なし。', wraplength=700).pack(anchor='w')
        controls = {}
        titles = {'sound':'音波（1000Hz）','light':'光（5×10^14Hz）'}
        for kind, title in titles.items():
            box = ttk.LabelFrame(frame,text=title,padding=5)
            box.pack(fill='x',pady=3)
            saved = self.moving_receiver[kind]
            active = tk.BooleanVar(value=saved['enabled'])
            speed = tk.StringVar(value=str(saved['speed']))
            ttk.Checkbutton(box,text='有効',variable=active).pack(side='left')
            ttk.Label(box,text='速度 m/s（負＝接近）').pack(side='left',padx=6)
            ttk.Combobox(box,textvariable=speed,values=tuple(range(-3,4)),state='readonly',width=5).pack(side='left')
            controls[kind] = (active,speed)
        table_frame = ttk.Frame(frame)
        table_frame.pack(fill='both',expand=True)
        table = ttk.Treeview(table_frame,columns=('kind','t','r','f','relative'),show='headings',height=12)
        scrollbar = ttk.Scrollbar(table_frame,orient='vertical',command=table.yview)
        table.configure(yscrollcommand=scrollbar.set)
        scrollbar.pack(side='right',fill='y')
        for col,label,width in [('kind','種類',65),('t','時間 s',75),('r','距離 m',75),('f','受信周波数 Hz',175),('relative','相対強度（初期=1）',165)]:
            table.heading(col,text=label)
            table.column(col,width=width,anchor='e')
        table.pack(fill='both',expand=True)
        status = tk.StringVar(value='変更時に自動保存')
        def render(*_):
            table.delete(*table.get_children())
            for kind,(active,speed) in controls.items():
                if active.get():
                    for t,r,f,relative in moving_receiver_demo(kind,int(speed.get())):
                        table.insert('', 'end', values=('音波' if kind=='sound' else '光',f'{t:.1f}',f'{r:.1f}',f'{f:.12g}',f'{relative:.6f}'))
        def save_settings():
            previous = self.moving_receiver
            self.moving_receiver = normalize_moving_receiver({kind:{'enabled':active.get(),'speed':int(speed.get())} for kind,(active,speed) in controls.items()})
            try:
                self.save()
            except (ValueError,OSError) as exc:
                self.moving_receiver = previous
                status.set('保存できません：'+str(exc))
                return
            status.set('保存済み（仮想モデル設定）')
        def changed(*_):
            render()
            save_settings()
        for active,speed in controls.values():
            active.trace_add('write',changed)
            speed.trace_add('write',changed)
        ttk.Label(frame,textvariable=status).pack(anchor='w')
        ttk.Label(frame,text='強度は自由空間の点源を仮定した距離二乗則のみ。反射・吸収・既存G設定は適用しません。',wraplength=700).pack(anchor='w')
        render()
        status.set('保存済み設定を表示中')

    def show_coverage(self):
        dialog = tk.Toplevel(self)
        dialog.title('周波数連続性・欠落チェック')
        dialog.geometry('650x440')
        frame = ttk.Frame(dialog, padding=8)
        frame.pack(fill='both', expand=True)
        scrollbar = ttk.Scrollbar(frame, orient='vertical')
        scrollbar.pack(side='right', fill='y')
        content = tk.Text(frame, wrap='char', yscrollcommand=scrollbar.set)
        content.pack(fill='both', expand=True)
        scrollbar.configure(command=content.yview)
        def refresh_report():
            content.configure(state='normal')
            content.delete('1.0','end')
            content.insert('1.0', frequency_coverage(self.active, self.band_signs, self.continuous.get()))
            content.configure(state='disabled')
        ttk.Button(dialog, text='再検査', command=refresh_report).pack(pady=4)
        refresh_report()

    def copy_selected(self):
        selection = self.tree.selection()
        if not selection: return
        value = '\t'.join(self.tree.set(selection[0], col) for col in ('hz', 'wave'))
        self.clipboard_clear()
        self.clipboard_append(value)
        self.update_idletasks()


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


MAX_PROPAGATION_BOUNCES = 1_000_000_000_000
BOUNCE_PRESETS = (*(10**n for n in range(13)), '∞')


def step_count(var, choices, direction):
    current = float('inf') if var.get() == '∞' else int(var.get())
    for item in (choices if direction > 0 else reversed(choices)):
        value = float('inf') if item == '∞' else item
        if (direction > 0 and value > current) or (direction < 0 and value < current):
            var.set(str(item))
            return


def step_wave_value(var, key, default, direction, bounds=None):
    positive = key in ('obstacle_width', 'diffraction_wavelength')
    step = Decimal(default) if positive else Decimal(1)
    try:
        old = Decimal(var.get())
        if not old.is_finite():
            raise InvalidOperation
        value = old + direction * step
    except (InvalidOperation, ValueError):
        value = Decimal(default)
    if positive and value <= 0:
        return
    low, high = bounds or {'refraction': (-180, 180), 'diffraction_angle': (0, 90)}.get(key, (0, None if positive or key == 'resonance' else 100))
    value = max(low, value)
    var.set(str(value if high is None else min(high, value)))


def add_adjust_buttons(parent, adjust):
    for direction, caption in ((-1, '−'), (1, '＋')):
        ttk.Button(parent, text=caption, width=2, command=lambda d=direction: adjust(d)).pack(side='left', padx=1)


INDOOR_MODES = (
    ('cavity', '空洞モード'),
    ('guide', '導波路モード'),
    ('flanking', '側路伝搬'),
    ('structure', '構造伝搬'),
    ('diffuse', '拡散伝搬'),
    ('multipath', '多経路伝搬'),
    ('boundary', '境界結合'),
    ('conversion', 'モード変換'),
    ('evanescent', 'エバネッセント結合'),
)
INDOOR_KINDS = (('sound','音波'),('light','電磁波'))
INDOOR_KEYS = tuple((f'indoor_{kind}_{key}', f'{title}：{label}')
                    for kind,title in INDOOR_KINDS for key,label in INDOOR_MODES)
TISSUE_REFERENCE = (
    ("皮膚", "境界での反射・散乱", "表面での反射・吸収"),
    ("皮下脂肪", "音響特性の違いによる境界反射", "誘電特性の違い"),
    ("筋肉", "線維構造と不均一性", "水分・イオンと誘電特性"),
    ("骨", "固体振動・境界反射", "組成と誘電特性の違い"),
    ("血液・体液", "流体中の波と流動", "水分・イオンと電気伝導"),
    ("空気を含む組織", "気体と組織の境界", "組織と気体の境界"),
    ("腱・靭帯・筋膜", "線維性組織の異方性", "不均一な組織の電気的性質"),
)
TISSUE_REFERENCE_NOTE = "人体組織の伝搬現象を学ぶ定性的な参照モデルです。組織別の周波数・透過率・深度・照射条件・生体反応は計算しません。G設定、波源、既存の伝搬計算、再生・出力とは独立しています。"
TISSUE_MODES = (
    ("reflection", "境界反射", "境界で波の一部が戻る"),
    ("refraction", "屈折", "媒質の変化で進行方向が変わる"),
    ("scattering", "散乱", "不均一性によって波が分散する"),
    ("absorption", "吸収", "波のエネルギーが媒質に移る"),
    ("attenuation", "減衰", "吸収・散乱などで伝搬中の強度が低下する"),
    ("boundary", "境界結合・モード変換", "異なる媒質や波の形態が結合する"),
    ("multilayer", "多層境界", "複数の境界で現象が繰り返される"),
)
TISSUE_MODE_NOTE = "架空の媒質A・B・Cを使う無次元の伝搬学習モデル。人体の材質・寸法・周波数・照射条件は使用しません。係数は説明用の固定値です。実際の人体内の到達率・出力・生体作用とは無関係で、既存の出力やG設定には連動しません。"
TISSUE_MODE_KEYS = tuple((f'tissue_{kind}_mode_{key}',f'{title}：{label}')
                         for kind,title in INDOOR_KINDS for key,label,_ in TISSUE_MODES)
PROPAGATION_FLAGS = (
    ('enabled', '空間伝搬モード'),
    ('omni', '全方向伝搬'),
    ('diffraction', '自動回折'),
    ('reflection', '多重反射'),
    ('transmission', '多層透過'),
    ('scattering', '散乱'),
    ('refraction', '屈折'),
    ('ionosphere', '電離層伝搬'),
    ('duct', 'ダクト伝搬'),
    ('ground', '地表波伝搬'),
    ('troposcatter', '対流圏散乱伝搬'),
    ('surface_sound', '音波：表面追従（模式図）'),
    ('surface_light', '光・電磁波：表面追従（模式図）'),
    ('building_sound', '音波：建物断面（模式図）'),
    ('building_light', '電磁波：建物断面（模式図）'),
    ('indoor_sound', '音波：閉鎖空間モード（仮想試算）'),
    ('indoor_light', '電磁波：閉鎖空間モード（仮想試算）'),
 ) + INDOOR_KEYS + (
    ('tissue_sound_reference', '音波：人体組織の学習表示'),
    ('tissue_light_reference', '電磁波：人体組織の学習表示'),
    ('tissue_sound_mode', '音波：人体組織モード（学習用）'),
    ('tissue_light_mode', '電磁波：人体組織モード（学習用）'),
) + TISSUE_MODE_KEYS


def normalize_propagation(raw):
    raw = raw if isinstance(raw, dict) else {}
    result = {name: raw.get(name, name.startswith(('indoor_','tissue_')) or name in ('omni','surface_sound','surface_light','building_sound','building_light')) is True for name, _ in PROPAGATION_FLAGS}
    for key, maximum in (('layers', 10), ('bounces', MAX_PROPAGATION_BOUNCES)):
        default = 10 if key == "bounces" else 2
        value = raw.get(key, default)
        result[key] = '∞' if value == '∞' else value if type(value) is int and 1 <= value <= maximum else default
    return result


def indoor_budget(settings, kind):
    """Dimensionless teaching budget; no geometry or physical material coefficients."""
    rows = []
    share = 1 / len(INDOOR_MODES)
    for key, label in INDOOR_MODES:
        on = settings.get(f'indoor_{kind}') is True and settings.get(f'indoor_{kind}_{key}') is True
        stored = share if on else 0.0
        transferred = absorbed = 0.0
        for _ in range(3):
            transferred += stored / 4
            absorbed += stored / 4
            stored /= 2
        rows.append((label,on,transferred,absorbed,stored,0.0 if on else share))
    return rows


def abstract_layer_budget(settings, kind):
    """Fictional dimensionless media, not tissue properties or exposure predictions."""
    if settings.get(f'tissue_{kind}_mode') is not True:
        return []
    def on(key):
        return settings.get(f'tissue_{kind}_mode_{key}') is True
    rows = []
    remaining = 1.0
    for i in range(3 if on('multilayer') else 1):
        incoming = remaining
        reflected = incoming / 10 if on('reflection') else 0.0
        scattered = incoming / 10 if on('scattering') else 0.0
        absorbed = incoming / 10 if on('absorption') else 0.0
        other_loss = incoming / 10 if on('attenuation') else 0.0
        remaining = incoming - reflected - scattered - absorbed - other_loss
        converted = remaining / 4 if on('boundary') else 0.0
        refracted = (remaining - converted) / 4 if on('refraction') else 0.0
        direct = remaining - converted - refracted
        rows.append((incoming,reflected,scattered,absorbed,other_loss,direct,refracted,converted,remaining))
    return rows


def log_operand(value):
    """Log10 of an operand; symbolic values beyond evaluation use a limit."""
    s = str(value)
    if re.fullmatch(r'[0-9]+(?:\.[0-9]+)?|\.[0-9]+', s):
        whole, _, frac = s.partition('.')
        digits = whole + frac
        clean = digits.lstrip('0')
        if not clean:
            return -math.inf
        return len(whole) - (len(digits)-len(clean)) - 1 + math.log10(float(clean[0]+'.'+clean[1:16]))
    m = re.fullmatch(r'10\^(-?)([0-9]+)', s)
    if m:
        exponent = float(m.group(2))
        return -exponent if m.group(1) else exponent
    if s.startswith('10^-'):
        return -math.inf
    return math.inf


def log_samples(lo, hi, n=17):
    """Bounded quadrature; open ends use a one-decade rational tail."""
    out = []
    for i in range(n):
        t = (i+0.5)/n
        if lo == -math.inf and hi == math.inf:
            out.append(math.tan(math.pi*(t-0.5)))
        elif lo == -math.inf:
            out.append(hi-t/(1-t))
        elif hi == math.inf:
            out.append(lo+t/(1-t))
        else:
            out.append(lo+(hi-lo)*t)
    return out


def harmonic_logs(h):
    if not h or not h.get('enabled'):
        return [0.0]
    top = max(0.0, log_operand(h.get('count', '1')))
    step = log_operand(h.get('step', '1'))
    if top == 0 or step > top:
        return [0.0]
    if top < 12 and -12 < step < 12:
        maximum, stride = 10**top, 10**step
        n = int((maximum-1)/stride + 1e-10)
        if n <= 16:
            return [math.log10(1+i*stride) for i in range(n+1)]
    # Large order sets: retain the fundamental and approximate the order span.
    return [0.0] + log_samples(max(0.0, step) if step < top else 0.0, top)


def path_loss_db(key, log_hz, d):
    """Virtual model on log10(abs(Hz)); zero is not a propagating frequency."""
    # d=0 represents the near-distance limit, not a selected receiver distance.
    if not math.isfinite(log_hz) or d == math.inf:
        return math.inf
    if d < 0 or math.isnan(d):
        raise ValueError('distance must be nonnegative')
    f = log_hz - 6
    fs = 0.0 if d == 0 else max(0.0, 32.44 + 20*f + 20*math.log10(d))
    if key == 'ionosphere':
        return fs + 8*max(1, math.ceil(d/2000)) + 20*abs(f-1)
    if key == 'duct':
        return fs + 3 + 0.005*d + 20*abs(f-3)
    if key == 'ground':
        exponent = -math.inf if d == 0 else math.log10(0.03) + math.log10(d) + f/2
        ground = math.inf if exponent > 308 else 10**exponent
        return fs + ground + 10*abs(f-math.log10(0.3))
    return fs + 35 + 0.02*d + 20*abs(f-3)


def mean_loss_db(losses):
    if not losses:
        return math.inf
    best = min(losses)
    if not math.isfinite(best):
        return math.inf
    return best-10*math.log10(sum(10**(-(v-best)/10) for v in losses)/len(losses))


def integer_log_samples(bounds, n):
    first, last = bounds
    if last is not None and last-first+1 <= n:
        return [math.log10(f) for f in range(first, last+1)]
    a = math.log10(first)
    b = math.log10(last) if last is not None else math.inf
    # Above 2**53, one-Hz differences are below float resolution; retain log approximation.
    samples = log_samples(a, b, n)
    return [math.log10(max(first, min(last if last is not None else 2**53, round(10**v))))
            if v < math.log10(2**53) else v for v in samples]

def adaptive_band_loss(lo, hi, orders, modes, distance_km, integer_bounds=None):
    return _cached_band_loss(lo, hi, tuple(orders), tuple(modes), distance_km, integer_bounds)


@lru_cache(maxsize=512)
def _cached_band_loss(lo, hi, orders, modes, distance_km, integer_bounds):
    # Bounded refinement; shared across identical group calculations.
    previous = None
    stable = 0
    for n in (17, 34, 68, 136, 272):
        samples = log_samples(lo, hi, n) if integer_bounds is None else integer_log_samples(integer_bounds, n)
        current = mean_loss_db([path_loss_db(mode, f+h, distance_km)
                                for f in samples for h in orders for mode in modes])
        if integer_bounds is not None and integer_bounds[1] is not None and integer_bounds[1]-integer_bounds[0]+1 <= n:
            return current
        close = previous is not None and (current == previous or (math.isfinite(current) and
                math.isfinite(previous) and abs(current-previous) <= 0.025))
        stable = stable+1 if close else 0
        if stable >= 2:
            return current
        previous = current
    return previous


def long_range_loss(settings, group, distance_km=0.0):
    """Loss function for every nonnegative distance; default is the upper-power envelope."""
    modes = [key for key in ('ionosphere','duct','ground','troposcatter') if settings[key]]
    if not modes:
        return 0.0
    if group is None:
        return math.inf
    orders = harmonic_logs(group.harmonics)
    losses = []
    # Radio-path model: electromagnetic bands only.
    for _, name, lo, hi in BANDS[1:34]:
        if name not in group.active:
            continue
        a = math.log10(lo) if lo else -math.inf
        b = math.log10(hi) if hi is not None else math.inf
        bounds = None if group.continuous.get() else integer_band_bounds(name, lo, hi)
        band = adaptive_band_loss(a, b, orders, modes, distance_km, bounds)
        losses.extend([band]*len(group.signs(name)))
    return mean_loss_db(losses)


def long_range_gain(settings, group=None, distance_km=0.0):
    loss = long_range_loss(settings, group, distance_km)
    return 10**(-loss/10)


ANGLE_STEP = 5
ANGLE_BINS = 360 // ANGLE_STEP


def diffraction_sector(width, wavelength, center):
    # Integrate the continuous forward diffraction kernel over a display sector.
    lo, hi = max(-90, center-ANGLE_STEP/2), min(90, center+ANGLE_STEP/2)
    if hi <= lo:
        return 0.0
    previous = None
    for n in (3, 9, 27):
        value = (hi-lo)/n * sum(strip_diffraction(width, wavelength,
                    abs(lo+(i+0.5)*(hi-lo)/n))[0] for i in range(n))
        if previous is not None and abs(value-previous) <= 1e-4*max(1e-12, value, previous):
            return value
        previous = value
    return previous


def propagation_bins(settings, details, transmission, reflection, group=None, loss=None):
    """Relative power integrated/approximated in equal display sectors."""
    bins = ANGLE_BINS
    power = [0.0] * bins
    layers = settings['layers'] if settings['transmission'] else 0
    reflect = reflection if settings['reflection'] else 0
    transmit = transmission if layers else 1 - reflect
    scatter = float(details['scattering']) / 100 if settings['scattering'] else 0
    shift = float(details['refraction']) / ANGLE_STEP if settings['refraction'] else 0
    kernel = [(0, 1.0)]
    if settings['diffraction'] and not settings['omni']:
        if details.get('diffraction_mode') == AUTO_DIFFRACTION:
            width, wavelength = AUTO_WIDTH_RATIO, 1.0
        else:
            width = float(details['obstacle_width'])
            wavelength = float(details['diffraction_wavelength'])
        limit = 90 // ANGLE_STEP
        samples = [(i, diffraction_sector(width, wavelength, i*ANGLE_STEP)) for i in range(-limit, limit+1)]
        total = sum(weight for _, weight in samples)
        kernel = [(i, weight / total) for i, weight in samples]

    directions = range(bins) if settings['omni'] else (0,)
    def send(amount, turn):
        if not amount:
            return
        if settings['omni']:
            for i in range(bins):
                power[i] += amount/bins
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

    if layers == '∞':
        # Infinite-layer limit; reflected power is separate from direct transmission.
        send(1.0 if transmit == 1.0 else 0.0, 0)
        pool = min(1.0, reflect / (1.0-transmit)) if transmit < 1.0 else 0.0
    else:
        send(transmit ** max(1, layers), 0)
        pool = reflect * sum(transmit ** i for i in range(max(1, layers)))
    # Turns repeat every nine reflections (40 degree step).
    # Sum each geometric series without expanding individual reflections.
    if pool and 0 < reflect < 1:
        turn_step = 40 // ANGLE_STEP
        period = bins // math.gcd(bins, turn_step)
        denominator = sum(reflect**j for j in range(period))
        log_r = math.log(reflect)
        bounces = settings['bounces']
        infinite = bounces == '∞'
        for j in range(period if infinite else min(period, bounces)):
            fraction = 1.0 if infinite else -math.expm1(period*((bounces - 1 - j)//period + 1)*log_r)
            amount = pool * reflect**j * fraction / denominator
            send(amount, bins//2 + turn_step*j)
    gain = long_range_gain(settings, group) if loss is None else 10**(-loss/10)
    # Duty is an explicit time-average assumption, not a time-domain waveform.
    duty = group.duty_percent.get()/100 if group is not None else 1.0
    return [value * gain * duty for value in power]


def material_search_key(value):
    import unicodedata
    value = unicodedata.normalize('NFKC', value).casefold()
    return ''.join(chr(ord(ch)-96) if 'ァ' <= ch <= 'ヶ' else ch for ch in value).replace("うぃるす","ういるす")


MATERIAL_GROUP_LABELS = ('G1 水分子', 'G2 水分子', 'G3 水分子', 'G4 金属・鉱物・土・建材', 'G5 プラスチック', 'G6 色材・着色剤', 'G7 食材', 'G8 植物', 'G9 人体・動物', 'G10 有害生物・有害物質')


class MaterialGroupPanel(ttk.Frame):
    def __init__(self, parent, owner, index, settings):
        super().__init__(parent, padding=2)
        self.owner=owner
        self.index=index
        self.body_settings=settings
        self.build_body_panel(self)

    def persist(self):
        self.owner.material_group_states[self.index]=self.body_settings
        self.owner.body_settings={'model':'g1_g10_hazards','material_groups':self.owner.material_group_states}
        if len(self.owner.material_panels) == len(MATERIAL_GROUP_LABELS):
            self.owner.persist()

    def build_body_panel(self, parent):
        self.material_names=list(dict.fromkeys(self.body_settings.get('materials',[])))
        self.folder_map=dict(self.body_settings.get('folder_map',{}))
        self.closed_folders=set(self.body_settings.get('closed_folders',[]))
        self.merge_aliases=dict(self.body_settings.get('merge_aliases',{}))
        old=self.body_settings
        self.body_enabled=tk.BooleanVar(value=bool(old.get('enabled',True)))
        self.common_rates=normalize_material_rates(old.get('common_rates',{}))
        detail_path = self.owner.path.with_name('wave_details_food_g7.json' if self.index == 6 else 'wave_details_water_g%d.json' % (self.index+1))
        if self.index == 9:
            detail_path = self.owner.path.with_name('wave_details_hazards_g10.json')
        elif self.index >= 7:
            detail_path = self.owner.path.with_name(f'wave_details_life_g{self.index+1}.json')
        self.wave_detail_path = detail_path
        raw_details = old.get('wave_details', {})
        try:
            if detail_path.exists():
                raw_details = json.loads(detail_path.read_text(encoding='utf-8'))
            elif self.index == 4 and self.owner.migrating_water_groups:
                old_path = detail_path.with_name('wave_details_g5.json')
                if old_path.exists():
                    raw_details = json.loads(old_path.read_text(encoding='utf-8'))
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
        rate_panel = ttk.LabelFrame(parent, text=f'{MATERIAL_GROUP_LABELS[self.index]}｜透過設定', padding=6)
        rate_panel.pack(fill='x', pady=(0, 4))
        ttk.Checkbutton(rate_panel, text=f'G{self.index+1} を有効', variable=self.body_enabled,
                        command=self.apply_body).pack(anchor='w', pady=(0, 4))
        ratebar = ttk.Frame(rate_panel)
        ratebar.pack(fill='x')
        self.edit_rates={k:tk.StringVar(value=self.common_rates[k]) for k in ('transmission','absorption','reflection')}
        for j,(k,label) in enumerate(zip(self.edit_rates,('透過%','吸収%','反射%'))):
            cell=ttk.Frame(ratebar)
            cell.grid(row=0,column=j,sticky='ew',padx=3)
            ratebar.columnconfigure(j,weight=1)
            ttk.Label(cell,text=label).pack(side='left',padx=3)
            add_adjust_buttons(cell,lambda delta,key=k:self.adjust_rate(key,delta))
            entry=ttk.Entry(cell,textvariable=self.edit_rates[k],width=7)
            entry.pack(side='left',fill='x',expand=True)
            entry.bind('<Return>',self.edit_rate_changed)
            entry.bind('<FocusOut>',self.edit_rate_changed)
        controls=ttk.Frame(parent); controls.pack(fill='x',pady=2)
        query=self.owner.material_search
        ttk.Label(controls,text='全グループを検索').pack(side='left',padx=(0,4))
        ttk.Entry(controls,textvariable=query,width=16).pack(side='left',fill='x',expand=True)
        ttk.Button(controls,text='クリア',command=lambda:query.set('')).pack(side='left',padx=4)
        self.material_count=tk.StringVar()
        ttk.Label(controls,textvariable=self.material_count).pack(side='left',padx=8)
        self.body_result=tk.StringVar()
        ttk.Label(parent,text='実測・周波数依存なし。実際の透過・安全性は予測不可。').pack(side='bottom',anchor='w')
        ttk.Label(parent,textvariable=self.body_result,justify='left').pack(side='bottom',anchor='w',pady=1)
        outer=ttk.Frame(parent); outer.pack(fill='both',expand=True)
        self.material_tree=ttk.Treeview(outer,show='tree',selectmode='extended',height=3)
        scroll=ttk.Scrollbar(outer,orient='vertical',command=self.material_tree.yview)
        scroll.pack(side='right',fill='y'); self.material_tree.pack(fill='both',expand=True)
        self.material_tree.configure(yscrollcommand=scroll.set)
        self.material_tree.column('#0',width=130,minwidth=65,stretch=True)
        self.material_tree.bind('<<TreeviewOpen>>',lambda e:self.folder_open(True))
        self.material_tree.bind('<<TreeviewClose>>',lambda e:self.folder_open(False))
        editor=ttk.Frame(parent); editor.pack(fill='x',before=outer)
        self.edit_name=tk.StringVar(value='物質を選択')
        ttk.Label(editor,textvariable=self.edit_name).grid(row=0,column=0,columnspan=3,sticky='w')
        self.loading_editor=False
        for j in range(3): editor.columnconfigure(j,weight=1)
        self.material_tree.bind('<<TreeviewSelect>>',self.select_material)
        self._body_job=None
        self._rate_job=None
        self._edited_rate=None
        for k,field in self.edit_rates.items():
            field.trace_add('write',lambda *_,key=k:self.schedule_rate_change(key))
        self.filter_materials()
        self.apply_body()
        if getattr(self, '_wave_detail_save_error', None):
            self.body_result.set('回折設定を保存できません：' + self._wave_detail_save_error)

    WAVE_DETAILS = (('scattering','散乱率 (%)','0',0,100),('refraction','屈折角 (°)','0',-180,180),('diffraction','回折強度 (%)','0',0,100),('reemission','再放射率 (%)','0',0,100),('resonance','共振倍率','1',0,None))

    DIFFRACTION_FIELDS = (
        ('obstacle_width', '障害物幅 (m)', WIDE_DIFFRACTION_PRESET['obstacle_width']),
        ('diffraction_wavelength', '波長 (m)', WIDE_DIFFRACTION_PRESET['diffraction_wavelength']),
        ('diffraction_angle', '観測角 (°)', WIDE_DIFFRACTION_PRESET['diffraction_angle']),
    )

    @staticmethod
    def infinite_resonance(value):
        return isinstance(value, str) and value.strip().lower() in ('∞', '無限大', 'inf', '+inf', 'infinity', '+infinity')

    @classmethod
    def normalize_wave_details(cls, values):
        values = values if isinstance(values, dict) else {}
        result = {}
        for key, label, default, lo, hi in cls.WAVE_DETAILS:
            if key == 'resonance' and cls.infinite_resonance(values.get(key, default)):
                result[key] = '∞'
                continue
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
        for i, (key, label, initial) in enumerate(definitions + list(self.DIFFRACTION_FIELDS)):
            row = i if i < len(definitions) else i + 2
            labels[key] = ttk.Label(form, text=label)
            labels[key].grid(row=row, column=0, sticky='w', padx=2, pady=1)
            fields[key] = tk.StringVar(value=self.wave_details[key])
            entries[key] = ttk.Frame(form)
            add_adjust_buttons(entries[key], lambda d, k=key, default=initial:
                               step_wave_value(fields[k], k, default, d))
            if key == 'resonance':
                ttk.Button(entries[key], text='∞', width=2, command=lambda: fields['resonance'].set('∞')).pack(side='left')
            ttk.Entry(entries[key], textvariable=fields[key], width=7).pack(side='left',fill='x',expand=True)
            entries[key].grid(row=row, column=1, sticky='ew', padx=2, pady=1)
        mode = tk.StringVar(value=self.wave_details['diffraction_mode'])
        ttk.Label(form, text='回折方式').grid(row=6, column=0, sticky='w', padx=2)
        ttk.Combobox(form, textvariable=mode, values=DIFFRACTION_MODES, state='readonly', width=14).grid(row=6, column=1, sticky='ew', padx=2, pady=1)
        result = tk.StringVar()
        ttk.Label(form, textvariable=result, wraplength=250, justify='left').grid(row=11, columnspan=2, sticky='w', padx=2, pady=5)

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

        status = tk.StringVar(value='変更時に自動保存')
        ttk.Label(form,textvariable=status,wraplength=150).grid(row=12,column=0,sticky='w')
        updating = False

        def save(*_, reset_all=False):
            if updating:
                return
            preview()
            try:
                for key,label,default,lo,hi in self.WAVE_DETAILS:
                    if key == 'diffraction' and mode.get() != DIFFRACTION_MODES[0]:
                        continue
                    if key == 'resonance' and self.infinite_resonance(fields[key].get()):
                        continue
                    v = Decimal(fields[key].get())
                    if not v.is_finite() or v < lo or (hi is not None and v > hi):
                        raise ValueError(label)
                if mode.get() in DIFFRACTION_MODES[1:3]:
                    width = float(fields['obstacle_width'].get()) if mode.get() == DIFFRACTION_MODES[1] else 1
                    strip_diffraction(width, float(fields['diffraction_wavelength'].get()), float(fields['diffraction_angle'].get()))
            except (InvalidOperation, ValueError, OverflowError):
                status.set('未保存・入力範囲を確認してください')
                return
            next_details = self.normalize_wave_details({
                **self.wave_details,
                **{k: v.get() for k, v in fields.items() if reset_all or entries[k].grid_info()},
                'diffraction_mode': mode.get(),
                'wide_diffraction_preset_v1': True,
                'auto_diffraction_v1': True,
            })
            try:
                self.write_wave_details(next_details)
            except OSError as exc:
                status.set('保存できません：' + str(exc))
                return
            self.wave_saved = True
            self.wave_details = next_details
            self.body_settings['wave_details'] = dict(next_details)
            refresh = getattr(self, '_refresh_propagation', None)
            if refresh:
                refresh()
            status.set('この端末に自動保存済み')

        def populate(values):
            nonlocal updating
            updating = True
            try:
                for key, field in fields.items():
                    field.set(values[key])
                mode.set(values['diffraction_mode'])
            finally:
                updating = False
            preview()

        def reset():
            defaults = {k: default for k, _, default in definitions + list(self.DIFFRACTION_FIELDS)}
            defaults['diffraction_mode'] = WIDE_DIFFRACTION_PRESET['diffraction_mode']
            populate(defaults)
            save(reset_all=True)

        ttk.Button(form,text='初期値',command=reset).grid(row=12,column=1,pady=3)
        for field in [mode, *fields.values()]:
            field.trace_add('write', save)
        preview()

        def sync_wave_fields():
            populate(self.wave_details)
            status.set('クラウドから受信済み')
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
            if key == 'resonance' and cls.infinite_resonance(values.get(key)):
                row[key] = '∞'
                continue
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
        controls.grid(row=0, column=0, sticky='nw', padx=2)
        detail = ttk.Frame(parent)
        detail.grid(row=0, column=1, sticky='new', padx=4)
        parent.columnconfigure(1, weight=1)
        plot = ttk.Frame(parent)
        plot.grid(row=0, column=2, sticky='n')
        # Wrap columns when the window is narrow or the display scale is high.
        layout = 3
        def fit_columns(event):
            nonlocal layout
            pair = controls.winfo_reqwidth() + detail.winfo_reqwidth() + 12
            columns = 1 if event.width < pair else 2 if event.width < pair + plot.winfo_reqwidth() else 3
            if columns == layout:
                return
            layout = columns
            detail.grid_configure(row=int(columns == 1), column=int(columns > 1))
            plot.grid_configure(row=3-columns, column=2 if columns == 3 else 0,
                                columnspan=2 if columns == 2 else 1)
        parent.bind('<Configure>', fit_columns, add='+')
        settings = self.wave_details['propagation']
        flags = {key: tk.BooleanVar(value=settings[key]) for key, _ in PROPAGATION_FLAGS}
        visible_flags = tuple(pair for pair in PROPAGATION_FLAGS if pair not in INDOOR_KEYS and pair not in TISSUE_MODE_KEYS)
        for i, (key, label) in enumerate(visible_flags):
            row, col = divmod(i+1, 2)
            ttk.Checkbutton(controls, text='空間伝搬を有効' if key == 'enabled' else label,
                            variable=flags[key]).grid(row=row, column=col if i else 0, columnspan=1 if i else 2, sticky='w')
        counts = {}
        start = len(visible_flags)//2 + 1
        for row, (key, label, values) in enumerate((('layers','層数',(*range(1,11), '∞')),('bounces','最大反射回数',BOUNCE_PRESETS)), start):
            line = ttk.Frame(controls)
            line.grid(row=row,column=0,columnspan=2,sticky='ew',pady=2)
            ttk.Label(line, text=label, width=13).pack(side='left')
            counts[key] = tk.StringVar(value=str(settings[key]))
            add_adjust_buttons(line, lambda d, k=key, choices=values: step_count(counts[k], choices, d))
            ttk.Combobox(line, textvariable=counts[key], values=values,
                         state='readonly', width=14).pack(side='left')
        ttk.Label(controls, text='全帯域・全距離（指定なし）').grid(row=start+2,column=0,columnspan=2,sticky='w')
        self.build_wave_details(detail)
        canvas = tk.Canvas(plot, width=122, height=106, background='#f3f6f9', highlightthickness=0)
        canvas.pack(pady=(3, 0))
        summary = tk.StringVar()
        ttk.Label(plot, textvariable=summary, wraplength=146).pack(fill='x', pady=2)
        surface_canvas = tk.Canvas(plot, width=146, height=72, background='#f3f6f9', highlightthickness=0)
        surface_canvas.pack()
        def show_building():
            dialog = tk.Toplevel(parent)
            dialog.title('建物内部・閉鎖空間（学習用）')
            ttk.Label(dialog,text='空洞・閉鎖空間・隙間・構造体・側路・多層境界・反射・共鳴・固体と空気の結合・分岐・三次元伝搬の参照図。',wraplength=340).pack(padx=8,pady=4)
            cv = tk.Canvas(dialog,width=320,height=196,background='#f3f6f9',highlightthickness=0)
            cv.pack(padx=8,pady=4)
            cv.create_polygon(10,38,160,9,310,38,fill='',outline='#64748b',width=2)
            for rect in ((20,38,300,168),(20,38,300,62),(20,142,300,168),(161,62,176,142),(229,78,300,142)):
                cv.create_rectangle(*rect,outline='#64748b',width=2)
            cv.create_line(229,110,300,110,fill='#64748b')
            for label,x,y in (('天井裏',160,51),('室内',85,96),('壁内',168,73),('押し入れ',264,95),('床下',160,155)):
                cv.create_text(x,y,text=label,fill='#334155')
            for key,label,x,color in (('building_sound','音波',20,'#087780'),('building_light','電磁波',160,'#7c3aed')):
                active = self.wave_details['propagation'][key]
                cv.create_text(x,184,anchor='w',text=label+('：表示ON' if active else '：OFF'),fill=color if active else '#64748b')
            ttk.Label(dialog,text='実際の到達・経路・強度は未計算。',wraplength=340).pack(pady=4)
        ttk.Button(plot,text='建物断面（学習用）',command=show_building).pack(pady=2)
        def show_indoor():
            dialog = tk.Toplevel(parent)
            dialog.title('閉鎖空間伝搬：9モードの独立試算')
            ttk.Label(dialog,text='学習用の無次元配分。均等配分、各段で半分保持・1/4移行・1/4消散を3段反復。全モード共通の仮定です。実際の建物・周波数別の伝搬率や作用は計算しません。既存の伝搬計算とは独立です。',wraplength=560).pack(padx=8,pady=5)
            tabs = ttk.Notebook(dialog)
            tabs.pack(fill='both',expand=True,padx=8,pady=4)
            reports = {}
            for kind,title in INDOOR_KINDS:
                tab = ttk.Frame(tabs,padding=5)
                tabs.add(tab,text=title)
                ttk.Checkbutton(tab,text=title+'：仮想試算を有効',variable=flags[f'indoor_{kind}']).pack(anchor='w')
                checks = ttk.Frame(tab)
                checks.pack(fill='x')
                for i,(key,label) in enumerate(INDOOR_MODES):
                    ttk.Checkbutton(checks,text=label,variable=flags[f'indoor_{kind}_{key}']).grid(row=i//2,column=i%2,sticky='w')
                report = ttk.Treeview(tab,columns=('mode','transfer','loss','stored'),show='headings',height=9)
                for col,label,width in (('mode','モード',170),('transfer','仮想移行',85),('loss','仮想消散',85),('stored','保持',85)):
                    report.heading(col,text=label)
                    report.column(col,width=width,anchor='center')
                report.pack(fill='both',expand=True,pady=3)
                total = tk.StringVar(master=dialog)
                ttk.Label(tab,textvariable=total,wraplength=550).pack(anchor='w')
                reports[kind] = (report,total)
            def refresh_indoor(*_):
                config = {key: var.get() for key,var in flags.items()}
                for kind,(report,total) in reports.items():
                    rows = indoor_budget(config,kind)
                    report.delete(*report.get_children())
                    for label,on,transfer,loss,stored,unused in rows:
                        report.insert('','end',values=(label,f'{transfer:.2%}' if on else 'OFF',f'{loss:.2%}' if on else '—',f'{stored:.2%}' if on else '—'))
                    t,l,s,u = (sum(row[i] for row in rows) for i in range(2,6))
                    total.set(f'移行 {t:.2%}／消散 {l:.2%}／保持 {s:.2%}／未配分 {u:.2%}（合計100%）')
            keys = [f'indoor_{kind}' for kind,_ in INDOOR_KINDS] + [key for key,_ in INDOOR_KEYS]
            traces = [(flags[key],flags[key].trace_add('write',refresh_indoor)) for key in keys]
            def cleanup(event):
                if event.widget is dialog:
                    for var,trace in traces:
                        var.trace_remove('write',trace)
            dialog.bind('<Destroy>',cleanup,add='+')
            refresh_indoor()
        ttk.Button(plot,text='閉鎖空間モード試算',command=show_indoor).pack(pady=2)
        def show_tissue_reference():
            dialog = tk.Toplevel(parent)
            dialog.title('人体組織の伝搬現象（学習用）')
            ttk.Label(dialog,text=TISSUE_REFERENCE_NOTE,wraplength=550).pack(padx=8,pady=5)
            tabs = ttk.Notebook(dialog)
            tabs.pack(fill='both',expand=True,padx=8,pady=4)
            for kind,title,index in (('sound','音波',1),('light','電磁波',2)):
                tab = ttk.Frame(tabs,padding=6)
                tabs.add(tab,text=title)
                var = flags[f'tissue_{kind}_reference']
                ttk.Checkbutton(tab,text=title+'：学習表示',variable=var).pack(anchor='w')
                table = ttk.Treeview(tab,columns=('tissue','phenomenon'),show='headings',height=7)
                table.heading('tissue',text='組織')
                table.heading('phenomenon',text='関連する物理現象')
                table.column('tissue',width=140)
                table.column('phenomenon',width=370)
                table.pack(fill='both',expand=True,pady=4)
                def refresh(*_, v=var, t=table, i=index):
                    t.delete(*t.get_children())
                    if v.get():
                        for row in TISSUE_REFERENCE:
                            t.insert('','end',values=(row[0],row[i]))
                trace = var.trace_add('write',refresh)
                def cleanup(event,v=var,tr=trace):
                    if event.widget is dialog:
                        v.trace_remove('write',tr)
                dialog.bind('<Destroy>',cleanup,add='+')
                refresh()
            ttk.Label(dialog,text='共通する現象：反射・屈折・散乱・吸収・減衰。吸収に伴う発熱や組織損傷の可能性にも注意。',wraplength=550).pack(padx=8,pady=4)
        ttk.Button(plot,text='人体組織（学習用）',command=show_tissue_reference).pack(pady=2)
        def show_tissue_modes():
            dialog = tk.Toplevel(parent)
            dialog.title('人体組織：関連する仮想媒質の伝搬試算')
            ttk.Label(dialog,text=TISSUE_MODE_NOTE,wraplength=570).pack(padx=8,pady=5)
            ttk.Label(dialog,text='反射・散乱・吸収・その他の減衰は各段の入射量の各10%（ONの場合）。残りを直進・屈折・変換に分類し、合計を次段に渡す。',wraplength=570).pack(padx=8,pady=2)
            tabs = ttk.Notebook(dialog)
            tabs.pack(fill='both',expand=True,padx=8,pady=4)
            reports = {}
            for kind,title in INDOOR_KINDS:
                tab = ttk.Frame(tabs,padding=5)
                tabs.add(tab,text=title)
                ttk.Checkbutton(tab,text=title+'：学習モード有効',variable=flags[f'tissue_{kind}_mode']).pack(anchor='w')
                checks = ttk.Frame(tab)
                checks.pack(fill='x')
                for i,(key,label,description) in enumerate(TISSUE_MODES):
                    ttk.Checkbutton(checks,text=label,variable=flags[f'tissue_{kind}_mode_{key}']).grid(row=i//2,column=i%2,sticky='w')
                output = tk.StringVar(master=dialog)
                ttk.Label(tab,textvariable=output,wraplength=550,justify='left').pack(fill='x',pady=5)
                reports[kind] = output
            def refresh_modes(*_):
                for kind,output in reports.items():
                    active = flags[f'tissue_{kind}_mode'].get()
                    rows = [(label,description) for key,label,description in TISSUE_MODES if active and flags[f'tissue_{kind}_mode_{key}'].get()]
                    config = {key: var.get() for key,var in flags.items()}
                    budget = abstract_layer_budget(config,kind)
                    lines = [str(len(rows))+'/'+str(len(TISSUE_MODES))+'項目']
                    if not budget:
                        lines.append('試算 OFF')
                    for i,r in enumerate(budget):
                        incoming,reflected,scattered,absorbed,loss,direct,refracted,converted,remaining = r
                        lines.append(f'架空媒質 {chr(65+i)}：入射 {incoming:.2%}／次段 {remaining:.2%}')
                        lines.append(f' 反射 {reflected:.2%}／散乱 {scattered:.2%}／吸収 {absorbed:.2%}／その他の減衰 {loss:.2%}')
                        lines.append(f' 直進 {direct:.2%}／屈折 {refracted:.2%}／変換 {converted:.2%}')
                    if budget:
                        loss = sum(sum(r[1:5]) for r in budget)
                        lines.append(f'仮想収支：次段へ {budget[-1][-1]:.2%}／反射等 {loss:.2%}（合計100%）')
                    output.set('\n'.join(lines))
            keys = [f'tissue_{kind}_mode' for kind,_ in INDOOR_KINDS] + [key for key,_ in TISSUE_MODE_KEYS]
            traces = [(flags[key],flags[key].trace_add('write',refresh_modes)) for key in keys]
            def cleanup_modes(event):
                if event.widget is dialog:
                    for var,trace in traces:
                        var.trace_remove('write',trace)
            dialog.bind('<Destroy>',cleanup_modes,add='+')
            refresh_modes()
        ttk.Button(plot,text='人体組織モード設定',command=show_tissue_modes).pack(pady=2)
        ttk.Label(plot, text='表面・境界面・曲面・角部・導波路・散乱・再放射の模式図。伝搬率は未計算。', wraplength=146).pack(fill='x')
        def render_surface(settings):
            surface_canvas.delete('all')
            surface_canvas.create_line(8,51,8,14,110,14,134,51,fill='#8b9098',width=4,smooth=False)
            for key,color,y,label in (('surface_sound','#087780',22,'音波'),('surface_light','#7c3aed',30,'光・電磁波')):
                active = settings[key]
                surface_canvas.create_text(13,y+32,text=label+('：模式' if active else '：OFF'),anchor='w',fill=color,font=('TkDefaultFont',8))
                if active:
                    surface_canvas.create_line(17+y-22,49,17+y-22,y,110,y,126-y+22,49,fill=color,width=2)
        pending = None
        updating = False
        def render():
            settings = self.wave_details['propagation']
            render_surface(settings)
            canvas.delete('all')
            cx, cy, radius = 58, 53, 43
            canvas.create_oval(cx-radius, cy-radius, cx+radius, cy+radius, outline='#9aa8b7')
            canvas.create_text(cx+radius+9, cy, text='0°', fill='#233044')
            if not settings['enabled']:
                summary.set('空間伝搬 OFF')
                return
            t = float(self.common_rates['transmission']) / 100
            r = float(self.common_rates['reflection']) / 100
            group = self.owner.groups[0] if self.owner.groups else None
            loss = long_range_loss(settings, group)
            power = propagation_bins(settings, self.wave_details, t, r, group, loss)
            scale = max(power, default=0)
            if self.body_enabled.get() and scale:
                for i, value in enumerate(power):
                    if value <= 0:
                        continue
                    angle = math.radians(i*ANGLE_STEP)
                    distance = radius * math.sqrt(value / scale)
                    canvas.create_line(cx, cy, cx+distance*math.cos(angle), cy-distance*math.sin(angle), fill='#0a6880', width=2)
            total = sum(power) if self.body_enabled.get() else 0
            maximum = power.index(scale)
            peak = f'｜最大 {maximum*ANGLE_STEP}°・{scale:.2%}' if total else ''
            static = '｜0Hz 静的（別処理）' if group and STATIC_BAND in group.active else ''
            remote = any(settings[key] for key in ('ionosphere','duct','ground','troposcatter'))
            label = (f'{loss:.1f}～∞ dB' if remote else f'{loss:.1f} dB') if math.isfinite(loss) else '対象なし／極限'
            summary.set(f'仮想時間平均到達率上限 {total*100:.3e}%{peak}｜非干渉・数値近似・全距離損失 {label}{static}')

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
            updated.update({key: '∞' if var.get() == '∞' else int(var.get()) for key, var in counts.items()})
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

    def filter_materials(self, query=''):
        tree=self.material_tree
        tree.delete(*tree.get_children())
        self.row_names={}
        self.folder_rows={}
        q=material_search_key(query.strip())
        self.search_active=bool(q)
        visible=0
        grouped={}
        for name in self.material_names:
            folder=self.folder_map.get(name,'未分類')
            if not q or q in material_search_key(name) or q in material_search_key(folder):
                grouped.setdefault(folder,[]).append(name)
        for folder, names in grouped.items():
            parent=tree.insert('', 'end',text=f'{folder} ({len(names)})',
                               open=bool(q) or folder not in self.closed_folders)
            self.folder_rows[parent]=folder
            for name in names:
                self.row_names[tree.insert(parent,'end',text=name)]=name
            visible+=len(names)
        self.select_material()
        self.material_count.set(f'{visible}/{len(self.material_names)}項目・仮想計算')

    def select_material(self,event=None):
        sel=self.material_tree.selection(); self.editing=self.row_names.get(sel[0]) if sel else None
        names=self.selected_names() if sel else []
        self.loading_editor=True
        try:
            self.edit_name.set(self.editing if len(names)==1 and self.editing else f'{len(names)}件選択' if names else '物質・分類を選択')
        finally: self.loading_editor=False

    def schedule_rate_change(self,key):
        if self.loading_editor: return
        self._edited_rate=key
        if self._rate_job is not None: self.after_cancel(self._rate_job)
        self._rate_job=self.after(600,self.edit_rate_changed)

    def adjust_rate(self,key,delta):
        self.edit_rate_changed()
        value=Decimal(self.common_rates[key])+delta
        self.set_rate(key,max(Decimal(0),min(Decimal(100),value)))

    def edit_rate_changed(self,*args):
        if self._rate_job is not None:
            self.after_cancel(self._rate_job); self._rate_job=None
        if self.loading_editor or self._edited_rate is None: return
        key=self._edited_rate
        try:
            value=Decimal(self.edit_rates[key].get().strip().replace(',','.'))
            if not value.is_finite() or not 0 <= value <= 100: raise ValueError
        except (InvalidOperation,ValueError):
            self.body_result.set('0〜100%の数値を入力してください（未適用）')
            return
        self.set_rate(key,value)

    def set_rate(self,key,value):
        # Preserve absorption when editing reflection, using transmission as the balance.
        other='transmission' if key=='absorption' else 'absorption'
        kept=min(Decimal(self.common_rates[other]),100-value)
        t=value if key=='transmission' else kept if key=='absorption' else 100-value-kept
        a=value if key=='absorption' else kept
        updated=derived_material_rates(t,a)
        if updated is None: return
        self.loading_editor=True
        try:
            self._edited_rate=None
            for k,v in updated.items():
                if self.edit_rates[k].get()!=v:self.edit_rates[k].set(v)
        finally:
            self.loading_editor=False
        self.common_rates=updated
        self.apply_body()

    def folder_open(self,opened):
        if self.search_active: return
        f=self.folder_rows.get(self.material_tree.focus())
        if f:
            was_closed=f in self.closed_folders
            if opened: self.closed_folders.discard(f)
            else: self.closed_folders.add(f)
            if was_closed==opened: self.schedule_body()

    def selected_names(self):
        selected=set(self.material_tree.selection())
        folders={self.folder_rows[i] for i in selected if i in self.folder_rows}
        names={self.row_names[i] for i in selected if i in self.row_names}
        return [n for n in self.material_names if n in names or self.folder_map.get(n) in folders]

    def schedule_body(self,*args):
        if self._body_job is not None: self.after_cancel(self._body_job)
        self._body_job=self.after(400,self.apply_body)

    def apply_body(self):
        self._body_job=None
        try:
            names=self.material_names
            self.body_settings=dict(
                enabled=bool(self.body_enabled.get()),materials=list(names),
                common_rates=dict(self.common_rates),folder_map=self.folder_map,
                closed_folders=sorted(self.closed_folders),merge_aliases=self.merge_aliases,
                wave_details=dict(self.wave_details))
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
    # Validate migrated data without deleting prior sources.
    body = json.loads(path.read_text(encoding='utf-8'))['body_settings']
    if body.get('model') != 'g1_g10_hazards' or len(body['material_groups']) != len(MATERIAL_GROUP_LABELS):
        raise ValueError('移行後の設定を確認できません')
    # Keep prior state and wave-detail files as recovery data.



SKY_FIELDS = (
    ('mhz', '短波周波数 (MHz)', 10, 3, 30),
    ('height', '仮想反射高度 (km)', 300, 90, 450),
    ('angle', '仰角 (°)', 10, 1, 89),
    ('critical', '垂直臨界周波数 (MHz)', 6, 1, 15),
    ('hops', 'ホップ数', 3, 1, 8),
    ('ion', '電離層損失 (dB/回)', 3, 0, 60),
    ('ground', '地表反射損失 (dB/回)', 2, 0, 60),
)

def sky_settings(raw=None):
    result = {}
    for key, label, default, lo, hi in SKY_FIELDS:
        value = raw.get(key, default) if isinstance(raw, dict) else default
        if type(value) not in (float,int) or not lo <= value <= hi or (key=='hops' and int(value)!=value):
            raise ValueError(f'{label} は {lo}〜{hi} の範囲で入力してください')
        result[key] = int(value) if key=='hops' else value
    return result


def sky_path(cfg):
    # Virtual spherical shell, secant-law cutoff and cumulative path spreading.
    radius = 6371.0
    elevation = math.radians(cfg['angle'])
    incidence = math.asin(radius*math.cos(elevation)/(radius+cfg['height']))
    limit = cfg['critical']/math.cos(incidence)
    surface = 2*radius*(math.pi/2-elevation-incidence)
    length = 2*((radius+cfg['height'])*math.cos(incidence)-radius*math.sin(elevation))
    rows = []
    if cfg['mhz'] <= limit:
        for n in range(1,cfg['hops']+1):
            loss = 20*math.log10(4*math.pi*length*n*cfg['mhz']/0.299792458)
            rows.append((n,surface*n,length*n,loss+n*cfg['ion']+(n-1)*cfg['ground']))
    return limit, rows


class DualApp(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title(f'XWAV v{APP_VERSION}｜周波数登録 試験版（仮想）')
        screen_width = self.winfo_screenwidth()
        width = min(screen_width, max(800, screen_width//2-20))
        self.geometry(f'{width}x{max(500,self.winfo_screenheight()-100)}+{max(0, screen_width-width)}+0')
        self.minsize(min(800, screen_width), 500)
        self.groups=[]
        self.path=DATA / 'em_material_g1_g10_hazards.json'
        source=next((DATA / name for name in (self.path.name,'em_material_g1_g9_life.json','em_material_g1_g10_life.json','em_material_g1_g7_food.json','em_material_g1_g6_water.json','em_material_g1_g10_water.json','em_material_g5_g8.json','em_material_g5_g7.json',*LEGACY_STATES) if (DATA / name).exists()),None)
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
        self.body_settings = dict(data.get('body_settings', {}))
        if self.body_settings.get('model') not in ('g5_g7','g5_g8','g1_g10_water','g1_g6_water','g1_g7_food','g1_g10_life','g1_g9_life','g1_g10_hazards') and not self.body_settings.get('world_catalog_v2'): self.body_settings = {}
        self.migrating_water_groups = self.body_settings.get('model') not in ('g1_g10_water','g1_g6_water','g1_g7_food','g1_g10_life','g1_g9_life','g1_g10_hazards')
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
        sky_tab=ttk.Frame(tabs,padding=8)
        tabs.add(sky_tab,text='電離層伝搬')
        try:
            self.sky=sky_settings(data.get('skywave'))
        except ValueError:
            self.sky=sky_settings()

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
        panel=App(panels,states[0],self)
        self.groups.append(panel)
        panel.grid(row=0,column=0,sticky='nsew')
        panels.columnconfigure(0,weight=1)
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
        other=ttk.LabelFrame(left,text='その他の波（参照・仮想分類）',padding=2)
        other.pack(fill='both',expand=True)
        ttk.Label(other,text='名称の参照分類。物理的な周波数・作用は未設定。親分類と下位分類は重複します。',wraplength=290).pack(anchor='w')
        self.shared_other=self.make_shared_table(other)
        self.shared_other.configure(height=5)
        self.shared_parent=self.make_shared_table(em)
        self.shared_sound=self.make_shared_table(sound)
        self.shared_sound.configure(height=7)
        self.shared_parent.configure(height=10)
        self.rebuild_shared()
        self.build_body_panel(body_tab)
        self.build_sky(sky_tab)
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
        water={
            "水": ["水分子（H₂O）"],
            "安定同位体の水": ["半重水（HDO）","重水（D₂O）","酸素17水（H₂¹⁷O）","酸素18水（H₂¹⁸O）","酸素17半重水（HD¹⁷O）","酸素18半重水（HD¹⁸O）","酸素17重水（D₂¹⁷O）","酸素18重水（D₂¹⁸O）"],
            "水の状態": ["液体の水","氷（固体の水）","水蒸気（気体の水）"],
            "放射性同位体の水": ["トリチウム水（HTO）","重水素・トリチウム水（DTO）","二トリチウム水（T₂O）","酸素17トリチウム水（HT¹⁷O）","酸素17重水素・トリチウム水（DT¹⁷O）","酸素17二トリチウム水（T₂¹⁷O）","酸素18トリチウム水（HT¹⁸O）","酸素18重水素・トリチウム水（DT¹⁸O）","酸素18二トリチウム水（T₂¹⁸O）"],
            "水の核スピン・分子集合体": ["オルト水","パラ水","水二量体","水三量体","水クラスター","水四量体","水五量体","水六量体","水七量体","水八量体"],
            "水の特殊な状態": ["過冷却水","過熱水","超臨界水","結合水","自由水","水和水","吸着水"],
            "氷の結晶相": ["氷Ih","氷Ic","氷II","氷III","氷IV","氷V","氷VI","氷VII","氷VIII","氷IX","氷X","氷XI","氷XII","氷XIII","氷XIV","氷XV","氷XVI","氷XVII","氷XVIII","氷XIX","氷XX","氷XXI","氷XXII"],
            "非晶質氷": ["低密度アモルファス氷（LDA）","高密度アモルファス氷（HDA）","超高密度アモルファス氷（VHDA）","中密度アモルファス氷（MDA）"],
            "自然界の水・混合物": ["淡水","河川水","湖水","池水","海水","深層海水","汽水","地下水","井戸水","湧き水","雨水","雪（天然）","霧（液滴）","雲（液滴・氷晶）","露","温泉水","硫黄泉","炭酸泉","塩化物泉","炭酸水素塩泉","硫酸塩泉","土壌水","土壌毛管水","土壌重力水","土壌吸着水","氷河融水"],
            "人体・生物の水系混合物": ["細胞内液","細胞外液","組織液","血液","血漿","血清","リンパ液","唾液","胃液","腸液","膵液","胆汁","汗","涙","鼻水","皮脂を含む乳化液","尿","関節滑液","脳脊髄液","眼房水","硝子体","樹液","道管液","師管液"],
            "水溶液・水系混合物": ["食塩水","生理食塩水","電解質水溶液","ミネラル水","硬水","軟水","炭酸水","水素水","酸素水","糖水","ブドウ糖水溶液","ショ糖水溶液","酸性水","アルカリ性水","エタノール水溶液","アンモニア水","タンパク質水溶液","乳化液（水系）","コロイド分散液（水系）","懸濁液（水系）","緩衝液（水系）","リン酸緩衝生理食塩水（PBS）"],
            "精製・処理水": ["純水","超純水","蒸留水","RO水（逆浸透膜処理水）","脱イオン水","ろ過水"],
            "生活・農業・産業用水": ["水道水","風呂水","洗濯水","生活排水","下水","工業排水","農業用水","灌漑水","水耕栽培養液","冷却水","ボイラー水","再生水","消火用水"],
            "食品・飲料の水系混合物": ["牛乳","果汁","清涼飲料水","スポーツ飲料","お茶","コーヒー","スープ","だし汁","豆乳","経口補水液"],
            "水由来のイオン": ["ヒドロニウムイオン（H₃O⁺）","水酸化物イオン（OH⁻）"],
            "水に関連する活性酸素種": ["ヒドロキシルラジカル（•OH）","過酸化水素（H₂O₂）"],
            "界面と閉じ込めの水": ["界面水","表面水膜","ナノ閉じ込め水","気液界面の水","油水界面の水","金属表面の水","ガラス表面の水"],
            "水和構造": ["第一水和殻","第二水和殻","イオン水和クラスター","ナトリウムイオンの水和水","カリウムイオンの水和水","カルシウムイオンの水和水","マグネシウムイオンの水和水","塩化物イオンの水和水"],
            "生体分子と膜の水": ["タンパク質水和水","DNA水和水","RNA水和水","細胞膜界面水","コラーゲン水和水","多糖類の水和水"],
            "微生物に関連する水": ["細菌細胞内水","細胞壁の水和水","バイオフィルム内水","酵母細胞内水"],
            "材料内部の水": ["紙の繊維間の水","木材の細胞壁内の水","木材の細胞内腔の水","綿繊維内部の水","合成繊維内部の水","コンクリートの毛細管水","セメント硬化体のゲル水","ハイドロゲル内の水","粘土鉱物の層間水","ゼオライトの細孔内の水"],
            "結晶水と包接水和物": ["結晶水","石膏の結晶水","硫酸銅五水和物の結晶水","クラスレート水和物","メタンハイドレート","二酸化炭素ハイドレート"],
            "低次元の氷と水": ["二次元氷","カーボンナノチューブ内の水","カーボンナノチューブ内の氷"],
        }
        metals_and_materials={
            "アルカリ金属": ["リチウム（Li）","ナトリウム（Na）","カリウム（K）","ルビジウム（Rb）","セシウム（Cs）","フランシウム（Fr）"],
            "アルカリ土類金属など": ["ベリリウム（Be）","マグネシウム（Mg）","カルシウム（Ca）","ストロンチウム（Sr）","バリウム（Ba）","ラジウム（Ra）"],
            "第4周期の金属": ["スカンジウム（Sc）","チタン（Ti）","バナジウム（V）","クロム（Cr）","マンガン（Mn）","鉄（Fe）","コバルト（Co）","ニッケル（Ni）","銅（Cu）","亜鉛（Zn）"],
            "第5周期の金属": ["イットリウム（Y）","ジルコニウム（Zr）","ニオブ（Nb）","モリブデン（Mo）","テクネチウム（Tc）","ルテニウム（Ru）","ロジウム（Rh）","パラジウム（Pd）","銀（Ag）","カドミウム（Cd）"],
            "第6周期の金属": ["ハフニウム（Hf）","タンタル（Ta）","タングステン（W）","レニウム（Re）","オスミウム（Os）","イリジウム（Ir）","白金（プラチナ・Pt）","金（Au）","水銀（Hg）"],
            "典型金属": ["アルミニウム（Al）","ガリウム（Ga）","インジウム（In）","スズ（錫・Sn）","タリウム（Tl）","鉛（Pb）","ビスマス（Bi）"],
            "ランタノイド": ["ランタン（La）","セリウム（Ce）","プラセオジム（Pr）","ネオジム（Nd）","プロメチウム（Pm）","サマリウム（Sm）","ユウロピウム（Eu）","ガドリニウム（Gd）","テルビウム（Tb）","ジスプロシウム（Dy）","ホルミウム（Ho）","エルビウム（Er）","ツリウム（Tm）","イッテルビウム（Yb）","ルテチウム（Lu）"],
            "鉄鋼・鋳鉄": ["純鉄","軟鋼","中炭素鋼","高炭素鋼","ケイ素鋼","耐候性鋼","快削鋼","浸炭鋼","ばね鋼","軸受鋼","高速度工具鋼","低合金鋼","クロム鋼","クロムモリブデン鋼","ニッケルクロム鋼","灰鋳鉄","白鋳鉄","可鍛鋳鉄","球状黒鉛鋳鉄","黒皮鋼板","磨き鋼板","ほうろう用鋼板","アルミキルド鋼","極低炭素鋼（IF鋼）","高張力鋼","超高張力鋼","複相鋼","オーステンパ球状黒鉛鋳鉄","バーミキュラ鋳鉄","高クロム鋳鉄","ねずみ鋳鉄（FC150）","高炭素鋼線","ピアノ線","硬鋼線","軟鋼線"],
            "銅合金": ["黄銅（真鍮）","丹銅","快削黄銅","ネーバル黄銅","青銅（ブロンズ）","リン青銅","アルミ青銅","ケイ素青銅","砲金","白銅","洋白","ベリリウム銅","クロム銅","ジルコニウム銅","コルソン合金","無酸素銅","タフピッチ銅","鉛フリー黄銅","耐脱亜鉛黄銅","高力黄銅","鍛造用黄銅","シリコン黄銅","錫入り黄銅","マンガン青銅","ニッケルアルミ青銅","鉛青銅","クロムジルコニウム銅","チタン銅","銀入り銅","テルル銅","硫黄快削銅","ジルコニウム入り無酸素銅","キュプロニッケル90/10","キュプロニッケル70/30"],
            "軽合金": ["ジュラルミン","超ジュラルミン","超々ジュラルミン","シルミン","アルミリチウム合金","マグネシウムリチウム合金","チタン合金（Ti-6Al-4V）","チタン合金（Ti-3Al-2.5V）","ニッケルチタン（形状記憶合金）","チタンアルミナイド"],
            "貴金属合金": ["18金イエローゴールド","18金ピンクゴールド","18金ホワイトゴールド","14金","10金","スターリングシルバー（Ag925）","コインシルバー（Ag900）","プラチナ950","プラチナ900","プラチナ850","金銀パラジウム合金","白金イリジウム合金"],
            "耐熱・電気・磁性合金": ["ニクロム","コンスタンタン","マンガニン","インバー","スーパーインバー","コバール","パーマロイ","センダスト","アルニコ","ネオジム鉄ホウ素","サマリウムコバルト","鉄クロムアルミ合金","コバルトクロム合金","モネル400","インコネル600","インコネル625","インコネル718","ハステロイC-276"],
            "低融点合金・はんだ": ["錫鉛共晶はんだ","錫銀銅はんだ（SAC305）","錫銅はんだ","錫ビスマスはんだ","インジウム錫はんだ","ガリウムインジウム共晶合金","ガリンスタン","ピューター","ホワイトメタル","亜鉛合金（Zamak3）","亜鉛合金（Zamak5）"],
            "表面処理鋼板": ["ブリキ","トタン","ガルバリウム鋼板","アルミめっき鋼板","ニッケルめっき鋼板","クロムめっき鋼板"],
            "ステンレス鋼": ["SUS201","SUS202","SUS301","SUS303","SUS304","SUS304L","SUS304H","SUS305","SUS309S","SUS310S","SUS316","SUS316L","SUS316Ti","SUS317L","SUS321","SUS347","SUS329J4L","SUS403","SUS405","SUS410","SUS416","SUS420J1","SUS420J2","SUS430","SUS430F","SUS434","SUS436L","SUS440C","SUS444","SUS630","SUS631","SUS301L","SUS304J1","SUS304N1","SUS304N2","SUS305J1","SUS316N","SUS316LN","SUS317","SUSXM7","SUS329J3L","SUS410S","SUS420F","SUS430LX","SUS436J1L","SUS445J1","SUS447J1","SUS631J1"],
            "アルミニウム・合金展伸材": ["A1050","A1060","A1070","A1085","A1100","A1200","A2011","A2014","A2017","A2024","A2219","A3003","A3004","A3104","A3105","A4032","A4043","A5005","A5052","A5056","A5083","A5154","A5182","A5454","A5754","A6005C","A6061","A6063","A6082","A6N01","A7003","A7050","A7075","A7N01","A8021","A8079"],
            "機械構造用炭素鋼": ["S10C","S15C","S20C","S25C","S30C","S35C","S40C","S45C","S50C","S55C","S58C"],
            "鋼材・鋳物の規格": ["SS400","SS490","SM400A","SM490A","SPCC","SPHC","SCM415","SCM420","SCM435","SCM440","SCr420","SNCM439","SUJ2","SKD11","SKD61","SKH51","SKS3","SUP9","FC200","FC250","FCD450","FCD600"],
            "マグネシウム合金": ["AZ31B","AZ61A","AZ80A","AZ91D","AM50A","AM60B","ZK60A","WE43","WE54"],
            "銅・銅合金の規格": ["C1020","C1100","C1220","C1720","C2600","C2680","C2700","C2801","C3604","C4640","C5102","C5191","C5210","C6191","C6801","C7025","C7150","C7521","C7541","C7701"],
            "アルミニウム鋳物合金": ["AC1A","AC1B","AC2A","AC2B","AC3A","AC4A","AC4B","AC4C","AC4CH","AC4D","AC5A","AC7A","AC8A","AC8B","AC8C","AC9A","AC9B"],
            "アルミダイカスト合金": ["ADC1","ADC3","ADC5","ADC6","ADC10","ADC10Z","ADC12","ADC12Z","ADC14"],
            "アルミ合金の組成系": ["アルミマンガン合金","アルミマグネシウム合金","アルミマグネシウムケイ素合金","アルミ銅合金","アルミ亜鉛マグネシウム合金","アルミケイ素銅合金","アルミケイ素マグネシウム合金","アルミ鉄合金"],
            "ステンレス鋼の組織": ["オーステナイト系ステンレス","フェライト系ステンレス","マルテンサイト系ステンレス","二相系ステンレス","析出硬化系ステンレス"],
            "めっき・表面合金": ["溶融亜鉛めっき鋼板","電気亜鉛めっき鋼板","合金化溶融亜鉛めっき鋼板","亜鉛アルミマグネシウム合金めっき鋼板","錫めっき銅","ニッケルめっき銅","銀めっき銅","錫めっき黄銅","クロムめっき黄銅","ニッケルリン合金","金コバルト合金","パラジウムニッケル合金"],
            "複合金属・クラッド材": ["ステンレス・アルミ二層材","ステンレス・アルミ・ステンレス三層材","ステンレス・銅・ステンレス三層材","鉄・ステンレスクラッド材","銅クラッドアルミ線","銅クラッド鋼線","ニッケルクラッド銅線"],
            "電気接点・抵抗材": ["銀ニッケル","銀酸化錫","銀タングステン","銅タングステン","銀銅共晶合金","ニッケル鉄合金","銅マンガン合金","銅ニッケル亜鉛抵抗合金"],
            "宝飾・眼鏡用合金": ["9金","22金","14金ホワイトゴールド","14金ピンクゴールド","シルバー950","ブリタニアシルバー（Ag958）","シルバー800","プラチナ999","プラチナルテニウム合金","プラチナコバルト合金","βチタン","チタンニオブ合金","チタンパラジウム合金"],
            "亜鉛・錫合金": ["Zamak2","Zamak7","ZA-8","ZA-12","ZA-27","錫アンチモン合金","錫銀合金","錫亜鉛合金","錫銅ニッケル合金","錫銀銅はんだ（SAC0307）","錫銀銅はんだ（SAC405）"],
            "鉄・マンガン・クロム鉱石": ["鉄鉱石","赤鉄鉱（ヘマタイト）","磁鉄鉱（マグネタイト）","褐鉄鉱","針鉄鉱","菱鉄鉱","砂鉄","チタン鉄鉱","マンガン鉱石","軟マンガン鉱","菱マンガン鉱","クロム鉄鉱"],
            "非鉄金属・貴金属の鉱石": ["銅鉱石","黄銅鉱","斑銅鉱","輝銅鉱","赤銅鉱","孔雀石","藍銅鉱","鉛鉱石","方鉛鉱","亜鉛鉱石","閃亜鉛鉱","菱亜鉛鉱","ボーキサイト","ニッケル鉱石","ペントランド鉱","錫石","金鉱石","銀鉱石","砂金","砂白金"],
            "その他の鉱石・鉱物": ["輝水鉛鉱","灰重石","鉄マンガン重石","金紅石（ルチル）","鋭錐石","リチア輝石","リチア雲母","モナズ石","ジルコン","ベリル","黄鉄鉱","硫黄","石墨（グラファイト）","ダイヤモンド","岩塩","蛍石","燐灰石","重晶石","石膏"],
            "造岩鉱物・結晶": ["石英（クォーツ）","水晶","長石","正長石","斜長石","微斜長石","曹長石","灰長石","雲母（マイカ）","白雲母","黒雲母","金雲母","角閃石","輝石","かんらん石","方解石","あられ石","苦灰石","ざくろ石","電気石","緑泥石","蛇紋石","滑石（タルク）","沸石（ゼオライト）","鋼玉（コランダム）","めのう","玉髄","オパール"],
            "火成岩": ["花崗岩（御影石）","閃緑岩","斑れい岩","かんらん岩","花崗閃緑岩","玄武岩","安山岩","流紋岩","石英安山岩","黒曜石","軽石","スコリア","溶岩"],
            "堆積岩・変成岩": ["砂岩","泥岩","礫岩","頁岩","石灰岩","ドロマイト岩","チャート","凝灰岩","凝灰角礫岩","珪藻岩","石炭","大理石（結晶質石灰岩）","粘板岩（スレート）","千枚岩","片岩","片麻岩","珪岩","角閃岩","蛇紋岩","ホルンフェルス"],
            "土・土壌": ["土（つち・土壌）","表土","心土","腐植土","腐葉土","黒土","黒ボク土","赤土","黄土","褐色森林土","灰色低地土","グライ土","水田土","畑土","沖積土","洪積土","火山灰土","関東ローム","真砂土","砂質土","粘性土","砂土","壌土","砂壌土","埴壌土","埴土","泥炭","泥","シルト","ヘドロ","凍土"],
            "粘土・窯業原料": ["粘土","カオリン（カオリナイト）","ベントナイト","モンモリロナイト","イライト","ハロイサイト","アロフェン","蛙目粘土","木節粘土","陶土","磁土","耐火粘土","酸性白土","活性白土","珪藻土","陶石"],
            "園芸土・土壌資材": ["赤玉土","鹿沼土","日向土","砂利入り培養土","山野草用土","荒木田土","川砂","桐生砂","富士砂","矢作砂","ピートモス","パーライト","バーミキュライト","燻炭","硬質赤玉土","ハイドロボール","苦土石灰"],
            "砂・砂利・骨材": ["砂","海砂","山砂","陸砂","珪砂","砕砂","細砂","粗砂","砂利","礫","玉砂利","川砂利","砕石","単粒度砕石","粒度調整砕石","クラッシャーラン","再生砕石","石粉","石灰石粉","細骨材","粗骨材","人工軽量骨材","再生骨材","高炉スラグ骨材"],
            "アスファルト・結合材": ["天然アスファルト","石油アスファルト（ビチューメン）","ストレートアスファルト","ブローンアスファルト","ポリマー改質アスファルト","高粘度改質アスファルト","ゴム改質アスファルト","アスファルト乳剤","改質アスファルト乳剤"],
            "アスファルト舗装・混合物": ["アスファルト混合物（アスファルトコンクリート）","密粒度アスファルト混合物","細粒度アスファルト混合物","粗粒度アスファルト混合物","開粒度アスファルト混合物","ポーラスアスファルト（排水性舗装）","砕石マスチックアスファルト（SMA）","グースアスファルト","再生アスファルト混合物","常温アスファルト混合物","中温化アスファルト混合物","カラーアスファルト混合物","アスファルト安定処理材"],
            "セメント・コンクリート": ["セメント","普通ポルトランドセメント","早強ポルトランドセメント","白色ポルトランドセメント","高炉セメント","フライアッシュセメント","セメントペースト","モルタル","樹脂モルタル","コンクリート","鉄筋コンクリート（RC）","無筋コンクリート","軽量コンクリート","気泡コンクリート（ALC）","透水性コンクリート","繊維補強コンクリート","再生コンクリート","インターロッキングブロック"],
            "石材・無機建材": ["大谷石","十和田石","飛石","人造石","テラゾー","レンガ（煉瓦）","耐火レンガ","陶器","磁器","せっ器","瓦","陶磁器タイル","石膏ボード","けい酸カルシウム板","繊維強化セメント板","漆喰（しっくい）","土壁","三和土（たたき）","生石灰","消石灰","板ガラス","強化ガラス","ガラス繊維","グラスウール","ロックウール"],
        }
        plastics={
            "ポリエチレン（PE）": ["低密度ポリエチレン（LDPE）","直鎖状低密度ポリエチレン（LLDPE）","高密度ポリエチレン（HDPE）","中密度ポリエチレン（MDPE）","超低密度ポリエチレン（VLDPE）","超高分子量ポリエチレン（UHMWPE）","架橋ポリエチレン（PEX）","塩素化ポリエチレン（CPE）","メタロセンポリエチレン","耐熱ポリエチレン（PE-RT）"],
            "ポリプロピレン・その他オレフィン": ["ホモポリプロピレン（PP）","ランダムPP","ブロックPP","アイソタクチックPP","シンジオタクチックPP","アタクチックPP","ポリブテン-1（PB-1）","ポリメチルペンテン（PMP）","環状オレフィンポリマー（COP）","環状オレフィンコポリマー（COC）","ポリイソブチレン"],
            "エチレン共重合体": ["エチレン酢酸ビニル（EVA）","エチレンアクリル酸（EAA）","エチレンメタクリル酸（EMAA）","エチレンアクリル酸メチル（EMA）","エチレンアクリル酸エチル（EEA）","エチレンアクリル酸ブチル（EBA）","エチレンビニルアルコール（EVOH）","アイオノマー"],
            "ビニル系": ["硬質ポリ塩化ビニル（PVC・塩ビ）","軟質PVC","耐衝撃性硬質塩ビ（HI-PVC）","塩素化塩ビ（CPVC）","ポリ塩化ビニリデン（PVDC）","ポリ酢酸ビニル（PVAc）","ポリビニルアルコール（PVA）","ポリビニルブチラール（PVB）","ポリビニルホルマール","ポリビニルピロリドン（PVP）"],
            "スチレン系": ["汎用ポリスチレン（GPPS）","耐衝撃性ポリスチレン（HIPS）","シンジオタクチックポリスチレン（SPS）","AS樹脂（SAN）","ABS樹脂","透明ABS","耐熱ABS","ASA樹脂","AES樹脂","MBS樹脂","MS樹脂","スチレン無水マレイン酸（SMA）"],
            "アクリル系・透明樹脂": ["ポリメタクリル酸メチル（PMMA・アクリル）","耐衝撃アクリル","ポリメタクリル酸エチル（PEMA）","ポリアクリル酸メチル","ポリアクリル酸ブチル","ポリアクリロニトリル（PAN）","ポリアクリルアミド","ポリアクリル酸ナトリウム","ポリカーボネート（PC）","脂環式ポリカーボネート","ポリチオウレタン"],
            "ポリエステル": ["ポリエチレンテレフタレート（PET）","非晶性PET（A-PET）","結晶性PET（C-PET）","グリコール変性PET（PETG）","ポリブチレンテレフタレート（PBT）","ポリトリメチレンテレフタレート（PTT）","ポリエチレンナフタレート（PEN）","ポリブチレンナフタレート（PBN）","ポリエチレンフラノエート（PEF）","PCT樹脂","PCTG樹脂","液晶ポリエステル（LCP）"],
            "ポリアミド（ナイロン）": ["ナイロン6（PA6）","ナイロン66（PA66）","ナイロン11（PA11）","ナイロン12（PA12）","ナイロン46（PA46）","ナイロン56（PA56）","ナイロン610（PA610）","ナイロン612（PA612）","ナイロン1010（PA1010）","ナイロン1012（PA1012）","PA6T","PA9T","PA10T","PA12T","PAMXD6","PA6I","透明ナイロン","MCナイロン"],
            "エンジニアリングプラスチック": ["ポリアセタール（POM・ホモポリマー）","ポリアセタール（POM・コポリマー）","ポリフェニレンエーテル（PPE）","変性PPE","ポリフェニレンサルファイド（PPS）","ポリスルホン（PSU）","ポリエーテルスルホン（PESU）","ポリフェニルスルホン（PPSU）","ポリアリレート（PAR）","ポリケトン（PK）","ポリエーテルエーテルケトン（PEEK）","ポリエーテルケトン（PEK）","ポリエーテルケトンケトン（PEKK）","ポリイミド（PI）","ポリアミドイミド（PAI）","ポリエーテルイミド（PEI）","ポリベンズイミダゾール（PBI）"],
            "フッ素樹脂": ["ポリテトラフルオロエチレン（PTFE）","延伸PTFE（ePTFE）","PFA樹脂","FEP樹脂","ETFE樹脂","ECTFE樹脂","ポリクロロトリフルオロエチレン（PCTFE）","ポリフッ化ビニリデン（PVDF）","ポリフッ化ビニル（PVF）","非晶質フッ素樹脂","THV樹脂"],
            "熱硬化性樹脂": ["フェノール樹脂（ベークライト）","ユリア樹脂","メラミン樹脂","不飽和ポリエステル樹脂","ビニルエステル樹脂","フラン樹脂","シリコーン樹脂","ポリウレタン樹脂","ポリウレア樹脂","シアネートエステル樹脂","ビスマレイミド樹脂","ベンゾオキサジン樹脂","ジアリルフタレート樹脂","アルキド樹脂"],
            "エポキシ樹脂": ["ビスフェノールA型エポキシ","ビスフェノールF型エポキシ","ノボラック型エポキシ","脂環式エポキシ","グリシジルアミン型エポキシ","ビフェニル型エポキシ","水添エポキシ"],
            "熱可塑性エラストマー（TPE）": ["ポリエステル系TPU","ポリエーテル系TPU","ポリカーボネート系TPU","オレフィン系TPO","動的架橋型TPV","ポリエステル系TPC","ポリアミド系TPA","ポリエーテルブロックアミド（PEBA）","SBS樹脂","SIS樹脂","SEBS樹脂","SEPS樹脂","SEEPS樹脂"],
            "植物由来・生分解性樹脂": ["ポリ乳酸（PLA）","PLLA","PDLA","ステレオコンプレックスPLA","ポリグリコール酸（PGA）","PLGA","ポリカプロラクトン（PCL）","ポリブチレンサクシネート（PBS）","PBSA","PBAT","ポリヒドロキシアルカン酸（PHA）","PHB","PHBV","PHBH","熱可塑性デンプン（TPS）","バイオPE","バイオPET"],
            "セルロース系": ["セルロイド","酢酸セルロース（CA）","三酢酸セルロース（TAC）","酢酸酪酸セルロース（CAB）","酢酸プロピオン酸セルロース（CAP）","エチルセルロース","再生セルロースフィルム（セロハン）"],
            "発泡プラスチック": ["発泡スチロール（EPS）","押出法ポリスチレンフォーム（XPS）","発泡ポリプロピレン（EPP）","発泡ポリエチレン（EPE）","発泡EVA","発泡塩ビ","軟質ウレタンフォーム","硬質ウレタンフォーム","低反発ウレタン","メラミンフォーム","フェノールフォーム","ポリイソシアヌレートフォーム","発泡TPU"],
            "ポリマーアロイ": ["PC/ABS","PC/PBT","PC/PET","PC/ASA","PA/ABS","PPE/PA","PPE/PS","PBT/ABS","PET/PBT","PVC/ABS"],
            "複合材料": ["ガラス繊維強化プラスチック（GFRP）","炭素繊維強化プラスチック（CFRP）","アラミド繊維強化プラスチック（AFRP）","木粉樹脂複合材（WPC）","紙基材フェノール積層板","ガラスエポキシ積層板（FR-4）","タルク充填PP","炭酸カルシウム充填PP","導電性ABS","導電性PP"],
            "ビニル・オレフィン系樹脂": ["高分子量ポリエチレン（HMWPE）","超低密度ポリエチレン（ULDPE）","発泡用高溶融張力PP（HMS-PP）","無水マレイン酸変性PP","無水マレイン酸変性PE","酸変性EVA","エチレン酢酸ビニルエマルション（VAE）","塩化ビニル酢酸ビニル共重合体","塩化ビニル塩化ビニリデン共重合体","エチレン塩化ビニル共重合体","ポリビニルアセタール","ポリビニルエーテル"],
            "アクリル・メタクリル樹脂": ["ポリアクリル酸","ポリアクリル酸エチル","ポリアクリル酸2-エチルヘキシル","ポリメタクリル酸","ポリメタクリル酸ブチル","ポリメタクリル酸イソブチル","ポリメタクリル酸シクロヘキシル","ポリメタクリル酸ヒドロキシエチル","アクリルシリコーン樹脂","スチレンアクリル樹脂","アクリルウレタン樹脂","アクリル変性エポキシ樹脂"],
            "ポリエステル・ポリアミド": ["非晶性コポリエステル","飽和ポリエステル樹脂","ポリエステルイミド","ポリグリコール変性ポリエステル","ポリブチレンセバケート","ポリエチレンサクシネート","ポリブチレンアジペート","ポリアミド4","ポリアミド410","ポリアミド612共重合体","共重合ナイロン6/66","共重合ナイロン6/66/12","ダイマー酸ポリアミド"],
            "ゴム・エラストマー": ["天然ゴム（NR）","スチレンブタジエンゴム（SBR）","ブタジエンゴム（BR）","イソプレンゴム（IR）","ニトリルゴム（NBR）","水素化ニトリルゴム（HNBR）","クロロプレンゴム（CR）","ブチルゴム（IIR）","塩素化ブチルゴム","臭素化ブチルゴム","エチレンプロピレンゴム（EPM）","エチレンプロピレンジエンゴム（EPDM）","アクリルゴム（ACM）","エチレンアクリルゴム（AEM）","フッ素ゴム（FKM）","フッ素シリコーンゴム（FVMQ）","エピクロロヒドリンゴム（ECO）","ウレタンゴム","多硫化ゴム","塩素化ポリエチレンゴム"],
            "シリコーン・変性樹脂": ["ポリジメチルシロキサン（PDMS）","メチルビニルシリコーンゴム（VMQ）","メチルフェニルシリコーン樹脂","シリコーンレジン（MQ型）","シリコーン変性アクリル樹脂","シリル末端ポリエーテル","シリル末端ポリウレタン","液状シリコーンゴム（LSR）","室温硬化シリコーンゴム（RTV）"],
            "ウレタン系樹脂": ["ポリエーテル系ポリウレタン","ポリエステル系ポリウレタン","ポリカーボネート系ポリウレタン","脂肪族ポリウレタン","芳香族ポリウレタン","水性ポリウレタン分散体（PUD）","ポリウレタンウレア","架橋型ポリウレタン"],
            "接着剤・水性接着樹脂": ["酢酸ビニル樹脂系接着剤（木工用ボンド）","EVAエマルション系接着剤","アクリルエマルション系接着剤","水性ビニルウレタン系接着剤","水性ポリウレタン系接着剤","ポリビニルアルコール系接着剤（液体のり）","ポリビニルピロリドン系接着剤（スティックのり）","スチレンアクリル系接着剤","クロロプレンラテックス系接着剤","SBRラテックス系接着剤","天然ゴムラテックス系接着剤"],
            "接着剤・天然高分子": ["デンプンのり","米のり","小麦デンプンのり","トウモロコシデンプンのり","変性デンプン接着剤","デキストリンのり","アラビアゴムのり","カゼイン接着剤","にかわ","ゼラチン接着剤","魚膠","大豆タンパク接着剤","メチルセルロースのり","カルボキシメチルセルロースのり","ヒドロキシエチルセルロースのり"],
            "接着剤・瞬間接着剤": ["メチルシアノアクリレート","エチルシアノアクリレート","ブチルシアノアクリレート","オクチルシアノアクリレート","メトキシエチルシアノアクリレート","エトキシエチルシアノアクリレート","ゴム強化シアノアクリレート"],
            "接着剤・反応硬化型": ["一液エポキシ接着剤","二液エポキシ接着剤","ゴム変性エポキシ接着剤","ウレタン変性エポキシ接着剤","湿気硬化型ウレタン接着剤","二液ウレタン接着剤","構造用アクリル接着剤（SGA）","メタクリル酸メチル系接着剤（MMA）","嫌気性アクリル接着剤（ねじ固定剤）","変成シリコーン接着剤","弾性シリコーン接着剤","レゾルシノール樹脂接着剤","フェノール樹脂接着剤","メラミンユリア樹脂接着剤"],
            "接着剤・光硬化樹脂": ["UV硬化型アクリル接着剤","UV硬化型エポキシ接着剤","ウレタンアクリレート","エポキシアクリレート","ポリエステルアクリレート","ポリエーテルアクリレート","シリコーンアクリレート","可視光硬化型メタクリレート樹脂","チオールエン樹脂"],
            "接着剤・溶剤型": ["クロロプレンゴム系接着剤","ニトリルゴム系接着剤","天然ゴム系接着剤","SBS系接着剤","溶剤型ポリウレタン接着剤","塩化ビニル樹脂系接着剤","ポリスチレン系接着剤","酢酸ビニル溶剤系接着剤","セルロース系接着剤"],
            "接着剤・ホットメルト": ["EVA系ホットメルト（グルーガン用）","ポリアミド系ホットメルト","ポリエステル系ホットメルト","ポリオレフィン系ホットメルト","ポリウレタン系反応性ホットメルト（PUR）","熱可塑性ウレタン系ホットメルト","メタロセン系ホットメルト","非晶性ポリアルファオレフィン（APAO）","SIS系ホットメルト","SBS系ホットメルト"],
            "粘着剤・テープ用樹脂": ["天然ゴム系粘着剤","合成ゴム系粘着剤","アクリル系粘着剤","水分散型アクリル粘着剤","溶剤型アクリル粘着剤","UV架橋アクリル粘着剤","シリコーン系粘着剤","ウレタン系粘着剤","ブチルゴム系粘着剤","ポリイソブチレン系粘着剤","SIS系粘着剤","SEBS系粘着剤","アクリルゲル粘着剤","シリコーンゲル粘着剤"],
            "粘着付与樹脂": ["ロジン（松脂）","水添ロジン","不均化ロジン","ロジンエステル","重合ロジン","テルペン樹脂","テルペンフェノール樹脂","C5石油樹脂","C9石油樹脂","C5/C9共重合石油樹脂","水添石油樹脂","クマロンインデン樹脂"],
            "シーリング材・充填樹脂": ["シリコーンシーラント","変成シリコーンシーラント","ポリウレタンシーラント","アクリルシーラント","ポリサルファイドシーラント","ブチル系シーラント","エポキシパテ","ポリエステルパテ","アクリルパテ"],
            "可塑剤・柔軟化成分": ["クエン酸トリエチル","アセチルクエン酸トリブチル（ATBC）","アジピン酸ジオクチル（DOA）","セバシン酸ジブチル（DBS）","テレフタル酸ジオクチル（DOTP）","フタル酸ジイソノニル（DINP）","トリメリット酸トリオクチル（TOTM）","エポキシ化大豆油","ポリエステル系可塑剤"],
            "樹脂用充填材・補強材": ["炭酸カルシウム","タルク","カオリン","マイカ","シリカ","ウォラストナイト","硫酸バリウム","ガラスビーズ","中空ガラス球","ガラス短繊維","炭素短繊維","セルロースナノファイバー","木粉","竹粉","グラファイト","導電性カーボンブラック"],
            "樹脂用安定剤・加工助剤": ["ヒンダードフェノール系酸化防止剤","リン系酸化防止剤","ヒンダードアミン系光安定剤（HALS）","ベンゾトリアゾール系紫外線吸収剤","トリアジン系紫外線吸収剤","ステアリン酸亜鉛","ステアリン酸カルシウム","エルカ酸アミド","オレイン酸アミド","ポリエチレンワックス","パラフィンワックス","シリコーンオイル"],
        }
        colorants={
            "染料・染着方式": ["直接染料","反応染料","酸性染料","塩基性染料（カチオン染料）","分散染料","建染染料（バット染料）","硫化染料","ナフトール染料（アゾイック染料）","媒染染料","酸性媒染染料","含金属染料","酸化染料","蛍光染料"],
            "染料・化学構造": ["モノアゾ染料","ジスアゾ染料","ポリアゾ染料","アントラキノン染料","インジゴイド染料","フタロシアニン染料","キノフタロン染料","キサンテン染料","トリアリールメタン染料","オキサジン染料","チアジン染料","メチン染料","アゾメチン染料","ペリレン染料","ニトロ染料","クマリン染料"],
            "綿・麻用の反応染料": ["ビニルスルホン系反応染料","モノクロロトリアジン系反応染料","ジクロロトリアジン系反応染料","フルオロトリアジン系反応染料","二官能反応染料","異種二官能反応染料"],
            "デニム・濃色用染料": ["合成インディゴ（Vat Blue 1）","インジルビン","チオインジゴ","インダンスロンブルー（Vat Blue 4）","硫化ブラック（Sulphur Black 1）","硫化ブルー","硫化ブラウン","硫化オリーブ"],
            "天然染料・植物色素": ["藍（天然インディゴ）","茜（アリザリン）","プルプリン","紅花（カルタミン）","蘇芳（ブラジレイン）","紫根（シコニン）","ウコン（クルクミン）","クチナシ（クロシン）","キハダ（ベルベリン）","ログウッド（ヘマテイン）","玉ねぎ外皮（ケルセチン）","柿渋（カキタンニン）","栗渋","五倍子タンニン","没食子酸","エンジュ（ルチン）","ヘナ（ローソン）","ヤシャブシ","ザクロ果皮","ミロバラン"],
            "天然染料・動物色素": ["コチニール（カルミン酸）","ラック色素（ラッカイン酸）","貝紫（ジブロモインジゴ）","ケルメス酸"],
            "無機顔料": ["酸化チタン（チタン白）","酸化亜鉛（亜鉛華）","カーボンブラック","ベンガラ（赤色酸化鉄）","黄色酸化鉄","黒色酸化鉄","群青（ウルトラマリン）","紺青（プルシアンブルー）","酸化クロムグリーン","コバルトブルー","ビスマスバナデートイエロー"],
            "有機顔料": ["フタロシアニンブルー","フタロシアニングリーン","キナクリドンマゼンタ","キナクリドンレッド","ジオキサジンバイオレット","ジアリライドイエロー","ハンザイエロー","ベンズイミダゾロンイエロー","イソインドリノンイエロー","ナフトールレッド","ペリレンレッド","ペリレンマルーン","ピロールレッド（DPP）","アントラキノンレッド"],
            "蛍光塗料・蛍光プリント用樹脂": ["水性アクリル蛍光塗料","水性ウレタン蛍光塗料","蛍光ラバープリントインク","蛍光プラスチゾルインク","蛍光シリコーンインク","蛍光昇華転写インク","蛍光顔料分散ペースト"],
            "昼光蛍光顔料": ["蛍光レモンイエロー","蛍光イエローグリーン","蛍光グリーン","蛍光オレンジ","蛍光レッド","蛍光ピンク","蛍光マゼンタ","蛍光ブルー","蛍光バイオレット","ポリアミド系蛍光顔料","アミノ樹脂系蛍光顔料","アクリル樹脂系蛍光顔料"],
            "蛍光色素": ["ローダミンB","フルオレセイン","エオシンY","クマリン6","クマリン黄","ベーシックイエロー40","ベーシックレッド1（ローダミン6G）","クマリン153"],
            "蛍光増白剤": ["スチルベン系蛍光増白剤","ジスチリルビフェニル系蛍光増白剤","クマリン系蛍光増白剤","ベンゾオキサゾール系蛍光増白剤","ピラゾリン系蛍光増白剤","ナフタルイミド系蛍光増白剤","蛍光増白剤CBS-X","蛍光増白剤OB","蛍光増白剤OB-1","蛍光増白剤KCB"],
            "蓄光・反射・特殊顔料": ["アルミン酸ストロンチウム系蓄光顔料","硫化亜鉛系蓄光顔料","再帰反射ガラスビーズ","アルミ蒸着ガラスビーズ","マイカ系パール顔料","合成雲母パール顔料","アルミフレーク顔料","真鍮粉顔料","PETラメ粉","ホログラムラメ","温度変色顔料（サーモクロミック）","紫外線変色顔料（フォトクロミック）","水濡れ変色インク"],
            "染色助剤・媒染剤": ["カリウムミョウバン","酢酸アルミニウム","硫酸鉄（Ⅱ）","酢酸鉄","タンニン酸","塩化ナトリウム","硫酸ナトリウム（芒硝）","炭酸ナトリウム","酢酸","クエン酸","尿素","リグニンスルホン酸塩","ポリカルボン酸系分散剤","カチオン系染料固着剤","ポリアミン系フィックス剤"],
            "反応染料・カラーインデックス": ["C.I. Reactive Black 5","C.I. Reactive Black 8","C.I. Reactive Black 31","C.I. Reactive Black 39","C.I. Reactive Blue 4","C.I. Reactive Blue 19","C.I. Reactive Blue 21","C.I. Reactive Blue 49","C.I. Reactive Blue 72","C.I. Reactive Blue 81","C.I. Reactive Blue 160","C.I. Reactive Blue 221","C.I. Reactive Blue 222","C.I. Reactive Blue 250","C.I. Reactive Red 2","C.I. Reactive Red 11","C.I. Reactive Red 24","C.I. Reactive Red 120","C.I. Reactive Red 141","C.I. Reactive Red 180","C.I. Reactive Red 195","C.I. Reactive Red 198","C.I. Reactive Red 239","C.I. Reactive Yellow 2","C.I. Reactive Yellow 3","C.I. Reactive Yellow 15","C.I. Reactive Yellow 37","C.I. Reactive Yellow 84","C.I. Reactive Yellow 145","C.I. Reactive Yellow 160","C.I. Reactive Orange 4","C.I. Reactive Orange 13","C.I. Reactive Orange 16","C.I. Reactive Orange 107","C.I. Reactive Orange 122"],
            "分散染料・カラーインデックス": ["C.I. Disperse Blue 3","C.I. Disperse Blue 14","C.I. Disperse Blue 56","C.I. Disperse Blue 60","C.I. Disperse Blue 73","C.I. Disperse Blue 79","C.I. Disperse Blue 106","C.I. Disperse Blue 124","C.I. Disperse Blue 165","C.I. Disperse Blue 183","C.I. Disperse Red 1","C.I. Disperse Red 9","C.I. Disperse Red 11","C.I. Disperse Red 17","C.I. Disperse Red 50","C.I. Disperse Red 60","C.I. Disperse Red 73","C.I. Disperse Red 82","C.I. Disperse Red 167","C.I. Disperse Yellow 3","C.I. Disperse Yellow 7","C.I. Disperse Yellow 23","C.I. Disperse Yellow 42","C.I. Disperse Yellow 54","C.I. Disperse Yellow 64","C.I. Disperse Yellow 82","C.I. Disperse Yellow 114","C.I. Disperse Orange 1","C.I. Disperse Orange 3","C.I. Disperse Orange 25","C.I. Disperse Orange 30","C.I. Disperse Orange 37"],
            "酸性染料・カラーインデックス": ["C.I. Acid Blue 9","C.I. Acid Blue 25","C.I. Acid Blue 40","C.I. Acid Blue 45","C.I. Acid Blue 62","C.I. Acid Blue 80","C.I. Acid Blue 113","C.I. Acid Blue 129","C.I. Acid Blue 193","C.I. Acid Red 1","C.I. Acid Red 14","C.I. Acid Red 18","C.I. Acid Red 27","C.I. Acid Red 52","C.I. Acid Red 73","C.I. Acid Red 88","C.I. Acid Red 114","C.I. Acid Red 151","C.I. Acid Yellow 1","C.I. Acid Yellow 17","C.I. Acid Yellow 23","C.I. Acid Yellow 36","C.I. Acid Yellow 49","C.I. Acid Yellow 73","C.I. Acid Black 1","C.I. Acid Black 24","C.I. Acid Black 52","C.I. Acid Black 172"],
            "直接染料・カラーインデックス": ["C.I. Direct Blue 1","C.I. Direct Blue 71","C.I. Direct Blue 86","C.I. Direct Blue 199","C.I. Direct Red 23","C.I. Direct Red 80","C.I. Direct Red 81","C.I. Direct Red 83","C.I. Direct Yellow 11","C.I. Direct Yellow 12","C.I. Direct Yellow 50","C.I. Direct Yellow 86"],
            "絵の具・画材": ["透明水彩絵の具","不透明水彩絵の具（ガッシュ）","アクリル絵の具","アクリルガッシュ","油絵の具","テンペラ絵の具","顔彩","岩絵具","水干絵具","ポスターカラー","パステル","オイルパステル","クレヨン","色鉛筆芯","水彩色鉛筆芯","木炭","朱墨","油煙墨","松煙墨","墨汁"],
            "塗料・着色仕上げ材": ["水性アクリル塗料","油性アルキド塗料","アクリルラッカー","ニトロセルロースラッカー","ウレタン塗料","アクリルシリコン塗料","フッ素樹脂塗料","エポキシ樹脂塗料","メラミン焼付塗料","粉体塗料","エナメル塗料","水性ペンキ","油性ペンキ","メタリック塗料","パール塗料","蓄光塗料","再帰反射塗料","遮熱顔料入り塗料","オイルステイン","水性ステイン","着色ニス","着色ワックス","色漆","黒漆","朱漆","陶磁器用色釉"],
            "印刷インキ・トナー": ["オフセットインキ","グラビアインキ","フレキソインキ","スクリーン印刷インキ","UV硬化インキ","水性顔料インク","水性染料インク","油性インク","溶剤系インク","昇華転写インク","インクジェット用顔料インク","インクジェット用染料インク","ラテックスインク","シアンインキ","マゼンタインキ","イエローインキ","ブラックインキ","白インキ","金インキ","銀インキ","カラートナー","黒トナー"],
            "筆記・スタンプ用インク": ["油性ボールペンインク","水性ボールペンインク","ゲルインク","万年筆用インク","没食子インク","アルコールマーカーインク","蛍光ペンインク","ホワイトボード用インク","スタンプインク","朱肉","油性マーカーインク"],
            "天然土系・鉱物顔料": ["黄土顔料（イエローオーカー）","赤土顔料","ローシェンナ","バーントシェンナ","ローアンバー","バーントアンバー","テールベルト（緑土）","胡粉","岩群青（藍銅鉱）","岩緑青（孔雀石）","ラピスラズリ顔料","雲母粉","水晶末","珊瑚末","代赭"],
            "工業用無機顔料": ["ルチル型酸化チタン","アナターゼ型酸化チタン","リトポン","バライト白","酸化鉄ブラウン","マンガンバイオレット","コバルトバイオレット","コバルトグリーン","セルリアンブルー","酸化クロム水和物（ビリジアン）","チタンイエロー","スピネルブラック","複合酸化物顔料","セラミック顔料"],
            "有機顔料・特殊色材": ["銅フタロシアニン","非金属フタロシアニン","キナクリドンバイオレット","キナクリドンゴールド","インダンスレンブルー顔料","ピランスロンオレンジ","ペリレンブラック","アニリンブラック","アゾレーキ顔料","アルミニウムレーキ顔料","玉虫色干渉顔料","酸化チタン被覆雲母","ガラスフレーク顔料","磁性顔料","赤外線反射顔料"],
            "樹脂・ゴム用着色材": ["カラーマスターバッチ","ホワイトマスターバッチ","ブラックマスターバッチ","蛍光マスターバッチ","ドライカラー","ペレット状着色剤","液状カラー","顔料ペースト","溶剤染料","油溶性染料","樹脂用透明染料","エポキシレジン用着色剤","ゴム用練り顔料"],
            "食品用色素・天然系": ["食用色素（食紅）","カラメル色素Ⅰ","カラメル色素Ⅱ","カラメル色素Ⅲ","カラメル色素Ⅳ","アナトー色素","パプリカ色素","トマト色素（リコピン）","β-カロテン","ルテイン","マリーゴールド色素","アスタキサンチン","クチナシ黄色素","クチナシ青色素","クチナシ赤色素","紅麹色素","ベニバナ黄色素","ビートレッド（ベタニン）","アカキャベツ色素","ムラサキイモ色素","ブドウ果皮色素","シソ色素","エルダーベリー色素","スピルリナ色素（フィコシアニン）","クロロフィル","銅クロロフィル","銅クロロフィリンナトリウム","カカオ色素","イカスミ色素","植物炭末色素"],
            "食品用色素・合成系": ["食用赤色2号（アマランス）","食用赤色3号（エリスロシン）","食用赤色40号（アルラレッドAC）","食用赤色102号（ニューコクシン）","食用赤色104号（フロキシン）","食用赤色105号（ローズベンガル）","食用赤色106号（アシッドレッド）","食用黄色4号（タートラジン）","食用黄色5号（サンセットイエローFCF）","食用緑色3号（ファストグリーンFCF）","食用青色1号（ブリリアントブルーFCF）","食用青色2号（インジゴカルミン）"],
            "化粧品・毛髪用色材": ["化粧品用酸化鉄","化粧品用酸化チタン","酸化チタン被覆合成金雲母","カルミン","色付きマイカ","光輝性粉体","酸化染毛剤","直接染毛料","酸性ヘアカラー","塩基性染毛料","HC染料","ヘアマニキュア用色素","ネイル用顔料"],
        }
        food={
            "米・米加工品": ["米（こめ）","白米","玄米","胚芽米","分づき米","発芽玄米","黒米","赤米","緑米","もち米","うるち米","玄もち米","長粒米","ジャスミンライス","バスマティライス","アルボリオ米","米ぬか","米胚芽","米こうじ（米麹）","乾燥米こうじ","アルファ化米","切り餅","丸餅","玄米餅","きりたんぽ","おこげ","ライスペーパー"],
            "米の品種": ["コシヒカリ","あきたこまち","ひとめぼれ","ひのひかり","ななつぼし","ゆめぴりか","つや姫","はえぬき","ササニシキ","こしいぶき","にこまる","あさひの夢","新之助","雪若丸","青天の霹靂","ミルキークイーン","きぬむすめ","さがびより","銀河のしずく","風さやか","ふさこがね","みずかがみ","キヌヒカリ","きたくりん","つきあかり","みやこがねもち","こがねもち","ヒメノモチ"],
            "麦・雑穀": ["小麦","硬質小麦","軟質小麦","デュラム小麦","スペルト小麦","大麦","もち麦","押し麦","丸麦","米粒麦","裸麦","はと麦","ライ麦","オーツ麦（えん麦）","オートミール","小麦胚芽","小麦ふすま","ライ麦フレーク","大麦フレーク","そばの実","あわ（粟）","ひえ（稗）","きび（黍）","たかきび","もちあわ","もちきび","ソルガム","キヌア","アマランサス","テフ","とうもろこし（玉蜀黍）","ポップコーン用とうもろこし","コーングリッツ","クスクス","ブルグル"],
            "粉類・でんぷん": ["小麦粉","薄力粉","中力粉","強力粉","準強力粉","全粒粉","デュラムセモリナ","ライ麦粉","大麦粉","はったい粉","オーツ粉","そば粉","更科粉","米粉","玄米粉","上新粉","上用粉","白玉粉","もち粉","道明寺粉","寒梅粉","落雁粉","だんご粉","きな粉","黒豆きな粉","ひよこ豆粉","コーンミール","コーンフラワー","マサ粉","コーンスターチ","片栗粉（馬鈴薯でんぷん）","甘藷でんぷん","タピオカ粉","浮き粉（小麦でんぷん）","葛粉","わらび粉","緑豆でんぷん","サゴでんぷん","大豆粉","おからパウダー","パン粉","生パン粉","天ぷら粉","お好み焼き粉","ホットケーキミックス"],
            "麺・皮": ["うどん","きしめん","ひもかわうどん","そうめん（素麺）","ひやむぎ","日本そば（蕎麦）","十割そば","二八そば","茶そば","中華麺","焼きそば麺","ちゃんぽん麺","沖縄そば","冷麺","春雨","緑豆春雨","くずきり","ビーフン","フォー","米麺","餃子の皮","ワンタンの皮","春巻きの皮","焼売の皮","トルティーヤ","ナン","ピタパン","食パン","バゲット","ライ麦パン","全粒粉パン","ベーグル","ピザ生地","パイシート"],
            "パスタ": ["スパゲッティ","スパゲッティーニ","カッペリーニ","フェデリーニ","リングイネ","フェットチーネ","タリアテッレ","パッパルデッレ","ブカティーニ","ラザニア","マカロニ","ペンネ","リガトーニ","フジッリ","ファルファッレ","コンキリエ","オレキエッテ","カネロニ","ラビオリ","ニョッキ","オルゾ"],
            "芋・地下茎": ["じゃがいも（馬鈴薯）","男爵いも","メークイン","キタアカリ","インカのめざめ","とうや","きたかむい","さやあかね","デストロイヤー（グラウンドペチカ）","シャドークイーン","ノーザンルビー","アンデスレッド","さつまいも（甘藷）","紅はるか","紅あずま","シルクスイート","安納芋","鳴門金時","紫芋","黄金千貫","紅いも","里芋（さといも）","八つ頭","海老芋","京芋","田芋","山芋","長芋","大和芋","自然薯","つくね芋","むかご","菊芋","ヤーコン","キャッサバ","タロイモ","くわい","こんにゃく","板こんにゃく","玉こんにゃく","しらたき（糸こんにゃく）"],
            "豆類": ["大豆（だいず）","黄大豆","青大豆","黒大豆（黒豆）","丹波黒","枝豆","だだちゃ豆","茶豆","小豆（あずき）","大納言小豆","白小豆","ささげ","いんげん豆","金時豆","大正金時","白いんげん豆","手亡豆","うずら豆","虎豆","花豆","白花豆","紫花豆","ひよこ豆（ガルバンゾー）","レンズ豆","赤レンズ豆","緑レンズ豆","黒レンズ豆","緑豆","えんどう豆","青えんどう","赤えんどう","黄えんどう","そら豆","グリーンピース","ライマ豆","黒目豆","キドニービーンズ","ブラックビーンズ","ピントビーンズ","ムングダル","ウラド豆","キマメ"],
            "大豆加工品・植物性たんぱく": ["豆腐","木綿豆腐","絹ごし豆腐","充填豆腐","寄せ豆腐","おぼろ豆腐","島豆腐","焼き豆腐","高野豆腐（凍り豆腐）","油揚げ","厚揚げ","がんもどき","生湯葉","乾燥湯葉","豆腐干","干し豆腐の皮（腐竹）","おから","豆乳","無調整豆乳","豆乳クリーム","納豆","ひきわり納豆","黒豆納豆","テンペ","大豆ミート","粒状大豆たんぱく","生麩","焼き麩","車麩","仙台麩","すだれ麩","ちくわぶ","板麩","小麦グルテン","セイタン"],
            "葉野菜": ["キャベツ（甘藍）","春キャベツ","紫キャベツ","ちりめんキャベツ","芽キャベツ","ケール","白菜（はくさい）","ミニ白菜","山東菜","レタス","サニーレタス","グリーンリーフ","ロメインレタス","サラダ菜","フリルレタス","エンダイブ","トレビス","チコリ","ほうれん草（ほうれんそう）","ちぢみほうれん草","小松菜（こまつな）","水菜（みずな）","壬生菜","春菊（菊菜）","チンゲン菜（青梗菜）","ターサイ","空心菜（エンサイ）","つるむらさき","モロヘイヤ","おかひじき","おかわかめ","スイスチャード（ふだん草）","からし菜","高菜","野沢菜","広島菜","わさび菜","ルッコラ","クレソン","ベビーリーフ","豆苗","かいわれ大根","ブロッコリースプラウト","大豆もやし","緑豆もやし","ブラックマッペもやし","にら（韮）","黄にら","花にら","にんにくの芽","大根葉","かぶの葉","えごまの葉","サンチュ","アイスプラント","金時草","明日葉","長命草"],
            "根菜": ["大根（だいこん）","青首大根","聖護院大根","練馬大根","三浦大根","桜島大根","辛味大根","紅芯大根","紫大根","ラディッシュ（二十日大根）","かぶ（蕪）","赤かぶ","聖護院かぶ","日野菜","あやめ雪かぶ","にんじん（人参）","金時にんじん","島にんじん","紫にんじん","ミニキャロット","ごぼう（牛蒡）","新ごぼう","葉ごぼう","れんこん（蓮根）","ビーツ","パースニップ","根セロリ（セロリアック）","ルタバガ","ホースラディッシュ（西洋わさび）","わさび（山葵）"],
            "ねぎ・香味野菜": ["玉ねぎ（たまねぎ）","新玉ねぎ","赤玉ねぎ","ペコロス","エシャロット","らっきょう","エシャレット","長ねぎ（白ねぎ）","青ねぎ","万能ねぎ","九条ねぎ","下仁田ねぎ","深谷ねぎ","わけぎ","あさつき","リーキ（ポロねぎ）","にんにく（大蒜）","黒にんにく","島らっきょう","しょうが（生姜）","新生姜","葉生姜","みょうが（茗荷）","みょうがたけ","青じそ（大葉）","赤じそ","穂じそ","しその実","三つ葉（みつば）","せり","セロリ","葉セロリ","山椒の若葉（木の芽）","たで"],
            "果菜・豆野菜": ["トマト","ミニトマト","フルーツトマト","桃太郎トマト","サンマルツァーノ","黄トマト","青トマト","きゅうり（胡瓜）","加賀太きゅうり","ミニきゅうり","なす（茄子）","米なす","水なす","賀茂なす","長なす","丸なす","白なす","ピーマン","赤ピーマン","パプリカ","ししとう","万願寺とうがらし","甘長とうがらし","伏見とうがらし","オクラ","丸オクラ","ズッキーニ","黄ズッキーニ","ゴーヤ（にがうり）","かぼちゃ（南瓜）","西洋かぼちゃ","日本かぼちゃ","バターナッツかぼちゃ","そうめんかぼちゃ","栗かぼちゃ","冬瓜（とうがん）","夕顔","白うり","はやとうり","へちま","スイートコーン","ヤングコーン","さやいんげん","モロッコいんげん","さやえんどう（絹さや）","スナップえんどう","四角豆","十六ささげ"],
            "花菜・茎菜・山菜": ["ブロッコリー","茎ブロッコリー","カリフラワー","ロマネスコ","菜の花（なばな）","食用菊","アーティチョーク","みょうがの花","アスパラガス","ホワイトアスパラガス","紫アスパラガス","たけのこ（筍）","孟宗竹の筍","姫竹（根曲がり竹）","まこもだけ","ふき","ふきのとう","うど（独活）","山うど","こごみ","わらび","ぜんまい","たらの芽","こしあぶら","行者にんにく","うるい","よもぎ","いたどり","しどけ","みず（ウワバミソウ）","つくし","はすいも","ずいき","じゅんさい","コールラビ","ザーサイ","ルバーブ"],
            "きのこ": ["しいたけ（椎茸）","干ししいたけ","どんこ","香信","えのきたけ","茶えのき","ぶなしめじ","ぶなぴー（白ぶなしめじ）","本しめじ","はたけしめじ","ひらたけ","霜降りひらたけ","まいたけ（舞茸）","白まいたけ","エリンギ","なめこ","マッシュルーム","ブラウンマッシュルーム","ポートベロ","きくらげ","白きくらげ","あらげきくらげ","まつたけ（松茸）","ふくろたけ","たもぎたけ","やまぶしたけ","はなびらたけ","あわびたけ","ヤナギマツタケ","ポルチーニ","アンズタケ","モリーユ（アミガサタケ）","黒トリュフ","白トリュフ","サマートリュフ"],
            "柑橘類": ["みかん（温州みかん）","早生みかん","ポンカン","伊予柑","はっさく","甘夏","夏みかん","日向夏","文旦（ブンタン）","晩白柚","河内晩柑","不知火（デコポン）","せとか","はるみ","清見","はるか","愛媛果試第28号（紅まどんな）","オレンジ","ネーブルオレンジ","バレンシアオレンジ","ブラッドオレンジ","マンダリン","クレメンティン","グレープフルーツ","スウィーティー","レモン","マイヤーレモン","ライム","フィンガーライム","ゆず（柚子）","すだち","かぼす","だいだい","きんかん","シークワーサー","へべす","じゃばら","ベルガモット","カラマンシー"],
            "りんご・梨・核果": ["りんご（林檎）","ふじ","王林","紅玉","つがる","ジョナゴールド","シナノゴールド","シナノスイート","秋映","ぐんま名月","青りんご","和梨（なし）","幸水","豊水","二十世紀梨","新高梨","あきづき","洋梨","ラ・フランス","ルレクチェ","かりん","マルメロ","桃（もも）","白桃","黄桃","ネクタリン","すもも（プラム）","ソルダム","プルーン","あんず（杏）","梅（うめ）","南高梅","青梅","さくらんぼ","佐藤錦","紅秀峰","アメリカンチェリー","びわ"],
            "ぶどう・ベリー・瓜類": ["ぶどう（葡萄）","巨峰","ピオーネ","デラウェア","シャインマスカット","マスカット・オブ・アレキサンドリア","ナガノパープル","甲州ぶどう","いちご（苺）","とちおとめ","あまおう","紅ほっぺ","さがほのか","章姫","ブルーベリー","ラズベリー（木いちご）","ブラックベリー","クランベリー","カシス（黒すぐり）","赤すぐり","グーズベリー","桑の実（マルベリー）","ハスカップ","ボイセンベリー","アサイー","すいか（西瓜）","黄すいか","メロン","マスクメロン","夕張メロン","アンデスメロン","まくわうり"],
            "熱帯果実・その他の果実": ["バナナ","島バナナ","プランテン","パイナップル","マンゴー","アップルマンゴー","パパイヤ","青パパイヤ","キウイフルーツ","ゴールドキウイ","アボカド","ココナッツ","パッションフルーツ","グアバ","ライチ（レイシ）","マンゴスチン","ドリアン","ドラゴンフルーツ","スターフルーツ","ランブータン","ロンガン","ジャックフルーツ","チェリモヤ","タマリンド","アセロラ","フェイジョア","ポポー","ザクロ","いちじく（無花果）","柿（かき）","富有柿","次郎柿","平核無柿","あけび","やまもも","なつめ","ほおずき（食用）","オリーブの実"],
            "種実・ナッツ": ["アーモンド","くるみ（胡桃）","カシューナッツ","ヘーゼルナッツ","マカダミアナッツ","ピスタチオ","ピーカンナッツ","ブラジルナッツ","松の実","落花生（ピーナッツ）","栗","和栗","西洋栗","天津甘栗","ぎんなん（銀杏）","白ごま","黒ごま","金ごま","すりごま","いりごま","練りごま","えごまの実","ひまわりの種","かぼちゃの種","すいかの種","けしの実","麻の実","チアシード","亜麻仁（フラックスシード）","クコの実","はすの実","カカオニブ","ココナッツファイン"],
            "牛肉・部位": ["牛肉（ぎゅうにく）","和牛","国産牛","牛肩肉","牛肩ロース","牛リブロース","牛サーロイン","牛ヒレ（フィレ）","牛シャトーブリアン","牛バラ肉","牛ともばら","牛かたばら","牛カルビ","牛もも肉","牛内もも","牛外もも","牛しんたま","牛ランプ","牛イチボ","牛すね肉","牛すじ肉","牛ほほ肉","牛タン","牛テール","牛ひき肉","牛切り落とし","牛こま切れ","牛ハラミ","牛サガリ","牛ミスジ","牛ザブトン","牛カイノミ","牛トモサンカク","牛マルシン","牛レバー","牛ハツ","牛ミノ","牛ハチノス","牛センマイ","牛ギアラ","牛小腸","牛シマチョウ","牛マメ","牛骨","牛骨髄"],
            "豚肉・部位": ["豚肉（ぶたにく）","黒豚","イベリコ豚","豚肩肉","豚肩ロース","豚ロース","豚ヒレ","豚バラ肉（三枚肉）","豚もも肉","豚外もも","豚すね肉","豚トロ","豚ほほ肉","豚こま切れ","豚ひき肉","合いびき肉（牛豚）","豚スペアリブ","豚バックリブ","豚足","豚耳（ミミガー）","豚皮","豚タン","豚ハツ","豚レバー","豚ガツ","豚白もつ","豚大腸","豚小腸","豚軟骨","豚骨","豚背脂","網脂"],
            "鶏肉・部位": ["鶏肉（とりにく）","若鶏","親鶏","地鶏","丸鶏","鶏むね肉","鶏もも肉","鶏ささみ","手羽先","手羽元","手羽中","鶏ひき肉","鶏皮","せせり","ぼんじり","鶏ひざ軟骨","やげん軟骨","砂肝","鶏レバー","鶏ハツ","鶏ハラミ","鶏ガラ","鶏足（もみじ）","キンカン（鶏の未成熟卵）","鶏油（チーユ）"],
            "その他の肉・ジビエ": ["鴨肉","合鴨肉","鴨ロース","あひる肉","七面鳥肉","うずら肉","きじ肉","ほろほろ鳥肉","がちょう肉","フォアグラ","羊肉","ラム肉","マトン","ラムチョップ","ラムショルダー","ラムレッグ","山羊肉","馬肉","馬刺し用赤身","馬たてがみ","鹿肉","いのしし肉","いのぶた肉","うさぎ肉","ダチョウ肉"],
            "肉加工品": ["ロースハム","ボンレスハム","プレスハム","生ハム","プロシュート","ハモンセラーノ","ショルダーハム","チキンハム","ベーコン","ショルダーベーコン","パンチェッタ","グアンチャーレ","ウインナーソーセージ","フランクフルト","ボロニアソーセージ","モルタデッラ","チョリソー","サラミ","ドライソーセージ","サルシッチャ","中華腸詰","コンビーフ","ランチョンミート","ビーフジャーキー","パストラミ","焼き豚（チャーシュー）","サラダチキン","スモークチキン","レバーペースト"],
            "卵・卵加工品": ["卵（たまご・鶏卵）","全卵","卵黄","卵白","液卵","殺菌液卵","冷凍卵黄","乾燥卵白","全卵粉","うずら卵","あひる卵","ピータン","塩卵","温泉卵","ゆで卵","錦糸卵"],
            "青魚・回遊魚": ["あじ（鯵）","真あじ","しまあじ","ムロアジ","マルアジ","メアジ","さば（鯖）","マサバ","ゴマサバ","タイセイヨウサバ","いわし（鰯）","マイワシ","カタクチイワシ","ウルメイワシ","さんま（秋刀魚）","にしん（鰊）","きびなご","さより","とびうお","こはだ（コノシロ）","ぶり（鰤・はまち）","わらさ","いなだ","かんぱち","ひらまさ","さわら（鰆・さごし）","しいら（マヒマヒ）","たちうお"],
            "まぐろ・かつお・かじき": ["まぐろ（鮪）","本まぐろ（クロマグロ）","ミナミマグロ（インドマグロ）","メバチマグロ","キハダマグロ","ビンナガマグロ（びんちょう）","まぐろ赤身","中とろ","大とろ","まぐろ中落ち","まぐろのカマ","まぐろほほ肉","かつお（鰹）","初がつお","戻りがつお","ソウダガツオ","ハガツオ","メカジキ","マカジキ","クロカジキ"],
            "白身魚・底魚": ["たい（鯛）","真鯛","黒鯛（チヌ）","チダイ","レンコダイ","金目鯛","甘鯛","石鯛","イシガキダイ","ひらめ（鮃）","かれい（鰈）","マガレイ","マコガレイ","カラスガレイ","アカガレイ","子持ちかれい","オヒョウ","舌平目","すずき（鱸）","いさき","めじな","たら（鱈）","真だら","スケトウダラ","銀だら","メルルーサ","ホキ","ほっけ","ししゃも","カペリン","はたはた","めばる","かさご","きんき","のどぐろ（アカムツ）","クロムツ","ほうぼう","こち","はも（鱧）","あなご（穴子）","うなぎ（鰻）","かわはぎ","ウマヅラハギ","あんこう","あん肝","ハタ","キジハタ","クエ","いとよりだい","ぐち（イシモチ）","えぼだい","まながつお","きす（シロギス）","はぜ","めひかり"],
            "鮭・ます・淡水魚": ["鮭（さけ・しゃけ）","白鮭","秋鮭","紅鮭","銀鮭","キングサーモン（マスノスケ）","アトランティックサーモン","トラウトサーモン","桜ます","からふとます","ニジマス","ヒメマス","いわな","やまめ","あまご","あゆ（鮎）","子持ち鮎","わかさぎ","しらうお","こい","ふな","どじょう","なまず","ティラピア","パンガシウス"],
            "えび・かに": ["えび（海老）","車えび","ブラックタイガー","バナメイエビ","甘えび","ぼたんえび","赤えび","芝えび","大正えび","桜えび","白えび","伊勢えび","ロブスター","オマールブルー","うちわえび","手長えび","しゃこ","小えび","むきえび","干しえび","あみ（オキアミ）","かに（蟹）","ズワイガニ","紅ズワイガニ","タラバガニ","毛ガニ","花咲ガニ","ワタリガニ","上海ガニ","ソフトシェルクラブ","かにみそ"],
            "貝類": ["あさり（浅蜊）","しじみ（蜆）","はまぐり（蛤）","ほたて（帆立貝）","ほたて貝柱","ベビーホタテ","牡蠣（かき）","岩牡蠣","あわび","とこぶし","さざえ","つぶ貝","ばい貝","ほっき貝（ウバガイ）","赤貝","とり貝","平貝（タイラギ）","青柳（バカガイ）","みる貝","白みる貝","まて貝","あおやぎ小柱","ムール貝","ホンビノス貝","エスカルゴ"],
            "いか・たこ・その他魚介": ["いか（烏賊）","スルメイカ","ヤリイカ","ケンサキイカ","アオリイカ","コウイカ","ホタルイカ","モンゴウイカ","アカイカ","イカゲソ","イカスミ","たこ（蛸）","マダコ","ミズダコ","イイダコ","うに（雲丹）","バフンウニ","ムラサキウニ","なまこ","このわた","ほや","くらげ"],
            "魚卵・白子": ["いくら","すじこ","たらこ","辛子明太子","かずのこ（数の子）","子持ち昆布","とびこ","まさご","からすみ","キャビア","ししゃも卵","はたはた卵（ブリコ）","真だらの白子","鮭の白子"],
            "魚の乾物・缶詰・練り物": ["しらす","釜揚げしらす","しらす干し","ちりめんじゃこ","たたみいわし","煮干し（いりこ）","田作り","かつお節（鰹節）","花かつお","本枯節","荒節","さば節","宗田節","むろあじ節","焼きあご","干し貝柱","するめ","身欠きにしん","棒だら","塩鮭","塩さば","あじの開き","スモークサーモン","アンチョビ","オイルサーディン","ツナ缶","さば水煮缶","いわし水煮缶","鮭缶","かに缶","魚のすり身","かまぼこ","ちくわ","はんぺん","黒はんぺん","さつま揚げ","じゃこ天","なると巻き","かにかま","魚肉ソーセージ","つみれ"],
            "海藻・藻類": ["昆布（こんぶ）","真昆布","利尻昆布","羅臼昆布","日高昆布","長昆布","がごめ昆布","早煮昆布","塩昆布","とろろ昆布","おぼろ昆布","刻み昆布","わかめ（若布）","生わかめ","乾燥わかめ","茎わかめ","めかぶ","ひじき","芽ひじき","長ひじき","もずく","海ぶどう","あおさ","青のり（青海苔）","岩のり","焼きのり（焼き海苔）","生のり","ばらのり","ふのり","とさかのり","おごのり","天草（てんぐさ）","ところてん"],
            "乳・クリーム": ["牛乳（ミルク）","生乳","低脂肪乳","無脂肪乳","濃厚乳","乳糖分解乳","山羊乳","羊乳","水牛乳","生クリーム","サワークリーム","クロテッドクリーム","クレームフレーシュ","加糖練乳（コンデンスミルク）","無糖練乳（エバミルク）","脱脂粉乳（スキムミルク）","全粉乳","ホエイ（乳清）","バターミルク","ヨーグルト","プレーンヨーグルト","ギリシャヨーグルト","カスピ海ヨーグルト","ケフィア"],
            "チーズ": ["ナチュラルチーズ","プロセスチーズ","クリームチーズ","カッテージチーズ","リコッタ","マスカルポーネ","モッツァレラ","ブッラータ","フェタ","パニール","カマンベール","ブリー","ブルーチーズ","ゴルゴンゾーラ","ロックフォール","スティルトン","チェダー","レッドチェダー","ゴーダ","エダム","エメンタール","グリュイエール","コンテ","ラクレット","ミモレット","パルメザン","パルミジャーノ・レッジャーノ","グラナパダーノ","ペコリーノロマーノ","マンチェゴ","ハルーミ","スカモルツァ","スモークチーズ","粉チーズ","ピザ用チーズ"],
            "食用油脂": ["サラダ油","なたね油（キャノーラ油）","大豆油","米油（こめ油）","コーン油","ひまわり油","紅花油","綿実油","太白ごま油","焙煎ごま油","オリーブオイル","エキストラバージンオリーブオイル","グレープシードオイル","アボカドオイル","えごま油","亜麻仁油","くるみ油","落花生油","アーモンドオイル","ココナッツオイル","パーム油","パーム核油","MCTオイル","バター","無塩バター","有塩バター","発酵バター","澄ましバター","ギー","ラード（豚脂）","牛脂","鴨脂","マーガリン","ショートニング","カカオバター"],
            "塩・砂糖・甘味料": ["食塩（塩）","海塩","岩塩","粗塩","焼き塩","藻塩","天日塩","フレークソルト","上白糖（砂糖）","グラニュー糖","三温糖","黒糖","きび砂糖","てんさい糖","和三盆","粉砂糖","氷砂糖","白ざら糖","中ざら糖","角砂糖","ブラウンシュガー","ココナッツシュガー","パームシュガー","はちみつ（蜂蜜）","メープルシロップ","水あめ","麦芽糖","黒蜜","糖蜜","アガベシロップ","オリゴ糖","ぶどう糖","果糖","乳糖","トレハロース","エリスリトール","キシリトール","ステビア","羅漢果"],
            "しょうゆ・みそ・麹": ["しょうゆ（醤油）","濃口醤油","薄口醤油","たまり醤油","白醤油","再仕込み醤油","減塩醤油","だし醤油","九州甘口醤油","味噌（みそ）","米味噌","麦味噌","豆味噌","合わせ味噌","白味噌","赤味噌","西京味噌","八丁味噌","信州味噌","仙台味噌","もろみ味噌","赤だし味噌","塩麹","しょうゆ麹","麦麹","豆麹","甘酒","酒粕"],
            "酢・調理酒": ["食酢","穀物酢","米酢","黒酢","玄米酢","りんご酢","ぶどう酢","赤ワインビネガー","白ワインビネガー","バルサミコ酢","シェリービネガー","香酢","梅酢","すし酢","ぽん酢","ぽん酢醤油","みりん","本みりん","みりん風調味料","料理酒","日本酒（清酒）","紹興酒","白ワイン","赤ワイン","シェリー酒","ラム酒","ブランデー","キルシュ","オレンジリキュール"],
            "だし・スープ": ["かつおだし","昆布だし","合わせだし","煮干しだし","あごだし","しいたけだし","白だし","顆粒和風だし","めんつゆ","そばつゆ","鶏ガラスープ","鶏ガラスープの素","豚骨スープ","中華だし","コンソメ","ブイヨン","野菜ブイヨン","フォンドボー","フュメドポワソン","チキンストック","ビーフストック","うま味調味料（グルタミン酸ナトリウム）"],
            "ソース・ペースト": ["ウスターソース","中濃ソース","とんかつソース","お好み焼きソース","焼きそばソース","焼肉のたれ","照り焼きのたれ","ごまだれ","マヨネーズ","タルタルソース","トマトケチャップ","トマトピューレ","トマトペースト","トマトソース","ホールトマト缶","カットトマト缶","デミグラスソース","ホワイトソース（ベシャメル）","バジルペースト（ジェノベーゼ）","サルサソース","チリソース","スイートチリソース","ホットペッパーソース","BBQソース","カレールウ","シチュールウ","粒マスタード","ディジョンマスタード","練りからし","柚子こしょう","梅肉","ピーナッツバター","タヒニ"],
            "アジアの調味料": ["オイスターソース（牡蠣油）","豆板醤","甜麺醤","豆豉","豆豉醤","芝麻醤","海鮮醤","XO醤","沙茶醤","腐乳","えび味噌（シュリンプペースト）","かんずり","コチュジャン","サムジャン","テンジャン","魚醤","ナンプラー","ニョクマム","しょっつる","いしる","ラー油","花椒油","ねぎ油","にんにく油","サンバル","ケチャップマニス","グリーンカレーペースト","レッドカレーペースト","トムヤムペースト","ココナッツミルク","ココナッツクリーム"],
            "スパイス・香辛料": ["黒こしょう（ブラックペッパー）","白こしょう（ホワイトペッパー）","グリーンペッパー","ピンクペッパー","長こしょう","山椒","花椒（ホアジャオ）","唐辛子（とうがらし）","鷹の爪","一味唐辛子","七味唐辛子","糸唐辛子","韓国唐辛子","青唐辛子","島唐辛子","ハラペーニョ","ハバネロ","カイエンペッパー","パプリカパウダー","燻製パプリカ","チリパウダー","クミン","コリアンダーシード","ターメリック（ウコン）","シナモン（桂皮）","カルダモン","クローブ（丁子）","ナツメグ","メース","オールスパイス","スターアニス（八角）","アニスシード","フェンネルシード","フェヌグリーク","キャラウェイ","マスタードシード","セロリシード","ディルシード","サフラン","陳皮","乾燥しょうが","ガーリックパウダー","オニオンパウダー","カレー粉","ガラムマサラ","五香粉","ケイジャンスパイス"],
            "ハーブ": ["バジル","スイートバジル","ホーリーバジル","タイバジル","パセリ","イタリアンパセリ","パクチー（香菜・コリアンダー）","ローズマリー","タイム","レモンタイム","オレガノ","マジョラム","セージ","ミント","スペアミント","ペパーミント","レモンバーム","レモングラス","レモンバーベナ","ディル","フェンネル（ういきょう）","チャービル（セルフィーユ）","チャイブ","タラゴン（エストラゴン）","ローリエ（月桂樹）","カレーリーフ","こぶみかんの葉","パンダンリーフ","食用ラベンダー","カモミール"],
            "乾物・漬物・保存食": ["切り干し大根","干しかんぴょう","干しぜんまい","干しわらび","干し芋","ドライトマト","乾燥玉ねぎ","フライドオニオン","フライドガーリック","メンマ","たけのこ水煮","水煮大豆","梅干し","たくあん","しば漬け","福神漬け","らっきょう漬け","紅しょうが","甘酢しょうが","高菜漬け","野沢菜漬け","ぬか漬け","キムチ","カクテキ","ザワークラウト","ピクルス","ケッパー","塩漬けオリーブ","桜の塩漬け","桜葉の塩漬け"],
            "ドライフルーツ・果実加工品": ["レーズン","サルタナレーズン","ドライクランベリー","ドライブルーベリー","干しあんず","干しいちじく","干し柿","干しプルーン","デーツ（ナツメヤシ）","ドライマンゴー","バナナチップス","オレンジピール","レモンピール","ゆず皮","りんごピューレ","マンゴーピューレ","ラズベリーピューレ","いちごジャム","ブルーベリージャム","あんずジャム","マーマレード","レモン果汁","ライム果汁","ゆず果汁","りんご果汁","オレンジ果汁"],
            "製菓・製パン材料": ["ココアパウダー","カカオマス","チョコレート","ダークチョコレート","ミルクチョコレート","ホワイトチョコレート","クーベルチュール","チョコチップ","キャラメルソース","バニラビーンズ","バニラエッセンス","バニラオイル","アーモンドプードル","アーモンドスライス","アーモンドペースト","マジパン","プラリネ","ピスタチオペースト","マロンペースト","こしあん","粒あん","白あん","ずんだあん","かぼちゃあん","寒天","粉寒天","棒寒天","糸寒天","ゼラチン","板ゼラチン","粉ゼラチン","アガー","ペクチン","ベーキングパウダー","重曹（炭酸水素ナトリウム）","ドライイースト","生イースト","天然酵母","ルヴァン種","モルトエキス","製菓用金箔"],
            "茶葉・コーヒー・植物性ミルク": ["緑茶","煎茶","玉露","ほうじ茶","抹茶","玄米茶","番茶","麦茶","紅茶","アッサム","ダージリン","アールグレイ","ウーロン茶","ジャスミン茶","プーアル茶","ルイボスティー","ハイビスカスティー","コーヒー豆","アラビカ種","ロブスタ種","インスタントコーヒー","エスプレッソ","アーモンドミルク","オーツミルク","ライスミルク","カシューミルク"],
        }
        plants={
            "器官・組織": ["根","茎","葉","花","果実","種子","胚","胚乳","子葉","幼根","幼芽","根毛","根冠","主根","側根","ひげ根","気根","塊根","地下茎","根茎","塊茎","球根","鱗茎","つる","巻きひげ","幹","枝","樹皮","年輪","心材","辺材","樹液","冬芽","花芽","葉芽","頂芽","腋芽","葉身","葉柄","葉脈","葉鞘","托葉","花弁","がく","おしべ","めしべ","花粉","葯","柱頭","花柱","子房","胚珠","花托","花蜜","果皮","果肉","種皮","維管束","木部","師部","道管","仮道管","師管","形成層","分裂組織","葉肉","柵状組織","海綿状組織","表皮","気孔","孔辺細胞","毛状突起"],
            "植物細胞・成分": ["植物細胞","細胞壁","細胞膜","葉緑体","液胞","色素体","デンプン粒","チラコイド","クロロフィルa","クロロフィルb","カロテノイド","アントシアニン","リグニン","セルロース","ヘミセルロース","ペクチン","クチン","スベリン","樹脂","樹脂道","ラテックス"],
            "針葉樹・裸子植物": ["マツ","スギ","ヒノキ","アカマツ","クロマツ","カラマツ","モミ","トウヒ","イチョウ","ソテツ","ゴヨウマツ","ハイマツ","エゾマツ","トドマツ","ツガ","コメツガ","サワラ","ヒバ","アスナロ","コウヤマキ","イチイ","イヌマキ","カヤ","ビャクシン","ネズ","メタセコイア","セコイア","ラクウショウ","ヒマラヤスギ","ドイツトウヒ"],
            "広葉樹・街路樹": ["クスノキ","ケヤキ","ブナ","ナラ","カシ","シイ","クリ","クルミ","カエデ","ポプラ","ヤナギ","シラカバ","ユーカリ","アカシア","コナラ","ミズナラ","クヌギ","アベマキ","カシワ","シラカシ","アラカシ","ウバメガシ","スダジイ","トチノキ","ホオノキ","カツラ","ニレ","ハルニレ","エノキ","ムクノキ","ハンノキ","サワグルミ","オニグルミ","イタヤカエデ","イロハモミジ","ヤマモミジ","モミジバフウ","プラタナス","ユリノキ","シダレヤナギ","ナナカマド","ハナミズキ","ヤマボウシ","シマトネリコ","キリ","ネムノキ","アオダモ","エゴノキ","クロガネモチ","タブノキ"],
            "花木・庭木": ["サクラ（桜）","ソメイヨシノ","ヤマザクラ","カワヅザクラ","シダレザクラ","オオシマザクラ","八重桜","バラ","アジサイ","ツツジ","ツバキ","サザンカ","フジ","ハギ","サツキ","シャクナゲ","ドウダンツツジ","ユキヤナギ","コデマリ","ヤマブキ","レンギョウ","モクレン","ハクモクレン","コブシ","ロウバイ","ボケ","サルスベリ","カイドウ","ハナモモ","ハナズオウ","ライラック","ベニバナトチノキ","ムクゲ","フヨウ","キョウチクトウ","ボタン","シャクヤク","アセビ","ナンテン","センリョウ","マンリョウ","ヒイラギ","アオキ","ツゲ","マサキ","ハマナス","ノイバラ"],
            "野草・草地": ["タンポポ","スミレ","シロツメクサ","ヨモギ","スギナ","エノコログサ","ススキ","チガヤ","ヨシ","オギ","メヒシバ","オヒシバ","スズメノカタビラ","ナズナ","ハコベ","オオイヌノフグリ","ホトケノザ","ヒメオドリコソウ","カラスノエンドウ","レンゲソウ","オオバコ","カタバミ","ドクダミ","イタドリ","セイタカアワダチソウ","ブタクサ","カナムグラ","クズ","ツユクサ","ヒメジョオン","ハルジオン","ノアザミ","ネジバナ","ワレモコウ","リンドウ","キキョウ","オミナエシ","ナデシコ","フジバカマ","ヒガンバナ","カタクリ","フクジュソウ","ユキノシタ","ニリンソウ","スズラン","オトギリソウ","スイバ","ギシギシ","ナガミヒナゲシ","ヒルガオ","カラスウリ","ヤブガラシ","ノビル"],
            "竹・笹・芝": ["タケ","モウソウチク","マダケ","ハチク","ホテイチク","クロチク","ササ","クマザサ","チシマザサ","ネザサ","シバ","コウライシバ","ノシバ","ベントグラス","ケンタッキーブルーグラス"],
            "水生・湿地植物": ["ハス","スイレン","オニバス","ヒツジグサ","ホテイアオイ","ウキクサ","コウキクサ","アオウキクサ","オオカナダモ","コカナダモ","クロモ","マツモ","フサモ","バイカモ","ミズバショウ","ガマ","ヒシ","ジュンサイ","ミズアオイ","ショウブ","ハナショウブ","カキツバタ","ミソハギ","セリ","オモダカ","アマモ"],
            "シダ・コケ": ["ワラビ","ゼンマイ","イワヒバ","ミズゴケ","ゼニゴケ","スギゴケ","ハイゴケ","スナゴケ","ジャゴケ","ホウオウゴケ","ヒカリゴケ","シノブ","タマシダ","クサソテツ","オシダ","ヘゴ","リュウビンタイ","ウラジロ","コシダ","トクサ"],
            "園芸・切り花": ["ヒマワリ","アサガオ","ユリ","チューリップ","キク","スイセン","ラン","コスモス","カーネーション","ガクアジサイ","カスミソウ","カランコエ","カラー","アヤメ","シャガ","ヤマユリ","テッポウユリ","カサブランカ","シバザクラ","ネモフィラ","サルビア","ケイトウ","オシロイバナ","ホウセンカ","オダマキ","ホトトギス","ハボタン","スイートピー","ポピー","ガザニア","ニチニチソウ","クリスマスローズ","ポインセチア","ミニバラ","コチョウラン","シンビジウム","デンドロビウム","カトレア","オンシジウム"],
            "作物・資源植物": ["イネ","コムギ","トウモロコシ","ダイズ","ジャガイモ","サツマイモ","ワタ","アサ","アマ","カラムシ","ジュート","コウゾ","ミツマタ","ガンピ","パラゴムノキ","ウルシ","ベニバナ","アイ","ハッカ","ホップ","ナタネ","テンサイ","エゴマ","キヌア","ハトムギ","モロコシ","シコクビエ","ヒマ","シナモンノキ","チョウジ","バニラ"],
            "観葉植物・花卉": ["モンステラ","ポトス","フィカス・ウンベラータ","ガジュマル","パキラ","ドラセナ","サンスベリア","アグラオネマ","ディフェンバキア","カラテア","マランタ","アロカシア","クワズイモ","シェフレラ","アレカヤシ","テーブルヤシ","シュロチク","オリヅルラン","アスプレニウム","ビカクシダ","アジアンタム","ネフロレピス","ペペロミア","ベゴニア","アンスリウム","スパティフィラム","シクラメン","プリムラ","パンジー","ビオラ","ペチュニア","サフィニア","マリーゴールド","ジニア","ダリア","ガーベラ","トルコギキョウ","キンギョソウ","ストック","フリージア","ラナンキュラス","アネモネ","ヒヤシンス","ムスカリ","クロッカス","スノードロップ","アマリリス","グラジオラス","カンナ","アガパンサス","アリウム","デルフィニウム","ルピナス","ジギタリス","ホリホック","クレマチス","ブーゲンビリア","ハイビスカス","プルメリア","ジャスミン","クチナシ","キンモクセイ","ジンチョウゲ","ミモザ","ゼラニウム","セダム","エケベリア","ハオルチア","アガベ","リトープス","コノフィツム"],
            "野菜・香草": ["アスパラガス","アーティチョーク","ルッコラ","クレソン","エンダイブ","チコリ","ケール","芽キャベツ","コールラビ","フェンネル","ディル","チャービル","タラゴン","オレガノ","タイム","セージ","レモングラス","パクチー","ミョウガ","フキ","ウド","タラノキ","ヤーコン","キクイモ","オクラ","ゴーヤ","ズッキーニ","ヘチマ","トウガン","ハヤトウリ","クワイ","ユリ根"],
            "果樹・熱帯植物": ["ライチ","ランブータン","マンゴスチン","ドリアン","ジャックフルーツ","パッションフルーツ","ドラゴンフルーツ","グアバ","アセロラ","フェイジョア","ポポー","アケビ","ザクロ","イチジク","ビワ","ナツメ","カリン","ブルーベリー","ラズベリー","ブラックベリー","クランベリー","カシス","グーズベリー","マルベリー","ピスタチオ","アーモンド","カシューナッツ","マカダミア","ブラジルナッツ"],
            "植物の分類": ["植物","被子植物","裸子植物","シダ植物","コケ植物","樹木","草本","単子葉類","真正双子葉類"],
            "その他の樹木・草花・作物": ["トマト","キャベツ","レタス","ニンジン","ダイコン","タマネギ","リンゴ","ミカン","バナナ","ブドウ","オリーブ","ヤシ","ココヤシ","アブラヤシ","サボテン","アロエ","リュウゼツラン","ラベンダー","ミント","バジル","ローズマリー","シソ","パセリ","セロリ","ホウレンソウ","コマツナ","ハクサイ","ブロッコリー","カリフラワー","キュウリ","ナス","ピーマン","カボチャ","スイカ","メロン","イチゴ","モモ","ナシ","ウメ","サクランボ","キウイ","パイナップル","マンゴー","アボカド","レモン","ユズ","グレープフルーツ","オレンジ","チャ","コーヒーノキ","カカオ","サトウキビ","ソバ","オオムギ","ライムギ","エンバク","アワ","キビ","ヒエ","ゴマ","ラッカセイ","エンドウ","インゲン","アズキ","ソラマメ","レンコン","ゴボウ","ヤマイモ","サトイモ","ショウガ","ニンニク","ネギ","ニラ","ワサビ"],
        }
        human={
            "筋肉": ["筋肉","骨格筋","平滑筋","心筋","前頭筋","後頭筋","眼輪筋","口輪筋","頬筋","大頬骨筋","小頬骨筋","咬筋","側頭筋","内側翼突筋","外側翼突筋","胸鎖乳突筋","斜角筋","広頸筋","僧帽筋","広背筋","大菱形筋","小菱形筋","肩甲挙筋","大胸筋","小胸筋","前鋸筋","鎖骨下筋","三角筋","棘上筋","棘下筋","小円筋","大円筋","肩甲下筋","上腕二頭筋","上腕三頭筋","上腕筋","烏口腕筋","腕橈骨筋","円回内筋","方形回内筋","回外筋","橈側手根屈筋","尺側手根屈筋","長掌筋","浅指屈筋","深指屈筋","長母指屈筋","総指伸筋","示指伸筋","小指伸筋","長橈側手根伸筋","短橈側手根伸筋","尺側手根伸筋","長母指伸筋","短母指伸筋","長母指外転筋","短母指外転筋","短母指屈筋","母指対立筋","母指内転筋","小指外転筋","小指対立筋","短小指屈筋","虫様筋","背側骨間筋","掌側骨間筋","横隔膜","外肋間筋","内肋間筋","最内肋間筋","腹直筋","外腹斜筋","内腹斜筋","腹横筋","腰方形筋","脊柱起立筋","腸肋筋","最長筋","棘筋","多裂筋","回旋筋","半棘筋","頭板状筋","頸板状筋","大腰筋","小腰筋","腸骨筋","大殿筋","中殿筋","小殿筋","梨状筋","内閉鎖筋","外閉鎖筋","上双子筋","下双子筋","大腿方形筋","大腿筋膜張筋","縫工筋","大腿直筋","外側広筋","内側広筋","中間広筋","大腿二頭筋","半腱様筋","半膜様筋","長内転筋","短内転筋","大内転筋","薄筋","恥骨筋","前脛骨筋","後脛骨筋","長腓骨筋","短腓骨筋","第三腓骨筋","腓腹筋","ヒラメ筋","足底筋","膝窩筋","長趾屈筋","長母趾屈筋","長趾伸筋","長母趾伸筋","短趾伸筋","短母趾伸筋","短趾屈筋","短母趾屈筋","母趾外転筋","母趾内転筋","足底方形筋","足底骨間筋","肛門挙筋","尾骨筋","外肛門括約筋","外尿道括約筋","上直筋","下直筋","内直筋","外直筋","上斜筋","下斜筋","上眼瞼挙筋","オトガイ舌筋","茎突舌筋","舌骨舌筋","顎舌骨筋","顎二腹筋","茎突舌骨筋","オトガイ舌骨筋","胸骨舌骨筋","肩甲舌骨筋","胸骨甲状筋","甲状舌骨筋"],
            "骨": ["骨","頭蓋骨","前頭骨","頭頂骨","側頭骨","後頭骨","蝶形骨","篩骨","鼻骨","涙骨","頬骨","上顎骨","下顎骨","口蓋骨","鋤骨","下鼻甲介","舌骨","ツチ骨","キヌタ骨","アブミ骨","頸椎","環椎","軸椎","胸椎","腰椎","仙骨","尾骨","胸骨","肋骨","鎖骨","肩甲骨","上腕骨","橈骨","尺骨","舟状骨","月状骨","三角骨","豆状骨","大菱形骨","小菱形骨","有頭骨","有鉤骨","中手骨","手指基節骨","手指中節骨","手指末節骨","寛骨","腸骨","坐骨","恥骨","大腿骨","膝蓋骨","脛骨","腓骨","距骨","踵骨","足舟状骨","立方骨","内側楔状骨","中間楔状骨","外側楔状骨","中足骨","足趾基節骨","足趾中節骨","足趾末節骨","種子骨","第1頸椎","第2頸椎","第3頸椎","第4頸椎","第5頸椎","第6頸椎","第7頸椎","第1胸椎","第2胸椎","第3胸椎","第4胸椎","第5胸椎","第6胸椎","第7胸椎","第8胸椎","第9胸椎","第10胸椎","第11胸椎","第12胸椎","第1腰椎","第2腰椎","第3腰椎","第4腰椎","第5腰椎","第1肋骨","第2肋骨","第3肋骨","第4肋骨","第5肋骨","第6肋骨","第7肋骨","第8肋骨","第9肋骨","第10肋骨","第11肋骨","第12肋骨","第1中手骨","第2中手骨","第3中手骨","第4中手骨","第5中手骨","第1中足骨","第2中足骨","第3中足骨","第4中足骨","第5中足骨"],
            "靭帯": ["靭帯","前十字靭帯","後十字靭帯","内側側副靭帯","外側側副靭帯","膝蓋靭帯","前距腓靭帯","後距腓靭帯","踵腓靭帯","三角靭帯","前脛腓靭帯","後脛腓靭帯","足底踵舟靭帯","長足底靭帯","短足底靭帯","腸骨大腿靭帯","恥骨大腿靭帯","坐骨大腿靭帯","大腿骨頭靭帯","仙結節靭帯","仙棘靭帯","腸腰靭帯","前仙腸靭帯","後仙腸靭帯","骨間仙腸靭帯","前縦靭帯","後縦靭帯","黄色靭帯","棘上靭帯","棘間靭帯","横突間靭帯","項靭帯","翼状靭帯","環椎横靭帯","歯尖靭帯","烏口肩峰靭帯","烏口鎖骨靭帯","円錐靭帯","菱形靭帯","肩鎖靭帯","烏口上腕靭帯","関節上腕靭帯","橈骨輪状靭帯","尺側側副靭帯","橈側側副靭帯","手根間靭帯","掌側橈骨手根靭帯","背側橈骨手根靭帯","横手根靭帯","胸鎖靭帯","肋鎖靭帯","肋骨頭放射状靭帯","肋横突靭帯"],
            "内臓": ["内臓","心臓","肺","胃","肝臓","腎臓","小腸","大腸","膀胱","食道","十二指腸","空腸","回腸","盲腸","虫垂","結腸","上行結腸","横行結腸","下行結腸","S状結腸","直腸","肛門","胆嚢","膵臓","胆管","咽頭","喉頭","気管","気管支","細気管支","肺胞","腎盂","尿管","尿道","下垂体","松果体","甲状腺","副甲状腺","副腎","脾臓","胸腺","扁桃","リンパ節","精巣","精巣上体","精管","精嚢","前立腺","尿道球腺","卵巣","卵管","子宮","子宮頸部","膣","膵管","総胆管","腎皮質","腎髄質","子宮内膜","脳","大脳","小脳","脳幹","視床","視床下部","延髄","橋","中脳","脊髄"],
            "組織": ["組織","上皮組織","単層扁平上皮","単層立方上皮","単層円柱上皮","多列上皮","重層扁平上皮","移行上皮","腺上皮","結合組織","疎性結合組織","密性結合組織","細網組織","脂肪組織","白色脂肪組織","褐色脂肪組織","骨組織","緻密骨","海綿骨","骨膜","骨髄","赤色骨髄","黄色骨髄","筋組織","神経組織","脂肪","筋膜","関節包","滑膜","粘膜","漿膜","腹膜","胸膜","心膜","腸間膜","髄膜","硬膜","くも膜","軟膜"],
            "血球": ["赤血球","白血球","血小板","網赤血球","顆粒球","好中球","好酸球","好塩基球","リンパ球","単球","T細胞","B細胞","NK細胞","ヘルパーT細胞","細胞傷害性T細胞","制御性T細胞","記憶T細胞","記憶B細胞"],
            "人体細胞": ["細胞","造血幹細胞","間葉系幹細胞","神経幹細胞","上皮幹細胞","神経細胞","星状膠細胞","希突起膠細胞","ミクログリア","シュワン細胞","上衣細胞","脂肪細胞","白色脂肪細胞","褐色脂肪細胞","骨細胞","骨芽細胞","破骨細胞","軟骨細胞","線維芽細胞","筋線維","筋衛星細胞","心筋細胞","平滑筋細胞","血管内皮細胞","周皮細胞","上皮細胞","角化細胞","メラノサイト","ランゲルハンス細胞","メルケル細胞","マクロファージ","樹状細胞","肥満細胞","形質細胞","巨核球","肝細胞","クッパー細胞","肝星細胞","胆管上皮細胞","膵腺房細胞","膵島α細胞","膵島β細胞","膵島δ細胞","胃壁細胞","胃主細胞","杯細胞","パネート細胞","腸管吸収上皮細胞","腸内分泌細胞","M細胞","肺胞I型細胞","肺胞II型細胞","肺胞マクロファージ","線毛上皮細胞","クラブ細胞","足細胞","メサンギウム細胞","尿細管上皮細胞","甲状腺濾胞細胞","傍濾胞細胞","副甲状腺主細胞","クロム親和性細胞","精子","卵母細胞","セルトリ細胞","ライディッヒ細胞","顆粒膜細胞","莢膜細胞","桿体細胞","錐体細胞","網膜色素上皮細胞","有毛細胞","嗅細胞","味細胞","乳腺上皮細胞"],
            "細胞小器官": ["核","核小体","ミトコンドリア","リボソーム","粗面小胞体","滑面小胞体","小胞体","ゴルジ体","リソソーム","ペルオキシソーム","エンドソーム","初期エンドソーム","後期エンドソーム","中心体","中心小体","分泌小胞","輸送小胞","オートファゴソーム","プロテアソーム","メラノソーム","脂肪滴"],
            "細胞構造": ["細胞膜","細胞質","細胞質基質","細胞骨格","微小管","アクチンフィラメント","中間径フィラメント","核膜","核膜孔","核ラミナ","核質","クロマチン","染色体","テロメア","セントロメア","ミトコンドリア外膜","ミトコンドリア内膜","クリステ","ミトコンドリア基質","微絨毛","線毛","鞭毛","基底小体","密着結合","接着結合","デスモソーム","ヘミデスモソーム","ギャップ結合"],
            "体液": ["体液","血液","血漿","血清","リンパ液","組織液","細胞内液","細胞外液","脳脊髄液","滑液","唾液","涙液","汗","胃液","腸液","膵液","胆汁","尿","房水","硝子体液","内リンパ液","外リンパ液","胸水","腹水","心嚢液","精液","羊水","乳汁","粘液","鼻汁（鼻水）","皮脂"],
            "血管": ["血管","動脈","静脈","毛細血管","細動脈","細静脈","大動脈","上行大動脈","大動脈弓","胸大動脈","腹大動脈","冠状動脈","総頸動脈","内頸動脈","外頸動脈","椎骨動脈","脳底動脈","前大脳動脈","中大脳動脈","後大脳動脈","鎖骨下動脈","腋窩動脈","上腕動脈","橈骨動脈","尺骨動脈","腹腔動脈","肝動脈","脾動脈","腎動脈","上腸間膜動脈","下腸間膜動脈","総腸骨動脈","内腸骨動脈","外腸骨動脈","大腿動脈","膝窩動脈","前脛骨動脈","後脛骨動脈","肺動脈","肺静脈","上大静脈","下大静脈","門脈","肝静脈","腎静脈","内頸静脈","外頸静脈","鎖骨下静脈","腕頭静脈","奇静脈","大伏在静脈","小伏在静脈","大腿静脈","膝窩静脈","リンパ管","毛細リンパ管","胸管"],
            "神経": ["神経","末梢神経","脳神経","脊髄神経","自律神経","交感神経","副交感神経","感覚神経","運動神経","嗅神経","視神経","動眼神経","滑車神経","三叉神経","外転神経","顔面神経","内耳神経","舌咽神経","迷走神経","副神経","舌下神経","頸神経","胸神経","腰神経","仙骨神経","尾骨神経","横隔神経","腋窩神経","筋皮神経","正中神経","尺骨神経","橈骨神経","大腿神経","閉鎖神経","坐骨神経","脛骨神経","総腓骨神経","浅腓骨神経","深腓骨神経","陰部神経","肋間神経"],
            "腱": ["腱","アキレス腱","膝蓋腱","大腿四頭筋腱","上腕二頭筋腱","上腕三頭筋腱","棘上筋腱","棘下筋腱","肩甲下筋腱","小円筋腱","長母指屈筋腱","深指屈筋腱","浅指屈筋腱","総指伸筋腱","前脛骨筋腱","後脛骨筋腱","長腓骨筋腱","短腓骨筋腱","長母趾屈筋腱","長趾屈筋腱","長母趾伸筋腱","長趾伸筋腱","腱膜","腱鞘"],
            "軟骨": ["軟骨","硝子軟骨","弾性軟骨","線維軟骨","関節軟骨","肋軟骨","鼻中隔軟骨","耳介軟骨","甲状軟骨","輪状軟骨","披裂軟骨","喉頭蓋軟骨","気管軟骨","気管支軟骨","半月板","椎間板","関節唇"],
            "生体分子": ["DNA","RNA","mRNA","tRNA","rRNA","miRNA","タンパク質","アミノ酸","ペプチド","酵素","抗体","ヘモグロビン","ミオグロビン","アルブミン","コラーゲン","エラスチン","ケラチン","アクチン","ミオシン","チューブリン","脂質","リン脂質","コレステロール","中性脂肪","脂肪酸","糖質","グルコース","グリコーゲン","ヒアルロン酸","プロテオグリカン","ATP","ADP","NADH","FAD","ホルモン","インスリン","グルカゴン","アドレナリン","セロトニン","ドーパミン","アセチルコリン","ビタミン","グリシン","アラニン","バリン","ロイシン","イソロイシン","セリン","トレオニン","システイン","メチオニン","アスパラギン酸","グルタミン酸","アスパラギン","グルタミン","リシン","アルギニン","ヒスチジン","フェニルアラニン","チロシン","トリプトファン","プロリン","フィブリン","フィブリノゲン","トロンビン","トロポニン","トロポミオシン","デスミン","ビメンチン","ラミニン","フィブロネクチン","ヘパラン硫酸","コンドロイチン硫酸","ケラタン硫酸","スフィンゴミエリン","セラミド","テストステロン","エストラジオール","プロゲステロン","コルチゾール","メラトニン","オキシトシン","バソプレシン","ヒスタミン","ノルアドレナリン","GABA","クレアチン","クレアチニン","尿素","尿酸","ビリルビン","乳酸","ピルビン酸"],
            "関節": ["関節","線維性関節","軟骨性関節","滑膜関節","頭蓋縫合","冠状縫合","矢状縫合","ラムダ縫合","鱗状縫合","顎関節","歯槽関節","環椎後頭関節","正中環軸関節","外側環軸関節","椎間関節","椎体間結合","鈎椎関節","肋椎関節","肋骨頭関節","肋横突関節","胸肋関節","肋軟骨結合","胸鎖関節","肩鎖関節","肩関節","肩甲上腕関節","肘関節","腕尺関節","腕橈関節","近位橈尺関節","遠位橈尺関節","橈骨手根関節","手根中央関節","手根間関節","手根中手関節","母指手根中手関節","中手間関節","中手指節関節","手指近位指節間関節","手指遠位指節間関節","母指指節間関節","仙腸関節","恥骨結合","腰仙関節","仙尾関節","股関節","膝関節","大腿脛骨関節","膝蓋大腿関節","近位脛腓関節","遠位脛腓結合","足関節","距腿関節","距骨下関節","距踵舟関節","踵立方関節","横足根関節","楔舟関節","楔間関節","足根中足関節","中足間関節","中足趾節関節","足趾近位趾節間関節","足趾遠位趾節間関節","母趾趾節間関節"],
            "修復・変性組織": ["瘢痕組織","線維性瘢痕","肥厚性瘢痕","ケロイド","肉芽組織","線維化組織","癒着組織","変性組織","壊死組織","炎症組織","石灰化組織","仮骨","線維軟骨性仮骨","骨性仮骨"],
            "皮膚・皮膚付属器": ["皮膚","表皮","真皮","皮下組織","皮下脂肪","頭皮","角質層","透明層","顆粒層","有棘層","基底層","真皮乳頭層","真皮網状層","毛髪","体毛","産毛","終毛","毛穴","毛包","毛根","毛幹","毛球","毛乳頭","毛母細胞","毛小皮","毛皮質","毛髄質","内毛根鞘","外毛根鞘","立毛筋","皮脂腺","汗腺","エクリン汗腺","アポクリン汗腺","汗管","汗孔","爪","爪甲","爪母","爪床","爪郭","爪半月","爪上皮"],
            "眼・視覚器": ["目","眼球","眼窩","眼瞼","上眼瞼","下眼瞼","睫毛","眉毛","結膜","眼瞼結膜","眼球結膜","角膜","角膜上皮","角膜実質","角膜内皮","ボーマン膜","デスメ膜","強膜","脈絡膜","虹彩","瞳孔","毛様体","毛様体突起","毛様体筋","水晶体","水晶体嚢","水晶体線維","チン小帯","硝子体","網膜","網膜色素上皮","黄斑","中心窩","視神経乳頭","前房","後房","隅角","線維柱帯","シュレム管","涙腺","涙点","涙小管","涙嚢","鼻涙管","マイボーム腺"],
            "鼻・嗅覚器": ["鼻","外鼻","鼻尖","鼻翼","鼻背","鼻孔","鼻前庭","鼻毛","鼻腔","鼻中隔","鼻中隔粘膜","鼻粘膜","呼吸上皮","嗅上皮","嗅腺","嗅球","嗅索","上鼻甲介","中鼻甲介","上鼻道","中鼻道","下鼻道","総鼻道","後鼻孔","副鼻腔","上顎洞","前頭洞","篩骨洞","蝶形骨洞","鼻涙管開口部","鼻咽腔"],
            "耳・聴覚器・平衡器": ["耳","外耳","耳介","耳輪","対耳輪","耳珠","対珠","耳垂","耳甲介","外耳道","耳垢腺","鼓膜","鼓膜緊張部","鼓膜弛緩部","中耳","鼓室","耳小骨","耳管","乳突蜂巣","内耳","骨迷路","膜迷路","蝸牛","蝸牛管","前庭階","鼓室階","基底膜","前庭膜","コルチ器","蓋膜","血管条","らせん神経節","前庭","卵形嚢","球形嚢","半規管","前半規管","後半規管","外側半規管","膨大部","膨大部稜","耳石膜","平衡斑","蝸牛神経","前庭神経"],
            "口腔・味覚器": ["口","口腔","口唇","上唇","下唇","口角","頬粘膜","口腔粘膜","口腔前庭","口腔底","硬口蓋","軟口蓋","口蓋垂","口蓋弓","舌","舌尖","舌体","舌根","舌背","舌下面","舌小帯","糸状乳頭","茸状乳頭","葉状乳頭","有郭乳頭","味蕾","歯","乳歯","永久歯","切歯","犬歯","小臼歯","大臼歯","智歯","歯冠","歯頸","歯根","歯髄","歯髄腔","根管","根尖","エナメル質","象牙質","セメント質","歯根膜","歯肉","歯肉溝","歯槽骨","唾液腺","耳下腺","顎下腺","舌下腺","小唾液腺","耳下腺管","顎下腺管","舌下腺管"],
            "全身・体表部位": ["人体","頭部","顔","額","こめかみ","頬","顎","頸部","首","肩","胸部","腹部","背中","腰","骨盤部","臀部","会陰","上腕","前腕","手","手掌","手背","指","母指","示指","中指","環指","小指","大腿","太もも","膝","下腿","ふくらはぎ","足","足背","足の裏","足指","踵","腋窩","鼠径部","臍","乳房","乳頭","乳輪"],
            "脳・中枢神経構造": ["大脳皮質","前頭葉","頭頂葉","側頭葉","後頭葉","島皮質","海馬","扁桃体","基底核","尾状核","被殻","淡蒼球","黒質","赤核","歯状核","脳梁","内包","外包","脳弓","側脳室","第三脳室","第四脳室","脈絡叢","脊髄前角","脊髄後角","白質","灰白質"],
            "細胞外基質・膜": ["細胞外基質","間質","深筋膜","浅筋膜","軟骨膜","粘膜下層","筋層","外膜","内膜","弾性線維","膠原線維","細網線維"],
            "免疫・造血構造": ["パイエル板","胸腺皮質","胸腺髄質","脾白髄","脾赤髄","リンパ濾胞","胚中心"],
            "毛髪・毛髪色素": ["黒髪","白髪","灰色毛","色素を失った毛髪","色素が減少した毛髪","キューティクル","コルテックス","メデュラ","メラニン","ユーメラニン","フェオメラニン","チロシナーゼ"],
            "頭頸部・顔面詳細": ["帽状腱膜","頭皮疎性結合組織","頭蓋骨膜","側頭筋膜","耳下腺咬筋筋膜","頬脂肪体","眼窩脂肪","鼻根","鼻柱","人中","赤唇","オトガイ","鼻唇溝","側頭窩","側頭下窩","翼口蓋窩","前頭洞口","梨状口","大後頭孔","視神経管","上眼窩裂","下眼窩裂","正円孔","卵円孔","棘孔","頸静脈孔","舌下神経管","内耳道","茎乳突孔","頸動脈管","破裂孔","乳様突起","茎状突起","翼状突起","鶏冠","篩板","トルコ鞍","下垂体窩","斜台","後頭顆","下顎頭","下顎頸","筋突起","下顎枝","下顎角","下顎管","オトガイ孔","下顎孔","眼窩下孔","眼窩上切痕","顎関節円板","顎関節包","外側靭帯","蝶下顎靭帯","茎突下顎靭帯","頸動脈鞘","頸筋膜","椎前筋膜","気管前筋膜","咽頭後間隙","頸動脈洞","頸動脈小体"],
            "頭頸部筋詳細": ["皺眉筋","鼻根筋","鼻筋","鼻中隔下制筋","上唇鼻翼挙筋","上唇挙筋","口角挙筋","笑筋","口角下制筋","下唇下制筋","オトガイ筋","前耳介筋","上耳介筋","後耳介筋","上縦舌筋","下縦舌筋","横舌筋","垂直舌筋","口蓋舌筋","口蓋咽頭筋","口蓋帆張筋","口蓋帆挙筋","口蓋垂筋","上咽頭収縮筋","中咽頭収縮筋","下咽頭収縮筋","茎突咽頭筋","耳管咽頭筋","輪状甲状筋","後輪状披裂筋","外側輪状披裂筋","甲状披裂筋","声帯筋","横披裂筋","斜披裂筋","披裂喉頭蓋筋","頭長筋","頸長筋","前頭直筋","外側頭直筋","大後頭直筋","小後頭直筋","上頭斜筋","下頭斜筋","前斜角筋","中斜角筋","後斜角筋","頭半棘筋","頸半棘筋","頭最長筋","頸最長筋"],
            "脳・神経解剖詳細": ["中心前回","中心後回","上前頭回","中前頭回","下前頭回","直回","眼窩回","帯状回","海馬傍回","鉤","紡錘状回","舌状回","楔部","楔前部","上頭頂小葉","下頭頂小葉","縁上回","角回","上側頭回","中側頭回","下側頭回","横側頭回","中心溝","外側溝","頭頂後頭溝","鳥距溝","帯状溝","上側頭溝","下側頭溝","前頭極","側頭極","後頭極","運動野","体性感覚野","一次視覚野","一次聴覚野","前頭前野","ブローカ野","ウェルニッケ野","歯状回","海馬台","海馬CA1","海馬CA2","海馬CA3","海馬CA4","側坐核","前障","視床下核","視床前核","視床背内側核","外側膝状体","内側膝状体","視床枕","視交叉上核","視索上核","室傍核","弓状核","乳頭体","漏斗","下垂体前葉","下垂体後葉","下垂体中間葉","小脳虫部","小脳半球","小脳扁桃","片葉","小節","前葉（小脳）","後葉（小脳）","室頂核","球状核","栓状核","上小脳脚","中小脳脚","下小脳脚","上丘","下丘","大脳脚","中脳水道","橋核","青斑核","縫線核","孤束核","疑核","迷走神経背側核","下オリーブ核","錐体","錐体交叉","薄束核","楔状束核","網様体","透明中隔","前交連","後交連","脳梁膝","脳梁体","脳梁膨大","放線冠","視放線","聴放線","皮質脊髄路","皮質核路","脊髄視床路","内側毛帯","外側毛帯","内側縦束","くも膜顆粒","くも膜下腔","硬膜下腔","大脳鎌","小脳テント","大槽","橋槽","脚間槽","視交叉槽","室間孔","第四脳室正中口","第四脳室外側口"],
            "眼・耳・鼻詳細": ["瞳孔括約筋","瞳孔散大筋","虹彩実質","虹彩色素上皮","角膜輪部","強膜岬","上強膜","テノン嚢","眼窩隔膜","瞼板","上瞼板筋","下瞼板筋","涙丘","半月ひだ","結膜円蓋","ツァイス腺","モル腺","涙腺眼窩部","涙腺眼瞼部","網膜神経線維層","網膜神経節細胞層","内網状層","内顆粒層","外網状層","外顆粒層","外境界膜","内境界膜","視細胞層","網膜双極細胞","網膜水平細胞","網膜アマクリン細胞","網膜神経節細胞","ミュラー細胞","視交叉","視索","中心網膜動脈","中心網膜静脈","耳輪脚","舟状窩","三角窩","耳甲介腔","耳甲介艇","珠間切痕","鼓膜臍","ツチ骨頭","ツチ骨柄","キヌタ骨体","キヌタ骨長脚","キヌタ骨短脚","アブミ骨底","前庭窓","蝸牛窓","鼓膜張筋","アブミ骨筋","耳管軟骨","耳管咽頭口","耳管鼓室口","蝸牛軸","骨らせん板","らせん靭帯","内有毛細胞","外有毛細胞","ダイテルス細胞","ヘンゼン細胞","柱細胞","内リンパ嚢","内リンパ管","前庭神経節","耳石","鼻翼軟骨","外側鼻軟骨","小鼻翼軟骨","鼻中隔軟骨膜","下鼻甲介粘膜","嗅裂","蝶篩陥凹","半月裂孔","篩骨胞","篩骨漏斗","キーゼルバッハ部位","嗅神経線維","嗅覚支持細胞","嗅覚基底細胞"],
            "口腔・咽喉詳細": ["上咽頭","中咽頭","下咽頭","口蓋扁桃","咽頭扁桃","舌扁桃","耳管扁桃","ワルダイエル咽頭輪","扁桃陰窩","口蓋舌弓","口蓋咽頭弓","舌盲孔","舌分界溝","舌正中溝","舌中隔","味孔","味覚受容細胞","舌下ひだ","舌下小丘","歯間乳頭","遊離歯肉","付着歯肉","歯肉上皮","接合上皮","歯槽頂","歯槽硬線","象牙細管","象牙芽細胞","エナメル芽細胞","セメント芽細胞","歯髄角","根尖孔","歯根分岐部","唾液腺腺房","介在部導管","線条部導管","喉頭前庭","喉頭室","声帯","仮声帯","声帯靭帯","声門","声門裂","声門下腔","喉頭蓋","喉頭蓋谷","梨状陥凹","披裂喉頭蓋ひだ","小角軟骨","楔状軟骨","甲状舌骨膜","輪状甲状膜","輪状甲状関節","輪状披裂関節"],
            "胸部・心臓・肺詳細": ["右心房","左心房","右心室","左心室","心房中隔","心室中隔","心尖","心底","右心耳","左心耳","三尖弁","僧帽弁","大動脈弁","肺動脈弁","腱索","乳頭筋","肉柱","櫛状筋","卵円窩","冠状静脈洞","洞房結節","房室結節","ヒス束","右脚","左脚","プルキンエ線維","心内膜","心外膜","心膜腔","線維性心膜","漿液性心膜","右冠状動脈","左冠状動脈","前下行枝","回旋枝","後下行枝","肺尖","肺底","肺門","右肺上葉","右肺中葉","右肺下葉","左肺上葉","左肺下葉","舌区","肺小葉","肺腺房","主気管支","葉気管支","区域気管支","終末細気管支","呼吸細気管支","肺胞管","肺胞嚢","肺胞中隔","臓側胸膜","壁側胸膜","胸膜腔","肋骨横隔洞","縦隔","前縦隔","中縦隔","後縦隔","上縦隔","横隔膜腱中心","大動脈裂孔","食道裂孔","大静脈孔"],
            "腹部・消化器詳細": ["食道粘膜","食道括約筋","噴門","胃底","胃体","胃角","幽門前庭","幽門管","幽門括約筋","胃小窩","胃腺","胃粘膜","胃大彎","胃小彎","十二指腸球部","大十二指腸乳頭","小十二指腸乳頭","輪状ひだ","腸絨毛","腸陰窩","乳び管","回盲弁","結腸ひも","結腸膨起","腹膜垂","直腸膨大部","肛門管","歯状線","肛門柱","内肛門括約筋","肝右葉","肝左葉","尾状葉","方形葉","肝門","肝小葉","中心静脈","肝類洞","ディッセ腔","毛細胆管","肝管","右肝管","左肝管","総肝管","胆嚢管","胆嚢底","胆嚢体","胆嚢頸","膵頭","膵体","膵尾","膵鉤状突起","主膵管","副膵管","ランゲルハンス島","オッディ括約筋","大網","小網","網嚢","肝鎌状間膜","肝円索","脾門","脾柱","脾洞"],
            "泌尿・生殖・内分泌詳細": ["腎被膜","腎柱","腎錐体","腎乳頭","小腎杯","大腎杯","腎門","腎洞","ネフロン","腎小体","糸球体","ボーマン嚢","近位尿細管","ヘンレ係蹄","遠位尿細管","集合管","緻密斑","傍糸球体細胞","輸入細動脈","輸出細動脈","膀胱三角","膀胱頂","膀胱底","膀胱頸","排尿筋","内尿道括約筋","尿管口","内尿道口","外尿道口","副腎皮質","副腎髄質","球状層","束状層","網状層","甲状腺右葉","甲状腺左葉","甲状腺峡部","甲状腺濾胞","甲状腺コロイド","精細管","精巣網","精巣輸出管","精巣白膜","精索","精管膨大部","射精管","前立腺移行域","前立腺辺縁域","前立腺中心域","陰茎海綿体","尿道海綿体","亀頭","包皮","陰嚢","卵巣皮質","卵巣髄質","原始卵胞","一次卵胞","二次卵胞","成熟卵胞","黄体","白体","卵管采","卵管漏斗","卵管膨大部","卵管峡部","子宮底","子宮体","子宮筋層","子宮外膜","子宮頸管","内子宮口","外子宮口","膣円蓋","大陰唇","小陰唇","陰核","前庭球","大前庭腺","小前庭腺","乳腺小葉","乳管","乳腺腺房"],
            "四肢・体幹詳細": ["肩峰","烏口突起","肩甲棘","肩甲切痕","関節窩","上腕骨頭","大結節","小結節","結節間溝","上腕骨小頭","上腕骨滑車","内側上顆","外側上顆","肘頭","橈骨頭","橈骨茎状突起","尺骨茎状突起","手根管","ギヨン管","手掌腱膜","伸筋支帯","屈筋支帯","母指球","小指球","三角線維軟骨複合体","橈骨粗面","腸骨稜","上前腸骨棘","下前腸骨棘","上後腸骨棘","下後腸骨棘","坐骨結節","坐骨棘","寛骨臼","閉鎖孔","大腿骨頸","大転子","小転子","粗線","大腿骨内側顆","大腿骨外側顆","脛骨粗面","脛骨内側顆","脛骨外側顆","腓骨頭","内果","外果","踵骨隆起","足根管","足底腱膜","腸脛靭帯","内側半月板","外側半月板","膝蓋下脂肪体","膝蓋上嚢","肩峰下滑液包","肘頭滑液包","膝蓋前滑液包","鵞足","腹直筋鞘","白線","鼠径管","鼠径靭帯","深鼠径輪","浅鼠径輪","胸腰筋膜","骨盤底筋膜","会陰膜"],
            "頭頸部血管・神経・リンパ詳細": ["上甲状腺動脈","舌動脈","顔面動脈","後頭動脈","後耳介動脈","浅側頭動脈","顎動脈","上行咽頭動脈","中硬膜動脈","眼動脈","前交通動脈","後交通動脈","上小脳動脈","前下小脳動脈","後下小脳動脈","上矢状静脈洞","下矢状静脈洞","直静脈洞","横静脈洞","S状静脈洞","海綿静脈洞","上錐体静脈洞","下錐体静脈洞","顔面静脈","舌静脈","前頸静脈","眼神経","上顎神経","下顎神経","三叉神経節","毛様体神経節","翼口蓋神経節","耳神経節","顎下神経節","膝神経節","眼窩上神経","眼窩下神経","鼻毛様体神経","涙腺神経","前頭神経","下歯槽神経","舌神経","頬神経","耳介側頭神経","オトガイ神経","大錐体神経","鼓索神経","上喉頭神経","反回神経","頸神経叢","大後頭神経","小後頭神経","大耳介神経","頸横神経","鎖骨上神経","上頸神経節","中頸神経節","星状神経節","後頭リンパ節","耳介前リンパ節","耳介後リンパ節","顎下リンパ節","オトガイ下リンパ節","咽頭後リンパ節","浅頸リンパ節","深頸リンパ節","鎖骨上リンパ節"],
            "永久歯個別名称": ["永久歯・上顎右中切歯","永久歯・上顎右側切歯","永久歯・上顎右犬歯","永久歯・上顎右第一小臼歯","永久歯・上顎右第二小臼歯","永久歯・上顎右第一大臼歯","永久歯・上顎右第二大臼歯","永久歯・上顎右第三大臼歯","永久歯・上顎左中切歯","永久歯・上顎左側切歯","永久歯・上顎左犬歯","永久歯・上顎左第一小臼歯","永久歯・上顎左第二小臼歯","永久歯・上顎左第一大臼歯","永久歯・上顎左第二大臼歯","永久歯・上顎左第三大臼歯","永久歯・下顎右中切歯","永久歯・下顎右側切歯","永久歯・下顎右犬歯","永久歯・下顎右第一小臼歯","永久歯・下顎右第二小臼歯","永久歯・下顎右第一大臼歯","永久歯・下顎右第二大臼歯","永久歯・下顎右第三大臼歯","永久歯・下顎左中切歯","永久歯・下顎左側切歯","永久歯・下顎左犬歯","永久歯・下顎左第一小臼歯","永久歯・下顎左第二小臼歯","永久歯・下顎左第一大臼歯","永久歯・下顎左第二大臼歯","永久歯・下顎左第三大臼歯"],
            "乳歯個別名称": ["乳歯・上顎右中切歯","乳歯・上顎右側切歯","乳歯・上顎右犬歯","乳歯・上顎右第一乳臼歯","乳歯・上顎右第二乳臼歯","乳歯・上顎左中切歯","乳歯・上顎左側切歯","乳歯・上顎左犬歯","乳歯・上顎左第一乳臼歯","乳歯・上顎左第二乳臼歯","乳歯・下顎右中切歯","乳歯・下顎右側切歯","乳歯・下顎右犬歯","乳歯・下顎右第一乳臼歯","乳歯・下顎右第二乳臼歯","乳歯・下顎左中切歯","乳歯・下顎左側切歯","乳歯・下顎左犬歯","乳歯・下顎左第一乳臼歯","乳歯・下顎左第二乳臼歯"],
            "全身動脈分枝": ["胸肩峰動脈","外側胸動脈","肩甲下動脈","胸背動脈","肩甲回旋動脈","前上腕回旋動脈","後上腕回旋動脈","上腕深動脈","上尺側側副動脈","下尺側側副動脈","橈側反回動脈","尺側反回動脈","総骨間動脈","前骨間動脈","後骨間動脈","浅掌動脈弓","深掌動脈弓","総掌側指動脈","固有掌側指動脈","母指主動脈","内胸動脈","筋横隔動脈","上腹壁動脈","下腹壁動脈","後肋間動脈","腰動脈","上横隔動脈","下横隔動脈","左胃動脈","右胃動脈","胃十二指腸動脈","右胃大網動脈","左胃大網動脈","短胃動脈","総肝動脈","固有肝動脈","胆嚢動脈","上膵十二指腸動脈","下膵十二指腸動脈","空腸動脈","回腸動脈","回結腸動脈","右結腸動脈","中結腸動脈","左結腸動脈","S状結腸動脈","上直腸動脈","中直腸動脈","下直腸動脈","上副腎動脈","中副腎動脈","下副腎動脈","精巣動脈","卵巣動脈","腸腰動脈","外側仙骨動脈","上殿動脈","下殿動脈","閉鎖動脈","内陰部動脈","子宮動脈","膣動脈","上膀胱動脈","下膀胱動脈","大腿深動脈","内側大腿回旋動脈","外側大腿回旋動脈","下行膝動脈","上内側膝動脈","上外側膝動脈","下内側膝動脈","下外側膝動脈","中膝動脈","腓骨動脈","足背動脈","内側足底動脈","外側足底動脈","足底動脈弓","弓状動脈","背側中足動脈","足底中足動脈"],
            "全身静脈分枝": ["橈側皮静脈","尺側皮静脈","肘正中皮静脈","前腕正中皮静脈","上腕静脈","橈骨静脈","尺骨静脈","腋窩静脈","胸背静脈","内胸静脈","半奇静脈","副半奇静脈","肋間静脈","腰静脈","上行腰静脈","上腸間膜静脈","下腸間膜静脈","脾静脈","左胃静脈","右胃静脈","胆嚢静脈","副腎静脈","精巣静脈","卵巣静脈","総腸骨静脈","内腸骨静脈","外腸骨静脈","上殿静脈","下殿静脈","閉鎖静脈","内陰部静脈","子宮静脈","膀胱静脈叢","前立腺静脈叢","子宮静脈叢","直腸静脈叢","大腿深静脈","前脛骨静脈","後脛骨静脈","腓骨静脈","足背静脈弓","足底静脈弓"],
            "全身末梢神経詳細": ["腕神経叢","腰神経叢","仙骨神経叢","尾骨神経叢","肩甲背神経","長胸神経","肩甲上神経","鎖骨下筋神経","外側胸筋神経","内側胸筋神経","上肩甲下神経","下肩甲下神経","胸背神経","内側上腕皮神経","内側前腕皮神経","外側前腕皮神経","後上腕皮神経","後前腕皮神経","浅橈骨神経","深橈骨神経","後骨間神経","前骨間神経","総掌側指神経","固有掌側指神経","腸骨下腹神経","腸骨鼠径神経","陰部大腿神経","外側大腿皮神経","伏在神経","上殿神経","下殿神経","後大腿皮神経","梨状筋神経","内閉鎖筋神経","大腿方形筋神経","腓腹神経","内側腓腹皮神経","外側腓腹皮神経","内側足底神経","外側足底神経","内側踵骨枝","骨盤内臓神経","大内臓神経","小内臓神経","最小内臓神経","腰内臓神経","腹腔神経叢","上腸間膜神経叢","下腸間膜神経叢","上腹神経叢","下腹神経叢","腹腔神経節","大動脈腎神経節","脊髄神経節","交感神経幹","白交通枝","灰白交通枝"],
            "全身リンパ詳細": ["腋窩リンパ節","胸筋リンパ節","肩甲下リンパ節","外側腋窩リンパ節","中心腋窩リンパ節","尖腋窩リンパ節","肘リンパ節","胸骨傍リンパ節","肋間リンパ節","気管気管支リンパ節","気管傍リンパ節","気管分岐下リンパ節","肺門リンパ節","縦隔リンパ節","胃リンパ節","肝リンパ節","膵脾リンパ節","腹腔リンパ節","上腸間膜リンパ節","下腸間膜リンパ節","傍大動脈リンパ節","総腸骨リンパ節","内腸骨リンパ節","外腸骨リンパ節","仙骨リンパ節","浅鼠径リンパ節","深鼠径リンパ節","膝窩リンパ節","乳び槽","右リンパ本幹","頸リンパ本幹","鎖骨下リンパ本幹","気管支縦隔リンパ本幹","腰リンパ本幹","腸リンパ本幹","リンパ管弁"],
            "筋骨格追加": ["胸半棘筋","胸最長筋","頸腸肋筋","胸腸肋筋","腰腸肋筋","胸棘筋","頸棘筋","肋骨挙筋","肋下筋","胸横筋","上後鋸筋","下後鋸筋","錐体筋","短掌筋","尺側手根伸筋腱","橈側手根屈筋腱","尺側手根屈筋腱","長掌筋腱","長橈側手根伸筋腱","短橈側手根伸筋腱","長母指外転筋腱","短母指伸筋腱","長母指伸筋腱","示指伸筋腱","小指伸筋腱","大腿筋膜","下腿筋膜","上腕筋膜","前腕筋膜","腸腰筋腱","大殿筋腱","中殿筋腱","小殿筋腱","長内転筋腱","半腱様筋腱","半膜様筋腱","大腿二頭筋腱","縫工筋腱","薄筋腱","膝窩筋腱","第三腓骨筋腱","足底筋腱","烏口上腕筋腱","肩甲下滑液包","三角筋下滑液包","腸恥滑液包","大転子滑液包","坐骨滑液包","鵞足滑液包","深膝蓋下滑液包","浅膝蓋下滑液包","踵骨後滑液包","上横肩甲靭帯","下横肩甲靭帯","横上腕靭帯","上関節上腕靭帯","中関節上腕靭帯","下関節上腕靭帯","方形靭帯","前仙尾靭帯","後仙尾靭帯","膝横靭帯","前半月大腿靭帯","後半月大腿靭帯","斜膝窩靭帯","弓状膝窩靭帯","二分靭帯","底側踵舟靭帯","背側距舟靭帯"],
            "細胞・組織追加": ["プルキンエ細胞","小脳顆粒細胞","錐体細胞（大脳皮質）","バスケット細胞","星状細胞（小脳）","ゴルジ細胞","運動ニューロン","介在ニューロン","感覚ニューロン","衛星膠細胞","脈絡叢上皮細胞","嗅神経受容細胞","角膜実質細胞","角膜内皮細胞","水晶体上皮細胞","毛様体上皮細胞","虹彩色素細胞","筋上皮細胞","漿液腺細胞","粘液腺細胞","線毛細胞","基底細胞","神経内分泌細胞","腸クロム親和性細胞","胃G細胞","胃D細胞","胃ECL細胞","肝胆管細胞","膵管細胞","膵島PP細胞","膵島ε細胞","集合管主細胞","集合管介在細胞","尿路上皮傘細胞","精祖細胞","一次精母細胞","二次精母細胞","精子細胞","卵丘細胞","栄養膜細胞","合胞体栄養膜","細胞性栄養膜","脱落膜細胞","骨格筋I型線維","骨格筋IIa型線維","骨格筋IIx型線維","筋紡錘","核袋線維","核鎖線維","ゴルジ腱器官","パチニ小体","マイスナー小体","ルフィニ終末","メルケル触盤","ランビエ絞輪","髄鞘","軸索","樹状突起","シナプス前膜","シナプス後膜","シナプス小胞","神経筋接合部","基底板","網状板","血液脳関門","血液網膜関門","血液精巣関門"],
            "人体ホルモン・神経ペプチド": ["成長ホルモン","プロラクチン","甲状腺刺激ホルモン","副腎皮質刺激ホルモン","卵胞刺激ホルモン","黄体形成ホルモン","甲状腺刺激ホルモン放出ホルモン","副腎皮質刺激ホルモン放出ホルモン","成長ホルモン放出ホルモン","性腺刺激ホルモン放出ホルモン","ソマトスタチン","トリヨードチロニン","チロキシン","カルシトニン","副甲状腺ホルモン","アルドステロン","デヒドロエピアンドロステロン","アンドロステンジオン","ジヒドロテストステロン","エストロン","エストリオール","プレグネノロン","レプチン","アディポネクチン","グレリン","ガストリン","セクレチン","コレシストキニン","モチリン","GLP-1","GLP-2","GIP","ペプチドYY","膵ポリペプチド","アミリン","エリスロポエチン","トロンボポエチン","心房性ナトリウム利尿ペプチド","脳性ナトリウム利尿ペプチド","C型ナトリウム利尿ペプチド","アンジオテンシンI","アンジオテンシンII","アンジオテンシンIII","レニン","インヒビンA","インヒビンB","アクチビンA","抗ミュラー管ホルモン","リラキシン","ヒト絨毛性ゴナドトロピン","ヒト胎盤性ラクトゲン","オレキシンA","オレキシンB","ニューロペプチドY","ニューロテンシン","VIP","PACAP","カルシトニン遺伝子関連ペプチド","キスペプチン","ダイノルフィンA","ダイノルフィンB","βエンドルフィン","メチオニンエンケファリン","ロイシンエンケファリン","タキキニンA","タキキニンB","ボンベシン様ペプチド","ガストリン放出ペプチド","ニューロメジンU","ニューロメジンS","アドレノメデュリン","ウロコルチン1","ウロコルチン2","ウロコルチン3"],
            "人体酵素": ["唾液アミラーゼ","膵アミラーゼ","ペプシンA","ペプシンC","トリプシン","キモトリプシン","膵リパーゼ","胃リパーゼ","舌リパーゼ","ラクターゼ","スクラーゼ","マルターゼ","イソマルターゼ","トレハラーゼ","エンテロペプチダーゼ","カルボキシペプチダーゼA1","カルボキシペプチダーゼA2","カルボキシペプチダーゼB1","アミノペプチダーゼN","ジペプチジルペプチダーゼ4","アセチルコリンエステラーゼ","ブチリルコリンエステラーゼ","モノアミン酸化酵素A","モノアミン酸化酵素B","カテコール-O-メチルトランスフェラーゼ","チロシン水酸化酵素","トリプトファン水酸化酵素1","トリプトファン水酸化酵素2","ドーパ脱炭酸酵素","ドーパミンβ水酸化酵素","グルタミン酸脱炭酸酵素65","グルタミン酸脱炭酸酵素67","コリンアセチルトランスフェラーゼ","グルタミン合成酵素","グルタミナーゼ","ヘキソキナーゼ1","ヘキソキナーゼ2","ヘキソキナーゼ3","グルコキナーゼ","ホスホグルコースイソメラーゼ","ホスホフルクトキナーゼ","アルドラーゼA","アルドラーゼB","アルドラーゼC","トリオースリン酸イソメラーゼ","グリセルアルデヒド3リン酸脱水素酵素","ホスホグリセリン酸キナーゼ","ホスホグリセリン酸ムターゼ","エノラーゼ1","エノラーゼ2","エノラーゼ3","ピルビン酸キナーゼ","乳酸脱水素酵素A","乳酸脱水素酵素B","ピルビン酸脱水素酵素","クエン酸シンターゼ","アコニターゼ1","アコニターゼ2","イソクエン酸脱水素酵素1","イソクエン酸脱水素酵素2","イソクエン酸脱水素酵素3","αケトグルタル酸脱水素酵素","コハク酸脱水素酵素","フマラーゼ","リンゴ酸脱水素酵素1","リンゴ酸脱水素酵素2","グルコース6リン酸脱水素酵素","6ホスホグルコン酸脱水素酵素","トランスケトラーゼ","トランスアルドラーゼ","グリコーゲン合成酵素","グリコーゲンホスホリラーゼ","グルコース6ホスファターゼ","フルクトース1,6ビスホスファターゼ","ピルビン酸カルボキシラーゼ","ホスホエノールピルビン酸カルボキシキナーゼ","脂肪酸合成酵素","アセチルCoAカルボキシラーゼ","カルニチンパルミトイルトランスフェラーゼ1","カルニチンパルミトイルトランスフェラーゼ2","ホルモン感受性リパーゼ","リポタンパク質リパーゼ","脂肪組織トリグリセリドリパーゼ","HMG-CoA還元酵素","HMG-CoA合成酵素","アセトアセチルCoAチオラーゼ","アルコール脱水素酵素","アルデヒド脱水素酵素2","カタラーゼ","スーパーオキシドジスムターゼ1","スーパーオキシドジスムターゼ2","スーパーオキシドジスムターゼ3","グルタチオン還元酵素","チオレドキシン還元酵素","キサンチン酸化還元酵素","アルギナーゼ1","アルギナーゼ2","オルニチントランスカルバミラーゼ","カルバモイルリン酸合成酵素1","アルギニノコハク酸合成酵素","アルギニノコハク酸リアーゼ","アンジオテンシン変換酵素","ACE2","アロマターゼ","5α還元酵素1","5α還元酵素2","11β水酸化ステロイド脱水素酵素1","11β水酸化ステロイド脱水素酵素2","テロメラーゼ","DNAポリメラーゼα","DNAポリメラーゼδ","DNAポリメラーゼε","RNAポリメラーゼI","RNAポリメラーゼII","RNAポリメラーゼIII","トポイソメラーゼI","トポイソメラーゼIIα","トポイソメラーゼIIβ","DNAリガーゼ1","DNAリガーゼ3","DNAリガーゼ4"],
            "人体代謝物・脂質": ["グルコース6リン酸","フルクトース6リン酸","フルクトース1,6ビスリン酸","ジヒドロキシアセトンリン酸","グリセルアルデヒド3リン酸","1,3ビスホスホグリセリン酸","3ホスホグリセリン酸","2ホスホグリセリン酸","ホスホエノールピルビン酸","アセチルCoA","クエン酸","イソクエン酸","αケトグルタル酸","スクシニルCoA","コハク酸","フマル酸","リンゴ酸","オキサロ酢酸","アセト酢酸","βヒドロキシ酪酸","アセトン","オルニチン","シトルリン","アルギニノコハク酸","ホモシステイン","シスタチオニン","タウリン","カルニチン","アセチルカルニチン","グルタチオン還元型","グルタチオン酸化型","NAD+","NADP+","NADPH","FMN","AMP","GMP","GDP","GTP","CMP","CDP","CTP","UMP","UDP","UTP","cAMP","cGMP","イノシトール三リン酸","ジアシルグリセロール","ホスファチジルコリン","ホスファチジルエタノールアミン","ホスファチジルセリン","ホスファチジルイノシトール","カルジオリピン","リゾホスファチジルコリン","パルミチン酸","ステアリン酸","オレイン酸","リノール酸","αリノレン酸","アラキドン酸","EPA","DHA","ミリスチン酸","ラウリン酸","パルミトレイン酸","エイコサトリエン酸","スフィンゴシン","スフィンゴシン1リン酸","ガングリオシドGM1","ガングリオシドGM2","ガングリオシドGM3","ガングリオシドGD1a","ガングリオシドGD1b","ガングリオシドGT1b","スルファチド","コール酸","ケノデオキシコール酸","デオキシコール酸","リトコール酸","ウルソデオキシコール酸","グリココール酸","タウロコール酸","ビリベルジン","抱合型ビリルビン","非抱合型ビリルビン","ヒポキサンチン","キサンチン","イノシン","アデノシン","グアノシン","シチジン","ウリジン","キヌレニン","キヌレン酸","キノリン酸","5ヒドロキシインドール酢酸","ホモバニリン酸","バニリルマンデル酸"],
            "免疫・血液タンパク質": ["IgG1","IgG2","IgG3","IgG4","IgA1","IgA2","IgM","IgD","IgE","補体C1q","補体C1r","補体C1s","補体C2","補体C3","補体C3a","補体C3b","補体C4","補体C4a","補体C4b","補体C5","補体C5a","補体C5b","補体C6","補体C7","補体C8","補体C9","補体因子B","補体因子D","補体因子H","補体因子I","プロペルジン","C1インヒビター","CRP","血清アミロイドA","ハプトグロビン","ヘモペキシン","トランスフェリン","フェリチン","セルロプラスミン","α1アンチトリプシン","α2マクログロブリン","アンチトロンビン","プロテインC","プロテインS","フォンウィルブランド因子","凝固第II因子","凝固第V因子","凝固第VII因子","凝固第VIII因子","凝固第IX因子","凝固第X因子","凝固第XI因子","凝固第XII因子","凝固第XIII因子","プラスミノゲン","プラスミン","組織プラスミノゲン活性化因子","ウロキナーゼ","PAI-1","アポリポタンパク質A-I","アポリポタンパク質A-II","アポリポタンパク質B-48","アポリポタンパク質B-100","アポリポタンパク質C-II","アポリポタンパク質C-III","アポリポタンパク質E","HDL","LDL","VLDL","IDL","カイロミクロン"],
            "細胞構造タンパク質": ["αアクチニン1","αアクチニン2","αアクチニン3","αアクチニン4","タイチン","ネブリン","ジストロフィン","ユートロフィン","ビンキュリン","タリン1","タリン2","パキシリン","スペクトリンα","スペクトリンβ","アンキリンR","アンキリンB","アンキリンG","フィラミンA","フィラミンB","フィラミンC","プレクチン","ネスチン","GFAP","ニューロフィラメント軽鎖","ニューロフィラメント中鎖","ニューロフィラメント重鎖","タウタンパク質","MAP2","MAP1B","ダイニン","キネシン1","キネシン2","キネシン3","ミオシンII","ミオシンV","ミオシンVI","コフィリン1","プロフィリン1","ゲルソリン","カベオリン1","カベオリン2","カベオリン3","クラスリン","ダイナミン1","ダイナミン2","シナプトフィジン","シナプトタグミン1","シナプシンI","シナプシンII","シンタキシン1A","SNAP25","VAMP2","PSD95","ニューレキシン1","ニューロリギン1","ニューロリギン2","オクルディン","ZO-1","ZO-2","Eカドヘリン","Nカドヘリン","Pカドヘリン","VEカドヘリン","デスモプラキン","プラコグロビン","βカテニン","αカテニン","ラミンA","ラミンC","ラミンB1","ラミンB2","ヌクレオリン","ヌクレオフォスミン","フィブリラリン","ヒストンH1","ヒストンH2A","ヒストンH2B","ヒストンH3","ヒストンH4","フィラグリン","ロリクリン","インボルクリン","エンベロプラキン","ペリプラキン","ペリリピン1","ペリリピン2","ペリリピン3","ペリリピン4","ペリリピン5"],
            "細胞外基質詳細": ["フィブリリン1","フィブリリン2","フィブリリン3","トロポエラスチン","デコリン","ビグリカン","ルミカン","フィブロモジュリン","アグリカン","バーシカン","ニューロカン","ブレビカン","パールカン","アグリン","ニドゲン1","ニドゲン2","テネイシンC","テネイシンR","テネイシンX","オステオポンチン","オステオカルシン","骨シアロタンパク質","オステオネクチン","トロンボスポンジン1","トロンボスポンジン2","COMP","マトリリン1","マトリリン2","マトリリン3","マトリリン4"],
            "コラーゲン型": ["コラーゲン1型","コラーゲン2型","コラーゲン3型","コラーゲン4型","コラーゲン5型","コラーゲン6型","コラーゲン7型","コラーゲン8型","コラーゲン9型","コラーゲン10型","コラーゲン11型","コラーゲン12型","コラーゲン13型","コラーゲン14型","コラーゲン15型","コラーゲン16型","コラーゲン17型","コラーゲン18型","コラーゲン19型","コラーゲン20型","コラーゲン21型","コラーゲン22型","コラーゲン23型","コラーゲン24型","コラーゲン25型","コラーゲン26型","コラーゲン27型","コラーゲン28型"],
            "インターロイキン": ["IL-1","IL-2","IL-3","IL-5","IL-6","IL-7","IL-8","IL-9","IL-10","IL-11","IL-12","IL-15","IL-16","IL-17","IL-18","IL-19","IL-20","IL-21","IL-22","IL-23","IL-24","IL-25","IL-26","IL-27","IL-28","IL-29","IL-32","IL-33","IL-34","IL-35","IL-36","IL-37","IL-38","IL-1α","IL-1β","IL-17A","IL-17B","IL-17C","IL-17D","IL-17F","TNF-α","TNF-β","IFN-α","IFN-β","IFN-γ","IFN-λ1","IFN-λ2","IFN-λ3","IFN-λ4","GM-CSF","G-CSF","M-CSF","TGF-β1","TGF-β2","TGF-β3"],
            "ケモカイン": ["CCL1","CCL2","CCL3","CCL4","CCL5","CCL7","CCL8","CCL11","CCL13","CCL14","CCL15","CCL16","CCL17","CCL18","CCL19","CCL20","CCL21","CCL22","CCL23","CCL24","CCL25","CCL26","CCL27","CCL28","CXCL1","CXCL2","CXCL3","CXCL4","CXCL5","CXCL6","CXCL7","CXCL8","CXCL9","CXCL10","CXCL11","CXCL12","CXCL13","CXCL14","CXCL16","CXCL17","XCL1","XCL2","CX3CL1"],
            "受容体・輸送体": ["アドレナリンα1A受容体","アドレナリンα1B受容体","アドレナリンα1D受容体","アドレナリンα2A受容体","アドレナリンα2B受容体","アドレナリンα2C受容体","アドレナリンβ1受容体","アドレナリンβ2受容体","アドレナリンβ3受容体","ドーパミンD1受容体","ドーパミンD2受容体","ドーパミンD3受容体","ドーパミンD4受容体","ドーパミンD5受容体","ムスカリンM1受容体","ムスカリンM2受容体","ムスカリンM3受容体","ムスカリンM4受容体","ムスカリンM5受容体","ヒスタミンH2受容体","ヒスタミンH3受容体","セロトニン5-HT1A受容体","セロトニン5-HT1B受容体","セロトニン5-HT1D受容体","セロトニン5-HT1E受容体","セロトニン5-HT1F受容体","セロトニン5-HT2A受容体","セロトニン5-HT2B受容体","セロトニン5-HT2C受容体","セロトニン5-HT3受容体","セロトニン5-HT4受容体","セロトニン5-HT5A受容体","セロトニン5-HT6受容体","セロトニン5-HT7受容体","GABA-A受容体","GABA-B受容体","NMDA受容体","AMPA受容体","カイニン酸受容体","代謝型グルタミン酸mGlu1受容体","代謝型グルタミン酸mGlu2受容体","代謝型グルタミン酸mGlu3受容体","代謝型グルタミン酸mGlu4受容体","代謝型グルタミン酸mGlu5受容体","代謝型グルタミン酸mGlu6受容体","代謝型グルタミン酸mGlu7受容体","代謝型グルタミン酸mGlu8受容体","μオピオイド受容体","δオピオイド受容体","κオピオイド受容体","CB1受容体","CB2受容体","インスリン受容体","IGF-1受容体","成長ホルモン受容体","プロラクチン受容体","エストロゲン受容体α","エストロゲン受容体β","アンドロゲン受容体","プロゲステロン受容体","グルココルチコイド受容体","ミネラルコルチコイド受容体","甲状腺ホルモン受容体α","甲状腺ホルモン受容体β","ビタミンD受容体","TLR1","TLR2","TLR3","TLR4","TLR5","TLR6","TLR7","TLR8","TLR9","TLR10","P2X1受容体","P2X2受容体","P2X3受容体","P2X4受容体","P2X5受容体","P2X6受容体","P2X7受容体","P2Y1受容体","P2Y2受容体","P2Y4受容体","P2Y6受容体","P2Y11受容体","P2Y12受容体","P2Y13受容体","P2Y14受容体","アデノシンA1受容体","アデノシンA2A受容体","アデノシンA2B受容体","アデノシンA3受容体","GLUT1","GLUT2","GLUT3","GLUT4","GLUT5","GLUT7","GLUT8","GLUT9","GLUT10","GLUT11","GLUT12","GLUT13","GLUT14","SGLT1","SGLT2","SGLT3","SGLT4","SGLT5","SGLT6","DAT","NET","SERT","VMAT1","VMAT2","EAAT1","EAAT2","EAAT3","EAAT4","EAAT5"],
            "水チャネル": ["アクアポリン0","アクアポリン1","アクアポリン2","アクアポリン3","アクアポリン4","アクアポリン5","アクアポリン6","アクアポリン7","アクアポリン8","アクアポリン9","アクアポリン10","アクアポリン11","アクアポリン12"],
            "コネキシン": ["コネキシン26","コネキシン30","コネキシン30.2","コネキシン31","コネキシン31.1","コネキシン32","コネキシン36","コネキシン37","コネキシン40","コネキシン43","コネキシン45","コネキシン46","コネキシン47","コネキシン50","コネキシン59","コネキシン62"],
            "マトリックス分解酵素": ["MMP-1","MMP-2","MMP-3","MMP-7","MMP-8","MMP-9","MMP-10","MMP-11","MMP-12","MMP-13","MMP-14","MMP-15","MMP-16","MMP-17","MMP-19","MMP-20","MMP-21","MMP-23","MMP-24","MMP-25","MMP-26","MMP-27","MMP-28"],
            "カスパーゼ": ["カスパーゼ1","カスパーゼ2","カスパーゼ3","カスパーゼ4","カスパーゼ5","カスパーゼ6","カスパーゼ7","カスパーゼ8","カスパーゼ9","カスパーゼ10","カスパーゼ14"],
            "シトクロムP450": ["CYP1A1","CYP1A2","CYP1B1","CYP2A6","CYP2A7","CYP2A13","CYP2B6","CYP2C8","CYP2C9","CYP2C18","CYP2C19","CYP2D6","CYP2E1","CYP2F1","CYP2J2","CYP2R1","CYP2S1","CYP2U1","CYP2W1","CYP3A4","CYP3A5","CYP3A7","CYP3A43","CYP4A11","CYP4A22","CYP4B1","CYP4F2","CYP4F3","CYP4F8","CYP4F11","CYP4F12","CYP4F22","CYP4V2","CYP4X1","CYP4Z1","CYP5A1","CYP7A1","CYP7B1","CYP8A1","CYP8B1","CYP11A1","CYP11B1","CYP11B2","CYP17A1","CYP19A1","CYP20A1","CYP21A2","CYP24A1","CYP26A1","CYP26B1","CYP26C1","CYP27A1","CYP27B1","CYP27C1","CYP39A1","CYP46A1","CYP51A1"],
            "ケラチン": ["ケラチン1","ケラチン2","ケラチン3","ケラチン4","ケラチン5","ケラチン6A","ケラチン6B","ケラチン6C","ケラチン7","ケラチン8","ケラチン9","ケラチン10","ケラチン12","ケラチン13","ケラチン14","ケラチン15","ケラチン16","ケラチン17","ケラチン18","ケラチン19","ケラチン20","ケラチン23","ケラチン24","ケラチン25","ケラチン26","ケラチン27","ケラチン28","ケラチン31","ケラチン32","ケラチン33A","ケラチン33B","ケラチン34","ケラチン35","ケラチン36","ケラチン37","ケラチン38","ケラチン39","ケラチン40","ケラチン71","ケラチン72","ケラチン73","ケラチン74","ケラチン75","ケラチン76","ケラチン77","ケラチン78","ケラチン79","ケラチン80","ケラチン81","ケラチン82","ケラチン83","ケラチン84","ケラチン85","ケラチン86"],
            "成長因子": ["EGF","HB-EGF","TGF-α","アンフィレグリン","エピレグリン","ベータセルリン","IGF-1","IGF-2","HGF","NGF","BDNF","NT-3","NT-4","VEGF-A","VEGF-B","VEGF-C","VEGF-D","PlGF","FGF1","FGF2","FGF3","FGF4","FGF5","FGF6","FGF7","FGF8","FGF9","FGF10","FGF11","FGF12","FGF13","FGF14","FGF16","FGF17","FGF18","FGF19","FGF20","FGF21","FGF22","FGF23","PDGF-AA","PDGF-AB","PDGF-BB","PDGF-CC","PDGF-DD","BMP2","BMP3","BMP4","BMP5","BMP6","BMP7","BMP8","BMP9","BMP10","BMP11"],
            "イオンチャネル": ["Nav1.1","Nav1.2","Nav1.3","Nav1.4","Nav1.5","Nav1.6","Nav1.7","Nav1.8","Nav1.9","Cav1.1","Cav1.2","Cav1.3","Cav1.4","Cav2.1","Cav2.2","Cav2.3","Cav3.1","Cav3.2","Cav3.3","Kv1.1","Kv1.2","Kv1.3","Kv1.4","Kv1.5","Kv1.6","Kv1.7","Kv2.1","Kv2.2","Kv3.1","Kv3.2","Kv3.3","Kv3.4","Kv4.1","Kv4.2","Kv4.3","Kv7.1","Kv7.2","Kv7.3","Kv7.4","Kv7.5","HCN1","HCN2","HCN3","HCN4","TRPV2","TRPV3","TRPV4","TRPV5","TRPV6","TRPM1","TRPM2","TRPM3","TRPM4","TRPM5","TRPM6","TRPM7","TRPM8","TRPC1","TRPC3","TRPC4","TRPC5","TRPC6","TRPC7","CFTR","ENaCα","ENaCβ","ENaCγ","ENaCδ"],
        }
        animals={
            "哺乳類": ["哺乳類","犬（イヌ）","猫（ネコ）","馬（ウマ）","牛（ウシ）","豚（ブタ）","羊（ヒツジ）","山羊（ヤギ）","鹿（シカ）","猿（サル）","ゴリラ","チンパンジー","ウサギ","ネズミ","ハムスター","リス","モグラ","コウモリ","キツネ","タヌキ","クマ","ライオン","トラ","ヒョウ","ゾウ","キリン","カバ","サイ","クジラ","イルカ","アザラシ","ラッコ","カンガルー","コアラ","ニホンザル","オランウータン","ボノボ","テナガザル","マンドリル","キツネザル","スローロリス","ツパイ","ハリネズミ","トガリネズミ","オオコウモリ","カピバラ","ビーバー","ヤマアラシ","チンチラ","モルモット","ムササビ","モモンガ","ナキウサギ","ノウサギ","オオカミ","コヨーテ","ジャッカル","アライグマ","イタチ","テン","オコジョ","フェレット","カワウソ","アナグマ","スカンク","マングース","ハイエナ","ジャガー","チーター","ピューマ","オオヤマネコ","サーバル","マヌルネコ","ホッキョクグマ","ツキノワグマ","ヒグマ","ジャイアントパンダ","レッサーパンダ","アシカ","セイウチ","ジュゴン","マナティー","シャチ","マッコウクジラ","シロナガスクジラ","ザトウクジラ","スナメリ","バンドウイルカ","オカピ","バク","シマウマ","ロバ","ラクダ","アルパカ","リャマ","ヤク","バイソン","スイギュウ","トナカイ","ヘラジカ","カモシカ","ガゼル","ヌー","インパラ","イノシシ","ワラビー","ウォンバット","タスマニアデビル","オポッサム","カモノハシ","ハリモグラ","アルマジロ","ナマケモノ","アリクイ","センザンコウ"],
            "鳥類": ["鳥類","スズメ","ハト","カラス","ツバメ","ニワトリ","アヒル","カモ","ガチョウ","ウズラ","フクロウ","ワシ","タカ","ペンギン","ダチョウ","インコ","オウム","ハクセキレイ","ヒヨドリ","ムクドリ","メジロ","ウグイス","シジュウカラ","カワラヒワ","ホオジロ","カケス","ハシブトガラス","ハシボソガラス","キジ","ヤマドリ","七面鳥","ホロホロチョウ","マガモ","カルガモ","オシドリ","ハクチョウ","ガン","カイツブリ","ウ","カワセミ","ヤマセミ","アオサギ","コサギ","ゴイサギ","コウノトリ","トキ","ツル","フラミンゴ","ペリカン","カモメ","ウミネコ","アホウドリ","ミズナギドリ","ウミスズメ","エミュー","ヒクイドリ","キーウィ","ミミズク","ハヤブサ","チョウゲンボウ","トビ","オオタカ","イヌワシ","オオワシ","コンドル","カナリア","文鳥","ハチドリ","キツツキ","アカゲラ","コゲラ","カッコウ","ホトトギス"],
            "爬虫類・両生類": ["爬虫類","両生類","ヘビ","トカゲ","ヤモリ","イグアナ","カメ","ワニ","カエル","イモリ","サンショウウオ","アオダイショウ","シマヘビ","ヤマカガシ","マムシ","ハブ","コブラ","ニシキヘビ","ボア","ガラガラヘビ","ウミヘビ","ニホントカゲ","カナヘビ","カメレオン","オオトカゲ","アリゲーター","イリエワニ","イシガメ","クサガメ","ミドリガメ","スッポン","ウミガメ","リクガメ","アマガエル","トノサマガエル","ヒキガエル","ウシガエル","アカガエル","モリアオガエル","オオサンショウウオ","ウーパールーパー","アシナシイモリ","ニホンヤモリ","ニホンカナヘビ","ヒョウモントカゲモドキ","フトアゴヒゲトカゲ","グリーンイグアナ","コモドオオトカゲ","ニホンイシガメ","ミシシッピアカミミガメ","ニホンマムシ","ボールパイソン","ニホンアマガエル","ニホンヒキガエル","シュレーゲルアオガエル","アカハライモリ","メキシコサンショウウオ（ウーパールーパー）"],
            "魚類・水生動物": ["魚類","サメ","エイ","マグロ","サケ","イワシ","アジ","サバ","タイ","コイ","フナ","メダカ","ウナギ","タコ","イカ","貝類","アサリ","カキ","ホタテ","クラゲ","イソギンチャク","サンゴ","ヒトデ","ウニ","ナマコ","カイメン","カツオ","サンマ","ブリ","カンパチ","ヒラマサ","スズキ","ヒラメ","カレイ","フグ","アンコウ","タラ","ホッケ","キンメダイ","メバル","カサゴ","ハゼ","ボラ","アユ","イワナ","ヤマメ","ニジマス","マス","ドジョウ","ナマズ","キンギョ","グッピー","ベタ","ネオンテトラ","ピラニア","アロワナ","チョウザメ","シーラカンス","ハイギョ","ジンベエザメ","ホホジロザメ","マンタ","タツノオトシゴ","クマノミ","チョウチョウウオ","ハリセンボン","ウツボ","アナゴ","デンキウナギ","オウムガイ","アワビ","サザエ","シジミ","ハマグリ","ムール貝","ホヤ","フジツボ","オキアミ","ザリガニ","ロブスター","シャコ","カブトガニ"],
            "海・川の動物": ["アオウミガメ","タイマイ","アカウミガメ","オサガメ","イッカク","シロイルカ","ミンククジラ","ナガスクジラ","ウバザメ","アオザメ","シュモクザメ","オニイトマキエイ","シビレエイ","リュウグウノツカイ","マンボウ","クサフグ","トラフグ","カワハギ","ウマヅラハギ","ホウボウ","キジハタ","クエ","マハタ","イシダイ","クロダイ","マダイ","チダイ","イトヨリダイ","アカムツ","ハタハタ","シシャモ","ワカサギ","アマゴ","イトウ","ウグイ","オイカワ","カワムツ","モツゴ","タナゴ","シマドジョウ","ギギ","カジカ","トビハゼ","ムツゴロウ","マゴチ","マコガレイ","イシガレイ","アカエイ"],
            "昆虫・節足動物": ["昆虫","節足動物","クモ","サソリ","ヤスデ","ダンゴムシ","エビ","カニ","ミジンコ","アリ","ハチ","チョウ","ガ","トンボ","セミ","バッタ","コオロギ","カマキリ","カブトムシ","クワガタ","テントウムシ","アゲハ","モンシロチョウ","モンキチョウ","オオムラサキ","アサギマダラ","カイコ","スズメガ","ヤママユ","ミノガ","アキアカネ","シオカラトンボ","オニヤンマ","ギンヤンマ","アブラゼミ","ミンミンゼミ","クマゼミ","ヒグラシ","ツクツクボウシ","ショウリョウバッタ","トノサマバッタ","イナゴ","キリギリス","スズムシ","マツムシ","ケラ","ナナフシ","ハサミムシ","アメンボ","タガメ","ゲンゴロウ","ミズカマキリ","タマムシ","ホタル","オサムシ","ミツバチ","クマバチ","マルハナバチ","ジョロウグモ","コガネグモ","ハエトリグモ","アシダカグモ","タランチュラ"],
            "その他無脊椎動物": ["ミミズ","プラナリア","カタツムリ","ナメクジ"],
            "イヌ・犬種": ["柴犬","秋田犬","紀州犬","北海道犬","甲斐犬","四国犬","チワワ","トイプードル","ミニチュアダックスフンド","ポメラニアン","マルチーズ","シーズー","パグ","フレンチブルドッグ","ビーグル","シェットランドシープドッグ","ボーダーコリー","ウェルシュコーギー","ゴールデンレトリバー","ラブラドールレトリバー","シベリアンハスキー","ジャーマンシェパード","ヨークシャーテリア","ミニチュアシュナウザー","サモエド","ビションフリーゼ"],
            "ネコ・猫種": ["日本猫","アメリカンショートヘア","ブリティッシュショートヘア","スコティッシュフォールド","マンチカン","ベンガル","ラグドール","メインクーン","ペルシャ","シャム","ロシアンブルー","アビシニアン","ソマリ","ノルウェージャンフォレストキャット","サイベリアン","スフィンクス","エキゾチックショートヘア"],
            "身近な哺乳類": ["ニホンジカ","キョン","ニホンカモシカ","ニホンリス","エゾリス","シマリス","ニホンモモンガ","エゾモモンガ","ハクビシン","ニホンイタチ","ニホンテン","ニホンアナグマ","キタキツネ","ホンドギツネ","アブラコウモリ","アズマモグラ","ハツカネズミ","クマネズミ","ドブネズミ","アカネズミ","ハタネズミ","スナネズミ","デグー","ゴールデンハムスター","ジャンガリアンハムスター","ロップイヤー","ネザーランドドワーフ","フクロモモンガ","ミーアキャット","フェネック"],
            "野生の哺乳類": ["アフリカゾウ","アジアゾウ","インドサイ","シロサイ","クロサイ","アミメキリン","コビトカバ","マレーバク","ユキヒョウ","ウンピョウ","カラカル","ベンガルトラ","アムールトラ","ツシマヤマネコ","イリオモテヤマネコ","マレーグマ","ナマケグマ","ワオキツネザル","アイアイ","マウンテンゴリラ","リスザル","マーモセット","ヒヒ","マントヒヒ","ツチブタ","オオアリクイ","キンカジュー","カワイルカ","ゴマフアザラシ","オットセイ","トド","ゾウアザラシ"],
            "野鳥・水鳥・飼鳥": ["ヤマガラ","イソヒヨドリ","セグロセキレイ","キセキレイ","キジバト","オナガ","ツグミ","ジョウビタキ","エナガ","シマエナガ","モズ","ヒバリ","オオルリ","キビタキ","ライチョウ","ダイサギ","カワウ","オナガガモ","コガモ","コハクチョウ","オオハクチョウ","ユリカモメ","ミサゴ","コノハズク","メンフクロウ","コウテイペンギン","フンボルトペンギン","セキセイインコ","オカメインコ","コザクラインコ","ブンチョウ","キンカチョウ","ヨウム"],
            "観賞魚・淡水魚": ["金魚","ワキン","リュウキン","デメキン","ランチュウ","ニシキゴイ","ヒメダカ","ミナミメダカ","キタノメダカ","カージナルテトラ","ゼブラフィッシュ","エンゼルフィッシュ","ディスカス","コリドラス","プレコ","プラティ","モーリー","ブルーギル","オオクチバス","ゲンゴロウブナ"],
            "海水魚・サンゴ礁": ["カクレクマノミ","ナンヨウハギ","スズメダイ","ハコフグ","ミノカサゴ","チンアナゴ","ニシキアナゴ","ヘコアユ","コバンザメ","ノコギリザメ","ネコザメ"],
            "甲殻類・節足動物": ["アメリカザリガニ","ニホンザリガニ","ミナミヌマエビ","ヤマトヌマエビ","テナガエビ","イセエビ","クルマエビ","ケンミジンコ","ヤドカリ","オカヤドカリ","サワガニ","モクズガニ","シオマネキ","タカアシガニ","ズワイガニ","タラバガニ","ワタリガニ","オカダンゴムシ","ワラジムシ","ダイオウグソクムシ","フナムシ"],
            "軟体動物・海の無脊椎動物": ["マダコ","ミズダコ","アオリイカ","スルメイカ","コウイカ","ダイオウイカ","ウミウシ","アメフラシ","タニシ","カワニナ","マガキ","アコヤガイ","ミズクラゲ","エチゼンクラゲ","アカクラゲ","カツオノエボシ","ヒドラ","ミドリイシ","オニヒトデ","クモヒトデ","バフンウニ","ムラサキウニ","マナマコ","ゴカイ","ケヤリムシ"],
            "身近な昆虫": ["ナナホシテントウ","ナミテントウ","ノコギリクワガタ","オオクワガタ","コクワガタ","ミヤマクワガタ","カナブン","コガネムシ","カミキリムシ","ゴマダラカミキリ","ゲンジボタル","ヘイケボタル","キアゲハ","クロアゲハ","ナミアゲハ","アオスジアゲハ","ヤマトシジミ（蝶）","ツマグロヒョウモン","ヤマトシロアリ","クロオオアリ","クロヤマアリ","ニホンミツバチ","セイヨウミツバチ","アシナガバチ","オオスズメバチ","アブラムシ","カメムシ","チャバネゴキブリ","クロゴキブリ","イエバエ","ショウジョウバエ","ヒトスジシマカ","アカイエカ","オオカマキリ","エンマコオロギ","ニイニイゼミ","ハグロトンボ"],
        }
        food.update({
            "食品加工酵素・糖質分解": ["α-アミラーゼ","β-アミラーゼ","グルコアミラーゼ","プルラナーゼ","イソアミラーゼ","マルトジェニックアミラーゼ","インベルターゼ（転化酵素）","ラクターゼ（β-ガラクトシダーゼ）","α-ガラクトシダーゼ","グルコースイソメラーゼ","デキストラナーゼ","イヌリナーゼ"],
            "食品加工酵素・植物繊維分解": ["セルラーゼ","ヘミセルラーゼ","キシラナーゼ","マンナナーゼ","ペクチナーゼ","ペクチンリアーゼ","ポリガラクツロナーゼ","ペクチンメチルエステラーゼ","β-グルカナーゼ","アラビナーゼ"],
            "食品加工酵素・たんぱく質と脂質": ["プロテアーゼ（たんぱく質分解酵素）","ペプチダーゼ","キモシン（凝乳酵素）","レンネット（凝乳酵素製剤）","トランスグルタミナーゼ","リパーゼ","ホスホリパーゼA2","エステラーゼ","麹菌由来酸性プロテアーゼ","麹菌由来中性プロテアーゼ"],
            "発酵・製パン用酵素": ["麹由来アミラーゼ","酵母由来インベルターゼ","チマーゼ（酵母の酵素群）","グルコースオキシダーゼ","カタラーゼ","アスコルビン酸オキシダーゼ","フィターゼ","タンナーゼ","グルタミナーゼ"],
        })
        plants.update({
            "植物酵素・光合成と呼吸": ["RuBisCO（ルビスコ）","ルビスコアクチベース","ホスホエノールピルビン酸カルボキシラーゼ","NADPリンゴ酸酵素","ホスホリブロキナーゼ","フェレドキシンNADP還元酵素","葉緑体ATP合成酵素","グリコール酸オキシダーゼ","光呼吸型グリシン脱炭酸酵素複合体"],
            "植物酵素・果実と香味": ["パパイン（パパイヤ）","ブロメライン（パイナップル）","アクチニジン（キウイ）","フィシン（イチジク）","ジンギバイン（ショウガ）","アリイナーゼ（ニンニク）","ミロシナーゼ（ワサビ・大根）","ポリフェノールオキシダーゼ（褐変酵素）","リポキシゲナーゼ","ヒドロペルオキシドリアーゼ","ペクチンメチルエステラーゼ","植物ポリガラクツロナーゼ"],
            "植物酵素・成長と代謝": ["セルロース合成酵素","デンプン合成酵素","デンプン枝作り酵素","スクロース合成酵素","スクロースリン酸合成酵素","硝酸還元酵素","亜硝酸還元酵素","フェニルアラニンアンモニアリアーゼ","カルコン合成酵素","アントシアニジン合成酵素","ACC合成酵素","ACC酸化酵素","クロロフィラーゼ","アスコルビン酸ペルオキシダーゼ","西洋ワサビペルオキシダーゼ"],
        })
        human.update({
            "消化・粘膜関連酵素": ["アミラーゼ（デンプン分解酵素）","ペプシン","リパーゼ（脂肪分解酵素）","ペプチダーゼ","膵エラスターゼ","リゾチーム","ラクトペルオキシダーゼ","唾液ペルオキシダーゼ","アミノペプチダーゼA","ジペプチダーゼ","ヌクレアーゼ","リボヌクレアーゼA","デオキシリボヌクレアーゼⅠ"],
            "骨・筋肉・結合組織の酵素": ["骨型アルカリホスファターゼ","酒石酸抵抗性酸性ホスファターゼ","クレアチンキナーゼMM","クレアチンキナーゼMB","クレアチンキナーゼBB","ミオシンATPアーゼ","筋小胞体カルシウムATPアーゼ","リシルオキシダーゼ","プロリルヒドロキシラーゼ","ヒアルロン酸合成酵素","ヒアルロニダーゼ"],
            "血液凝固・線溶酵素": ["活性化凝固第VII因子","活性化凝固第IX因子","活性化凝固第X因子","活性化凝固第XI因子","活性化凝固第XII因子","活性化凝固第XIII因子","組織型プラスミノーゲン活性化因子","活性化プロテインC","カリクレイン"],
            "核酸・細胞内代謝酵素": ["DNAポリメラーゼβ","DNAポリメラーゼγ","RNAポリメラーゼⅠ","RNAポリメラーゼⅡ","RNAポリメラーゼⅢ","DNAリガーゼⅠ","DNAヘリカーゼ","トポイソメラーゼⅠ","トポイソメラーゼⅡ","ヒストンアセチル化酵素","ヒストン脱アセチル化酵素","ポリADPリボースポリメラーゼ"],
            "動物由来酵素・分泌物中の酵素": ["ウシ由来キモシン","ブタ由来ペプシン","ブタ膵トリプシン","ウシ膵リボヌクレアーゼ","卵白リゾチーム","ミツバチ由来グルコースオキシダーゼ","ミツバチ由来インベルターゼ","ホタルルシフェラーゼ","ウミホタルルシフェラーゼ"],
        })
        hazards={
            "吸血生物・蚊": ["ヒトスジシマカ","アカイエカ","チカイエカ","コガタアカイエカ","ネッタイシマカ","シナハマダラカ","オオクロヤブカ","キンイロヤブカ","トウゴウヤブカ"],
            "吸血生物・ハエ類など": ["ブユ（ブヨ・ブト）","アブ","ウシアブ","イヨシロオビアブ","メクラアブ","サシバエ","ヌカカ","サシチョウバエ","ツェツェバエ"],
            "吸血生物・トコジラミ・ノミ・シラミ": ["トコジラミ（南京虫）","ネッタイトコジラミ","サシガメ類（吸血性）","ネコノミ","イヌノミ","ヒトノミ","ケオプスネズミノミ","アタマジラミ","コロモジラミ","ケジラミ"],
            "吸血生物・ダニ類": ["マダニ","フタトゲチマダニ","キチマダニ","ヤマトマダニ","シュルツェマダニ","タカサゴキララマダニ","クリイロコイタマダニ","イエダニ","ワクモ","トリサシダニ","ヒメダニ"],
            "吸血生物・ヒルなど": ["ヤマビル","チスイビル","チスイコウモリ"],
            "衛生害虫・屋内害虫": ["クロゴキブリ","チャバネゴキブリ","ワモンゴキブリ","ヤマトゴキブリ","イエバエ","ニクバエ","クロバエ","チョウバエ","ノミバエ","ショウジョウバエ","チャタテムシ","シミ（紙魚）","カツオブシムシ","ヒメマルカツオブシムシ","イガ","コイガ","シロアリ","ヤマトシロアリ","イエシロアリ","キクイムシ"],
            "貯蔵食品の害虫": ["コクゾウムシ","ココクゾウムシ","ノシメマダラメイガ","スジコナマダラメイガ","コクヌストモドキ","シバンムシ","タバコシバンムシ","ジンサンシバンムシ","ケナガコナダニ"],
            "刺咬・皮膚炎に関わる生物": ["オオスズメバチ","キイロスズメバチ","アシナガバチ","ヒアリ","ムカデ","トビズムカデ","セアカゴケグモ","チャドクガ","イラガ","アオバアリガタハネカクシ","ツメダニ","ツツガムシ","ヒゼンダニ"],
            "アレルギー関連・ダニと花粉": ["ヤケヒョウヒダニ","コナヒョウヒダニ","ダニの死骸","ダニのふん","ハウスダスト","スギ花粉","ヒノキ花粉","シラカバ花粉","ブタクサ花粉","ヨモギ花粉","イネ科花粉"],
            "寄生虫": ["アニサキス","回虫","蟯虫","鞭虫","イヌ回虫","ネコ回虫","広節裂頭条虫","日本海裂頭条虫","エキノコックス","肝吸虫","肺吸虫","トキソプラズマ","ジアルジア","クリプトスポリジウム"],
            "虫歯菌・う蝕に関わる細菌": ["ミュータンス菌（Streptococcus mutans）","ソブリヌス菌（Streptococcus sobrinus）","スカルドビア・ウィグシアエ","ビフィドバクテリウム・デンティウム","アクチノマイセス属（根面う蝕関連）","乳酸桿菌群（う蝕進行関連）"],
            "歯周病関連菌・口腔付着物": ["ポルフィロモナス・ジンジバリス（歯周病菌）","タンネレラ・フォーサイシア","トレポネーマ・デンティコーラ","フソバクテリウム・ヌクレアタム","プレボテラ・インターメディア","歯垢（プラーク）","歯石","舌苔"],
            "ウイルス・呼吸器": ["インフルエンザウイルスA型","インフルエンザウイルスB型","インフルエンザウイルスC型","新型コロナウイルス（SARS-CoV-2）","季節性ヒトコロナウイルス","ライノウイルス","RSウイルス","ヒトメタニューモウイルス","パラインフルエンザウイルス","アデノウイルス"],
            "ウイルス・消化器と肝炎": ["ノロウイルス","ロタウイルス","サポウイルス","アストロウイルス","腸管アデノウイルス","A型肝炎ウイルス","B型肝炎ウイルス","C型肝炎ウイルス","E型肝炎ウイルス"],
            "ウイルス・皮膚や粘膜など": ["単純ヘルペスウイルス1型","単純ヘルペスウイルス2型","水痘帯状疱疹ウイルス","ヒトパピローマウイルス（HPV）","伝染性軟属腫ウイルス","麻疹ウイルス","風疹ウイルス","ムンプスウイルス","ヒトパルボウイルスB19","コクサッキーウイルス","エンテロウイルス71"],
            "食品衛生・細菌": ["黄色ブドウ球菌","サルモネラ属菌","カンピロバクター","病原大腸菌","腸管出血性大腸菌（O157など）","腸炎ビブリオ","セレウス菌","ウェルシュ菌","リステリア・モノサイトゲネス"],
            "生活環境・感染症関連細菌": ["レジオネラ属菌","緑膿菌","肺炎球菌","インフルエンザ菌","A群溶血性レンサ球菌","百日咳菌","肺炎マイコプラズマ","ヘリコバクター・ピロリ（ピロリ菌）"],
            "真菌・カビ関連": ["クロカビ（クラドスポリウム属）","アオカビ（ペニシリウム属）","コウジカビ（アスペルギルス属）","ススカビ（アルテルナリア属）","ケカビ","クモノスカビ","白癬菌（水虫菌）","カンジダ・アルビカンス","マラセチア属","カビ胞子"],
            "有害物質・室内空気と揮発性有機化合物": ["ホルムアルデヒド","アセトアルデヒド","トルエン","キシレン","エチルベンゼン","スチレン","ベンゼン","パラジクロロベンゼン","テトラデカン","ナフタレン","メタノール","トリクロロエチレン","テトラクロロエチレン","ジクロロメタン","クロロホルム"],
            "有害物質・大気汚染と粉じん": ["一酸化炭素","二酸化窒素","二酸化硫黄","オゾン","アンモニア","硫化水素","微小粒子状物質（PM2.5）","浮遊粒子状物質（SPM）","黄砂","ばいじん","ディーゼル排気粒子","たばこの煙","石綿（アスベスト）","結晶質シリカ粉じん","木材粉じん","溶接ヒューム"],
            "有害物質・金属とその化合物": ["鉛化合物","カドミウム化合物","水銀蒸気","メチル水銀","無機ヒ素化合物","六価クロム化合物","ニッケル化合物","ベリリウム化合物","マンガン粉じん"],
            "有害物質・環境残留物": ["ポリ塩化ビフェニル（PCB）","ダイオキシン類","ポリ塩化ジベンゾフラン","多環芳香族炭化水素（PAH）","ベンゾ[a]ピレン","有機フッ素化合物（PFASの一部）","PFOS","PFOA","PFHxS","フタル酸ジエチルヘキシル（DEHP）","フタル酸ジブチル（DBP）","ビスフェノールA（BPA）","ノニルフェノール","有機スズ化合物"],
            "有害物質・食品中の懸念物質": ["アクリルアミド","フラン","クロロプロパノール類","グリシドール脂肪酸エステル","ヒスタミン（食品中の過剰蓄積）","ソラニン","チャコニン","カビ毒（マイコトキシン）","パツリン","デオキシニバレノール","オクラトキシンA"],
        }
        metals_and_materials.update({"電源配線・端子用金属":["電気用軟銅線","電気用硬銅線","すずめっき軟銅線","銅撚線","銅箔導体","銅編組シールド","アルミ箔シールド","ニッケルめっき黄銅","銀めっき黄銅","りん青銅ばね接点材","銅バスバー","電磁鋼板（ケイ素鋼板）","アモルファス磁性合金","ナノ結晶軟磁性合金"],"電源部品用セラミックス・無機材料":["酸化アルミニウム（アルミナ）","窒化アルミニウム","窒化ケイ素","酸化亜鉛バリスタセラミックス","チタン酸バリウム誘電体","マンガン亜鉛フェライト（Mn-Zn）","ニッケル亜鉛フェライト（Ni-Zn）","鉄粉磁心材","ガラスセラミックス絶縁材","ステアタイトセラミックス","マイカ絶縁板","ガラス繊維絶縁布","ホウケイ酸ガラス絶縁材","酸化マグネシウム絶縁粉末","酸化ルテニウム抵抗体","カーボン抵抗体","酸化タンタル誘電体","酸化アルミニウム誘電体"]})
        plastics.update({"電源ケーブル・電線絶縁材":["軟質PVC電線絶縁コンパウンド","軟質PVCケーブルシースコンパウンド","耐熱PVC電線コンパウンド","難燃PVC電線コンパウンド","耐寒PVCケーブルコンパウンド","電線用架橋ポリエチレン（XLPE）","架橋ポリオレフィン（XLPO）","難燃ポリエチレン電線被覆材","ハロゲンフリー難燃ポリオレフィン","低煙ハロゲンフリーケーブルシース（LSZH）","電線用EVAコンパウンド","電線用TPEコンパウンド","電線用TPUシース","電線用EPDMゴム","電線用EPRゴム","クロロプレンゴムケーブルシース","シリコーンゴム電線絶縁材","ETFE電線絶縁材","FEP電線絶縁材","PFA電線絶縁材","PTFE電線絶縁材","PET編組スリーブ","ナイロン編組スリーブ","ポリエステル介在糸","ポリオレフィン熱収縮チューブ","PVC絶縁テープ","ポリイミド絶縁テープ","PET絶縁テープ","ガラスクロス絶縁テープ","マイカテープ"],"電源プラグ・タップ・ACアダプター用樹脂":["難燃ABS樹脂","難燃ポリカーボネート（PC）","難燃PC/ABS","難燃PBT","難燃PA66","難燃PA6","難燃ポリプロピレン（PP）","ガラス繊維強化難燃PBT","ガラス繊維強化難燃PA66","電気絶縁用ユリア樹脂成形材料","電気絶縁用フェノール樹脂成形材料","メラミン樹脂絶縁成形材料","プラグ用軟質PVC成形材料","プラグ用TPE成形材料","電源コード用ストレインリリーフ樹脂","白色難燃PC成形材料","白色難燃ABS成形材料","白色難燃PC/ABS成形材料","白色軟質PVCケーブル被覆材","白色TPEケーブル被覆材"],"電源回路・絶縁封止材":["ガラス布エポキシ積層板（FR-4）","紙フェノール積層板（FR-1）","紙ガラスエポキシ複合積層板（CEM-3）","変圧器巻線用ポリエステルイミドワニス","巻線用ポリアミドイミドワニス","巻線用ポリウレタンワニス","エポキシ絶縁含浸ワニス","電気絶縁用ポリエステルフィルム","電気絶縁用ポリプロピレンフィルム","電気絶縁用アラミド紙","難燃エポキシ封止材","シリコーン絶縁ポッティング材","ポリウレタン絶縁ポッティング材","電源基板用コンフォーマルコーティング（アクリル系）","電源基板用コンフォーマルコーティング（シリコーン系）","電源基板用コンフォーマルコーティング（ウレタン系）","エポキシ系ソルダーレジスト","シリコーン放熱パッド","セラミックス充填放熱樹脂"],"電線・電源樹脂用添加剤":["水酸化アルミニウム系難燃剤","水酸化マグネシウム系難燃剤","ホウ酸亜鉛系難燃助剤","リン酸エステル系難燃剤","ポリリン酸アンモニウム系難燃剤","メラミンシアヌレート系難燃剤","ホスフィン酸金属塩系難燃剤","カルシウム・亜鉛系PVC熱安定剤","エポキシ化大豆油（PVC安定化・可塑化用）","トリメリット酸系可塑剤（TOTM）","テレフタル酸ビス（2-エチルヘキシル）（DEHT）","ジイソノニルフタレート（DINP）","アジピン酸系可塑剤","PTFE系滴下防止剤"]})
        colorants.update({"白色樹脂・電源筐体の着色材料":["樹脂用表面処理ルチル型酸化チタン","アルミナ処理酸化チタン顔料","シリカ処理酸化チタン顔料","PE系ホワイトマスターバッチ","PP系ホワイトマスターバッチ","PVC系ホワイトマスターバッチ","ABS系ホワイトマスターバッチ","PC系ホワイトマスターバッチ","PBT系ホワイトマスターバッチ","白色樹脂用青味調整顔料","白色樹脂用紫味調整顔料","リトポン（硫化亜鉛・硫酸バリウム）","硫化亜鉛白色顔料","樹脂用酸化亜鉛白色顔料"],"電源筐体・ケーブル用塗装と印刷":["樹脂用白色アクリル塗料","樹脂用白色ポリウレタン塗料","樹脂用白色UV硬化塗料","樹脂用白色エポキシ塗料","樹脂用クリアハードコート","樹脂用艶消しクリア塗料","樹脂用密着プライマー","電源ケーブル用マーキングインク","電源筐体用パッド印刷インク","電源筐体用シルクスクリーンインク","筐体用白色粉体塗料","電源ケーブル用白色印字インク"]})
        metals_and_materials.update({"建築遮音・高密度板材":["高密度石膏ボード","硬質石膏ボード","強化石膏ボード","繊維補強石膏板","石膏繊維板","遮音石膏複合板","木毛セメント板","木片セメント板","セメント結合木質板","押出成形セメント板","軽量気泡コンクリート板（ALC）","コンクリートブロック","中空コンクリートブロック","高密度コンクリート板","粘土れんが","焼成タイル","構造用合板","普通合板","配向性ストランドボード（OSB）","中密度繊維板（MDF）","高密度繊維板（HDF）","ハードボード","パーティクルボード","木質積層板"],"無機繊維吸音材・吸音板":["グラスウールボード","グラスウールフェルト","グラスウールブランケット","高密度グラスウール","ガラスクロス被覆グラスウール","撥水性グラスウール","ロックウールボード","ロックウールフェルト","ロックウールブランケット","高密度ロックウール","ロックウール吸音天井板","ミネラルファイバー吸音板","スラグウール","有孔石膏ボード","有孔けい酸カルシウム板","有孔木質吸音板","有孔金属吸音板","微細孔金属吸音板","多孔質アルミニウム吸音材","多孔質セラミックス吸音材","無機質吸音プラスター","パーライト吸音板","発泡ガラス板"],"防音窓・建具・金属部材":["合わせガラス","遮音合わせガラス","複層ガラス","異厚複層ガラス","三層複層ガラス","真空ガラス","網入りガラス","アルミサッシ用形材","鋼製建具用鋼板","鋼製中空扉芯材","軽量鉄骨下地（LGS）","鋼製防振ばね","防振用金属ばね","防振吊り金具","弾性下地チャンネル","防振支持脚"]})
        plastics.update({"繊維・発泡系吸音材":["ポリエステル繊維吸音材","PET再生繊維吸音ボード","ポリエステル吸音フェルト","ポリエステル不織布吸音材","ポリプロピレン繊維吸音材","ナイロン繊維吸音材","アクリル繊維吸音材","セルロースファイバー断熱吸音材","木質繊維吸音板","木質繊維断熱ボード","軟質繊維板（インシュレーションボード）","綿繊維吸音材","羊毛吸音材","麻繊維吸音材","コルク吸音板","コルク粒状充填材","連続気泡軟質ウレタン吸音フォーム","難燃ウレタン吸音フォーム","再生ウレタンチップ吸音材","連続気泡メラミン吸音フォーム","連続気泡ポリエチレン吸音材","吸音用ポリエステル化粧布","吸音用ガラスクロス","吸音用不織布裏打ち材"],"遮音シート・膜・複合材":["高比重軟質PVC遮音シート","高比重ゴム遮音シート","無機充填ポリオレフィン遮音シート","硫酸バリウム充填遮音樹脂シート","炭酸カルシウム充填遮音樹脂シート","アスファルト系遮音シート","ゴム改質アスファルト遮音シート","遮音フェルト複合シート","遮音ゴム複合石膏板","遮音用ポリビニルブチラール（PVB）中間膜","遮音用EVA中間膜","配管用遮音ラギング材","遮音用柔軟樹脂膜"],"建築防振・制振・床緩衝材":["天然ゴム防振パッド","クロロプレン防振ゴム","EPDM防振ゴム","ブチルゴム制振シート","SBR防振ゴムマット","再生ゴム防振マット","粘弾性ウレタン防振材","微細発泡ウレタン防振材","発泡ゴム防振材","エラストマー防振パッド","コルクゴム複合防振材","コルク床下緩衝材","発泡ポリエチレン床下緩衝材","架橋ポリエチレン床下緩衝材","発泡EVA床下緩衝材","ポリエステル床下緩衝フェルト","ゴムチップ床下緩衝材","アスファルト系制振材","粘弾性アクリル制振材","粘弾性樹脂制振シート","拘束型制振積層材","制振用粘弾性接着剤","防振吊り金具用エラストマー","浮き床用弾性支持材"],"防音建具・隙間気密材料":["EPDM気密パッキン","シリコーンゴム気密パッキン","TPE気密パッキン","発泡EPDM気密テープ","独立気泡ポリエチレン気密テープ","独立気泡PVC気密テープ","ブチルゴム気密テープ","アクリル系気密テープ","ポリウレタン気密シーリング材","変成シリコーン系気密シーリング材","非硬化型遮音シーリング材","アクリル系遮音コーキング材","ポリエチレン製バックアップ材","モヘア気密材","ドア下端用弾性シール材","換気消音器用繊維保護フィルム"]})
        metals_and_materials.update({"スポーツ床・インソール用無機材料":["沈降性シリカ（ゴム補強用）","カオリン系ゴム充填材","タルク系ゴム充填材","軽質炭酸カルシウム（ゴム充填用）","重質炭酸カルシウム（ゴム充填用）","酸化亜鉛（ゴム加硫助剤）","硫黄（ゴム加硫用）","カーボンブラック（ゴム補強用）","炭素繊維シート","ガラス繊維織布","スポーツ床用石英砂"]})
        plastics.update({"ジム・トレーニング用ゴム床材":["再生タイヤゴムチップ","SBRゴム粒状材","EPDMゴム粒状材","天然ゴムチップ","加硫天然ゴムシート","加硫SBRゴムシート","加硫EPDMゴムシート","NR/SBR混合ゴム床材","SBRゴムチップ圧縮成形板","EPDMゴムチップ圧縮成形板","ポリウレタン結合ゴムチップ床材","EPDM表層・SBR下層複合床材","高密度ゴムタイル","ロール状ゴム床材","ゴム製ジョイントマット","ゴム製ウエイトリフティング用緩衝マット","ゴム製トレッドミル下敷きマット","ゴム製防滑床材","スポーツ用ポリウレタン弾性床材","PVCスポーツ床シート","再生ゴム・コルク複合床材","発泡ゴム裏打ち床材"],"運動・ストレッチ用発泡マット素材":["独立気泡EVAフォーム","架橋EVAフォーム","高密度EVAフォーム","低密度EVAフォーム","EVA/PE混合フォーム","架橋ポリエチレンフォーム（XLPE）","非架橋ポリエチレンフォーム","発泡NBRマット材","発泡PVCヨガマット材","発泡TPEヨガマット材","天然ゴムヨガマット材","コルク・天然ゴム積層マット","再生EVAチップ成形材","積層ポリエチレン体操マット芯材","軟質ポリウレタン体操マット芯材","PVCコーティングポリエステルマット表皮","TPUコーティング織布"],"靴・インソール用クッション材":["インソール用EVAフォーム","熱成形EVAインソール材","二層密度EVAフォーム","微細気泡ポリウレタンフォーム","高反発ポリウレタンフォーム","粘弾性ポリウレタンインソール材","連続気泡ポリウレタンインソール材","発泡熱可塑性ポリウレタン（ETPU）","発泡ポリエーテルブロックアミド（EPEBA）","発泡熱可塑性ポリエステルエラストマー","発泡オレフィン系エラストマー（POE）","天然ラテックスフォーム","合成ラテックスフォーム","天然・合成ラテックス混合フォーム","微細発泡ゴムインソール材","シリコーンゲルクッション","ウレタンゲルクッション","熱可塑性エラストマーゲル","SEBS系オイルゲル","粘弾性ゲルヒールパッド","ハニカム構造エラストマークッション","コルク粒子・ラテックス複合材","コルク・EVA複合インソール材","再生ポリウレタンフォームインソール材"],"インソール・靴の支持材と表面材":["熱成形ポリプロピレン支持板","ナイロン製アーチ支持板","TPU製アーチ支持板","ポリエチレン製インソール支持板","炭素繊維強化樹脂支持板","ガラス繊維強化樹脂支持板","熱可塑性複合インソール支持板","セルロース系中底ボード","ポリエステル不織布中底材","靴用圧縮フェルト","羊毛フェルト中敷材","綿帆布中敷材","ポリエステルメッシュ中敷表皮","ナイロンメッシュ中敷表皮","吸汗速乾ポリエステル編地","ポリエステル起毛マイクロファイバー","ポリウレタン人工皮革","マイクロファイバー人工皮革","ポリエステル立体メッシュ","ポリエステル・PU積層中敷表皮"],"ゴムマット・インソール用配合副資材":["ゴム用プロセスオイル","ゴム用ナフテン系プロセスオイル","ゴム用パラフィン系プロセスオイル","ゴム用加硫促進剤","ゴム用老化防止剤","ゴム用オゾン劣化防止ワックス","ゴムチップ用ポリウレタンバインダー","ゴム床用アクリル系接着剤","ゴム床用二液エポキシ接着剤","ゴム床用ウレタンプライマー","インソール積層用ホットメルト接着フィルム","EVAフォーム用架橋剤","樹脂フォーム用発泡剤","靴用水性ポリウレタン接着剤"]})
        colorants.update({"スポーツ床・ゴムマット用色材":["ゴム用カーボンブラック着色材","EPDM用着色マスターバッチ","EVA用着色マスターバッチ","ゴム床用無機顔料分散体","ウレタン床用着色ペースト","スポーツ床用ウレタン着色仕上げ材","スポーツ床用ラインマーキング塗料"]})
        human.update({"人体構成・無機成分":["生体アパタイト","ヒドロキシアパタイト","炭酸置換アパタイト","骨無機質","歯無機質","骨有機基質","カルシウムイオン（Ca²⁺）","マグネシウムイオン（Mg²⁺）","ナトリウムイオン（Na⁺）","カリウムイオン（K⁺）","塩化物イオン（Cl⁻）","炭酸水素イオン（HCO₃⁻）","リン酸水素イオン（HPO₄²⁻）","リン酸二水素イオン（H₂PO₄⁻）","硫酸イオン（SO₄²⁻）","亜鉛イオン（Zn²⁺）","鉄（II）イオン（Fe²⁺）","鉄（III）イオン（Fe³⁺）","銅（II）イオン（Cu²⁺）","ヨウ化物イオン（I⁻）","フッ化物イオン（F⁻）","セレン含有生体分子","骨結合水"],"人体構成・脂質の詳細":["グリセロ脂質","グリセロリン脂質","糖脂質","スフィンゴ脂質","ホスファチジン酸","ホスファチジルグリセロール","リゾホスファチジルエタノールアミン","リゾホスファチジン酸","ホスファチジルイノシトール4リン酸","ホスファチジルイノシトール4,5ビスリン酸","プラスマローゲン","エーテル型リン脂質","グルコシルセラミド","ガラクトシルセラミド","ラクトシルセラミド","ジヒドロセラミド","ジヒドロスフィンゴシン","セラミド1リン酸","グロボシド","コレステロールエステル","スクアレン","ラノステロール","デスモステロール","7デヒドロコレステロール","モノアシルグリセロール","トリアシルグリセロール","ベヘン酸","リグノセリン酸","ネルボン酸","エルカ酸","ドコサペンタエン酸","γリノレン酸","アドレン酸","エイコサジエン酸","セバシン酸","皮脂ワックスエステル","グリセロール"],"人体構成・糖鎖と単糖":["糖タンパク質","N結合型糖鎖","O結合型糖鎖","複合型N結合糖鎖","高マンノース型N結合糖鎖","混成型N結合糖鎖","グリコサミノグリカン","デルマタン硫酸","ヘパリン","グリコカリックス","グルコサミン","ガラクトサミン","Nアセチルグルコサミン","Nアセチルガラクトサミン","Nアセチルノイラミン酸","グルクロン酸","イズロン酸","マンノース","ガラクトース","フコース","キシロース","リボース","デオキシリボース","フルクトース","ラクトース（乳糖）","UDPグルコース","UDPガラクトース","UDPグルクロン酸","UDP-Nアセチルグルコサミン","UDP-Nアセチルガラクトサミン","GDPマンノース","GDPフコース","CMP-Nアセチルノイラミン酸"],"人体構成・核酸と補酵素":["アデニン","グアニン","シトシン","チミン","ウラシル","デオキシアデノシン","デオキシグアノシン","デオキシシチジン","チミジン","dAMP","dGMP","dCMP","dTMP","dATP","dGTP","dCTP","dTTP","snRNA","snoRNA","lncRNA","circRNA","ミトコンドリアDNA","ヌクレオソーム","補酵素A（CoA）","チアミン二リン酸（TPP）","ピリドキサール5リン酸（PLP）","テトラヒドロ葉酸（THF）","5メチルテトラヒドロ葉酸","メチルコバラミン","アデノシルコバラミン","ビオチン","ユビキノン（CoQ10）","ユビキノール","Sアデノシルメチオニン","Sアデノシルホモシステイン","リポ酸","ヘム","ヘムa","ヘムb","ヘムc","ホスホクレアチン"],"人体構成・ビタミン類":["レチノール","レチナール","レチノイン酸","チアミン（ビタミンB1）","リボフラビン（ビタミンB2）","ニコチン酸","ニコチンアミド","パントテン酸","ピリドキシン","ピリドキサール","ピリドキサミン","葉酸","コバラミン","アスコルビン酸","デヒドロアスコルビン酸","コレカルシフェロール","エルゴカルシフェロール","カルシジオール","カルシトリオール","αトコフェロール","γトコフェロール","フィロキノン","メナキノン4","メナキノン7"],"人体構成・組織基質と分泌物":["細胞膜脂質二重層","骨オステオイド","骨コラーゲン基質","軟骨細胞周囲基質","軟骨間質基質","椎間板髄核基質","皮膚角質細胞間脂質","角質細胞膜複合体","角質細胞の天然保湿因子（NMF）","ピロリドンカルボン酸（PCA）","ウロカニン酸","涙液脂質層","涙液ムチン層","肺サーファクタント","サーファクタントタンパク質A","サーファクタントタンパク質B","サーファクタントタンパク質C","サーファクタントタンパク質D","ムチン","MUC1","MUC2","MUC4","MUC5AC","MUC5B","MUC6","MUC7","MUC16","アメロゲニン","アメロブラスチン","エナメリン","象牙質シアロリンタンパク質","象牙質基質タンパク質1","ミエリン塩基性タンパク質","プロテオリピドタンパク質1","ミエリン関連糖タンパク質","ミエリンオリゴデンドロサイト糖タンパク質"],"人体構成・アミノ酸誘導体と低分子":["ヒドロキシプロリン","ヒドロキシリシン","セレノシステイン","シスチン","カルノシン","アンセリン","βアラニン","クレアチンリン酸","ホスホセリン","ホスホエタノールアミン","コリン","ベタイン","トリメチルグリシン","イノシトール","ミオイノシトール","オロト酸","オロチジン一リン酸","ウロビリノーゲン","ウロビリン","ステルコビリン","メチルマロン酸","グルタル酸","αケト酪酸","αケトイソカプロン酸","グリコール酸","シュウ酸","酢酸","ギ酸","プロピオン酸","酪酸","乳酸塩","ピルビン酸塩"]})
        plastics.update({"ビニール・塩ビフィルムとシート":["透明軟質PVCフィルム","半透明軟質PVCフィルム","着色軟質PVCフィルム","硬質PVCフィルム","半硬質PVCシート","軟質PVCシート","耐寒軟質PVCシート","耐熱PVCフィルム","難燃PVCシート","帯電防止PVCフィルム","耐候PVCフィルム","可塑剤低移行PVCフィルム","PVCストレッチフィルム","PVCシュリンクフィルム","PVCテーブルクロス材","PVC透明間仕切りシート","PVCコーティング織布","PVCレザー表皮材","PVC床用化粧フィルム","PVC壁紙表層フィルム","PVC防水シート","PVC防炎ターポリン","PVCメッシュシート","PVC発泡壁紙基材"],"ポリエチレン・ポリプロピレンフィルム":["LDPEフィルム","LLDPEフィルム","HDPEフィルム","MDPEフィルム","メタロセンLLDPEフィルム","PEインフレーションフィルム","PEキャストフィルム","PEストレッチフィルム","PEシュリンクフィルム","PE気泡緩衝材","PE防湿フィルム","PE養生シート","PE農業用マルチフィルム","CPPフィルム（無延伸ポリプロピレン）","OPPフィルム（二軸延伸ポリプロピレン）","IPPフィルム（インフレーションポリプロピレン）","透明CPP包装フィルム","ヒートシール性OPPフィルム","マットOPPフィルム","パール調PPフィルム","PPシュリンクフィルム","PP合成紙"],"透明・柔軟・特殊樹脂フィルム":["二軸延伸PETフィルム（BOPET）","無延伸PETフィルム","PETシュリンクフィルム","PETGシュリンクフィルム","PETG透明シート","二軸延伸ナイロンフィルム（BOPA）","無延伸ナイロンフィルム（CPA）","EVOHバリアフィルム","PVDCバリアフィルム","PVDC食品包装ラップ","PE食品包装ラップ","PVC食品包装ラップ","EVAフィルム","EVA農業用フィルム","TPU透明フィルム","TPU防水透湿フィルム","TPE柔軟フィルム","POEフィルム","PVB合わせガラス用フィルム","水溶性PVAフィルム","酢酸セルロースフィルム","三酢酸セルロース光学フィルム","ポリカーボネートフィルム","PMMA透明フィルム","COP光学フィルム","COC透明フィルム","PTFEフィルム","FEPフィルム","PFAフィルム","ETFEフィルム","PVDFフィルム","ポリイミドフィルム","PLA包装フィルム","PBAT系生分解性フィルム","デンプン・生分解性ポリエステル複合フィルム"],"包装袋・多層ラミネート素材":["PET/PE積層フィルム","OPP/CPP積層フィルム","OPP/PE積層フィルム","ナイロン/PE積層フィルム","PET/CPP積層フィルム","PE/EVOH/PE共押出フィルム","PP/EVOH/PP共押出フィルム","PA/EVOH/PE共押出フィルム","PET/アルミ箔/PE積層フィルム","PET/アルミ箔/CPP積層フィルム","アルミ蒸着PETフィルム","アルミ蒸着OPPフィルム","酸化ケイ素蒸着PETフィルム","酸化アルミニウム蒸着PETフィルム","PVDCコートOPPフィルム","PVAバリアコートフィルム","紙/PEラミネート材","紙/アルミ箔/PE複合材","PE織布ラミネートシート","PP織布ラミネートシート","アイオノマーシーラントフィルム","EVAヒートシール層","酸変性ポリオレフィン接着層","ポリウレタン系ラミネート接着剤"],"建築・生活用樹脂シート":["PE防水シート","HDPE遮水シート","LLDPE遮水シート","TPO防水シート","EVA防水シート","ポリウレタン防水膜","EPDM防水膜","PEブルーシート基材","PVC透明カーテン材","PE気密防湿シート","透湿防水ポリエチレン不織布","透湿防水ポリプロピレン不織布","微多孔ポリエチレンフィルム","微多孔ポリプロピレンフィルム","PVC粘着化粧シート","PET粘着保護フィルム","PE粘着保護フィルム","OPP粘着テープ基材","セロハン粘着テープ基材","シリコーン離型PETフィルム"],"ビニール・包装フィルム用添加剤":["フタル酸ビス（2-エチルヘキシル）（DEHP）","フタル酸ジイソデシル（DIDP）","シクロヘキサンジカルボン酸ジイソノニル（DINCH）","塩ビ用有機スズ系熱安定剤","塩ビ用バリウム・亜鉛系熱安定剤","塩ビ用アクリル系加工助剤","塩ビ用アクリル系耐衝撃改質剤","塩ビ用MBS耐衝撃改質剤","ハイドロタルサイト系安定剤","フィルム用シリカアンチブロッキング剤","フィルム用タルクアンチブロッキング剤","フィルム用ステアリン酸アミド","フィルム用グリセリン脂肪酸エステル","フィルム用帯電防止剤","フィルム用防曇剤","フィルム用紫外線安定剤","フィルム用シリコーン系滑剤","フィルム用ポリイソブチレン粘着付与剤"]})
        human.update({"人体分泌物・皮膚と体表":["エクリン汗","アポクリン汗","皮膚表面脂質膜","皮脂腺分泌物","耳垢","乾性耳垢","湿性耳垢","耳垢腺分泌物","外耳道皮脂","落屑（剥離角質細胞）","ふけ","胎脂","マイボーム腺分泌物","ツァイス腺分泌物","モル腺分泌物"],"人体分泌物・眼と口腔":["基礎涙液","反射性涙液","情動性涙液","涙液水層","結膜粘液","眼脂","漿液性唾液","粘液性唾液","混合唾液","耳下腺唾液","顎下腺唾液","舌下腺唾液","小唾液腺分泌液","歯肉溝滲出液","象牙細管液","舌苔"],"人体分泌物・鼻と呼吸器":["鼻腺分泌液","鼻粘膜粘液","副鼻腔粘液","気道表面液","気道粘液","気管支分泌液","細気管支表面液","線毛周囲液層","肺胞被覆液","喀痰","漿液性鼻汁","粘液性鼻汁","呼吸器飛沫","呼吸器由来エアロゾル"],"人体分泌物・消化器":["胃酸","胃粘液","胃腺分泌液","胃内因子","胃粘膜重炭酸分泌液","十二指腸腺分泌液","小腸粘液","大腸粘液","直腸粘液","腸陰窩分泌液","膵腺房分泌液","膵管重炭酸分泌液","肝胆汁","胆嚢胆汁","胆管分泌液","食道粘液","消化管内容物","胃内容物","小腸内容物","大腸内容物"],"人体分泌物・泌尿生殖と乳腺":["糸球体濾液（原尿）","尿細管液","集合管内尿","前立腺液","精嚢分泌液","尿道球腺分泌液","精巣上体管腔液","精漿","子宮頸管粘液","子宮内膜分泌液","卵管液","膣分泌液","大前庭腺分泌液","尿道周囲腺分泌液","包皮垢","月経排出液","卵胞液","初乳（ヒト）","移行乳（ヒト）","成熟乳（ヒト）","乳腺分泌脂肪球"],"人体体液・排出物と滲出液":["乳び","リンパ管内乳び","間質液","血管外液","組織間液","胸膜腔液","腹膜腔液","心膜腔液","関節滑膜液","滑液包内液","腱鞘滑液","網膜下液","創傷滲出液","漿液性滲出液","漏出液","水疱液","嚢胞液","膿","便","胎便","便中粘液"],"人体分泌物・代表的構成タンパク質":["スタセリン","ヒスタチン1","ヒスタチン3","ヒスタチン5","酸性プロリンリッチ唾液タンパク質","塩基性プロリンリッチ唾液タンパク質","糖鎖付加プロリンリッチ唾液タンパク質","分泌型IgA","ラクトフェリン","涙液リポカリン","ダーマイシジン","シスタチンS","シスタチンSA","シスタチンSN","シスタチンC","ムチンMUC3A","ムチンMUC12","ムチンMUC13","ムチンMUC15","ムチンMUC17","ムチンMUC19","ムチンMUC20","トレフォイル因子1","トレフォイル因子2","トレフォイル因子3","ラクトアルブミン","ヒトβカゼイン","ヒトκカゼイン","乳脂肪球膜タンパク質"],"人体分泌物・代表的脂質と糖質":["サピエン酸","セバレイン酸","皮脂由来スクアレン","涙液ワックスエステル","乳脂肪球膜リン脂質","ヒト乳オリゴ糖（HMO）","2′フコシルラクトース","3フコシルラクトース","ラクト-N-テトラオース","ラクト-N-ネオテトラオース","3′シアリルラクトース","6′シアリルラクトース","タウロケノデオキシコール酸","グリコケノデオキシコール酸","グリコデオキシコール酸","タウロデオキシコール酸","胆汁酸塩"]})
        metals_and_materials.update({"LED・照明用半導体と基板":["窒化ガリウム（GaN）","窒化インジウムガリウム（InGaN）","窒化アルミニウムガリウム（AlGaN）","リン化アルミニウムガリウムインジウム（AlGaInP）","リン化ガリウム（GaP）","ヒ化ガリウム（GaAs）","リン化ガリウムヒ素（GaAsP）","サファイア単結晶基板","炭化ケイ素基板（SiC）","シリコン単結晶基板","窒化ガリウム基板","酸化インジウムスズ透明電極（ITO）","アルミニウムドープ酸化亜鉛透明電極（AZO）","LED用金ボンディングワイヤ","LED用銅ボンディングワイヤ","LED用銀ボンディングワイヤ","LED用アルミニウムボンディングワイヤ","LED用銀めっき銅リードフレーム","LED用アルミナセラミック基板","LED用窒化アルミニウムセラミック基板","アルミベース銅張積層板","銅ベース金属基板"],"照明器具・ガラス・金属部材":["ソーダ石灰ガラス","ホウケイ酸ガラス","石英ガラス","乳白ガラス","すりガラス","照明用フロストガラス","照明用プリズムガラス","照明用アルミニウム反射板","照明用銀反射膜","照明用アルミニウム蒸着反射膜","アルミニウム押出形材放熱器","照明用ダイカストアルミ筐体","照明用鋼板筐体","電球口金用黄銅","電球口金用アルミニウム","タングステンフィラメント","モリブデン導入線","蛍光灯用タングステン電極","電球用アルゴン封入ガス","電球用窒素封入ガス","蛍光灯用水銀蒸気","蛍光灯用アルゴン封入ガス","放電灯用石英発光管","照明用アルミナ発光管"],"建築用木材・樹種別製材":["スギ製材","ヒノキ製材","アカマツ製材","クロマツ製材","カラマツ製材","トドマツ製材","エゾマツ製材","モミ製材","ツガ製材","ヒバ製材","クリ製材","ケヤキ製材","ナラ製材","ブナ製材","カシ製材","サクラ製材","キリ製材","シラカバ製材","タモ製材","カエデ製材","ベイマツ製材（ダグラスファー）","ベイツガ製材","ベイヒバ製材","ホワイトウッド製材（スプルース系）","レッドウッド製材（欧州アカマツ系）","ウェスタンレッドシダー製材","ラジアータパイン製材","ラワン製材（商業材区分）","チーク製材","ウォールナット製材","アカシア製材","ゴムノキ製材"],"建築用木材・加工木質建材":["天然乾燥木材","人工乾燥木材（KD材）","未乾燥製材（グリーン材）","無垢木材","構造用製材","造作用製材","構造用集成材","造作用集成材","直交集成板（CLT）","単板積層材（LVL）","平行ストランド材（PSL）","積層ストランド材（LSL）","オリエンテッドストランドランバー（OSL）","接着重ね材","接着合わせ材","フィンガージョイント木材","化粧単板","化粧合板","針葉樹合板","広葉樹合板","ランバーコア合板","木質I形梁","無垢フローリング材","複合フローリング材","木製羽目板","木製外壁板","竹集成材","竹積層板","木質セメント複合板","木質繊維断熱材（建材）","圧縮木材","熱処理木材","アセチル化木材","フルフリル化木材","加圧注入防腐木材","難燃処理木材","オイル仕上げ木材","塗装仕上げ木材","再生木材","解体古材"]})
        plastics.update({"LED・照明用光学樹脂と絶縁材":["LED用透明シリコーン封止材","LED用フェニル系シリコーン封止材","LED用エポキシ封止樹脂","LED用シリコーンレンズ","照明用PMMAレンズ","照明用ポリカーボネートレンズ","光拡散PMMA板","光拡散ポリカーボネート板","光拡散PETフィルム","導光板用光学PMMA","光学用シクロオレフィン樹脂","微細プリズム光学フィルム","照明用乳白ポリカーボネートカバー","照明用乳白アクリルカバー","LED用高反射PPA樹脂","LED用高反射PCT樹脂","LED用高反射シリコーン成形材","照明用難燃ポリカーボネート筐体","照明用難燃PBTソケット材","LED基板用熱伝導性絶縁樹脂","LED用熱伝導性シリコーングリース","LED用放熱接着剤"],"木材加工用接着・保護樹脂":["木材用ユリア樹脂接着剤","木材用メラミン尿素樹脂接着剤","木材用フェノール樹脂接着剤","木材用レゾルシノール樹脂接着剤","木材用フェノールレゾルシノール樹脂接着剤","木材用水性高分子イソシアネート系接着剤（API）","木材用ポリウレタン接着剤","木質板用ポリメリックMDI接着剤","木材用酢酸ビニル系接着剤","木材用EVAホットメルト接着剤","木材用撥水ワックス","木材用樹脂含浸材","木材用シリコーン撥水剤"]})
        colorants.update({"照明・LED用蛍光体と光拡散材":["セリウム付活イットリウムアルミニウムガーネット（YAG:Ce）","セリウム付活ルテチウムアルミニウムガーネット（LuAG:Ce）","ユウロピウム付活窒化ケイ素ストロンチウム系蛍光体","ユウロピウム付活CaAlSiN3蛍光体","ユウロピウム付活βサイアロン蛍光体","ユウロピウム付活ケイ酸塩蛍光体","マンガン付活フッ化ケイ酸カリウム（KSF）蛍光体","ユウロピウム付活酸化イットリウム蛍光体","テルビウム付活リン酸ランタン系蛍光体","ユウロピウム付活バリウムマグネシウムアルミン酸塩蛍光体","ハロリン酸カルシウム系蛍光体","照明用白色光拡散顔料","照明用シリコーン光拡散粒子","照明用アクリル光拡散粒子","照明用シリカ光拡散粒子","照明用白色反射塗料"],"木材用塗料・着色仕上げ":["木材用オイルステイン","木材用水性ステイン","木材用ウレタンニス","木材用アクリルクリア塗料","木材用ラッカー","木材用浸透性保護塗料","木材用造膜性保護塗料","木材用ワックス仕上げ材","木材用亜麻仁油仕上げ材","木材用桐油仕上げ材","木材用シェラック塗料","木材用UV硬化塗料","木材用着色顔料分散体"]})
        metals_and_materials.update({"空調・冷凍用熱交換器と配管材料":["リン脱酸銅管（C1220T）","空調用継目無銅管","内面溝付銅管","空調用銅毛細管","空調用アルミニウムフィン","親水処理アルミフィン","耐食処理アルミフィン","無塗装アルミフィン","アルミニウム合金製マイクロチャネル管","空調用アルミニウムろう付けクラッド材","銅製冷媒分配管","銅製冷媒ヘッダー","冷媒配管用黄銅継手","冷媒配管用銅継手","冷媒配管用リン銅ろう材","冷媒配管用銀ろう材","ステンレス製冷媒配管","空調用アルミニウム製熱交換器","銅管アルミフィン複合熱交換器","銅製熱交換器フィン","空調用ステンレス熱交換板"],"空調・圧縮機・モーター用金属と無機材":["圧縮機用鋳鉄材","圧縮機用球状黒鉛鋳鉄","圧縮機用炭素鋼シェル材","圧縮機用焼結鉄部品","圧縮機用軸受鋼","圧縮機用アルミニウム合金","圧縮機用リン青銅軸受材","圧縮機用銅巻線","空調モーター用無方向性電磁鋼板","空調モーター用フェライト磁石","空調モーター用ネオジム磁石","空調用ステンレス鋼製ファン","空調用亜鉛めっき鋼板ダクト","空調用アルミニウムダクト","室外機用溶融亜鉛めっき鋼板","室外機用塗装鋼板","室外機用アルミニウム筐体","空調用吸湿シリカゲル","冷凍回路用モレキュラーシーブ乾燥剤","空調用ゼオライト吸着材","空調用活性炭吸着材"],"空調設備・冷媒と作動流体":["冷媒R32（ジフルオロメタン）","冷媒R410A（R32/R125混合物）","冷媒R125（ペンタフルオロエタン）","冷媒R134a（1,1,1,2-テトラフルオロエタン）","旧冷媒R22（クロロジフルオロメタン）","冷媒R407C（R32/R125/R134a混合物）","冷媒R454B（R32/R1234yf混合物）","冷媒R1234yf","冷媒R1234ze(E)","冷媒R290（プロパン）","冷媒R600a（イソブタン）","冷媒R744（二酸化炭素）","冷媒R717（アンモニア）","空調冷却用プロピレングリコール水溶液","空調冷却用エチレングリコール水溶液","空調用鉱物系冷凍機油","アルキルベンゼン系冷凍機油","ポリオールエステル系冷凍機油（POE）","ポリビニルエーテル系冷凍機油（PVE）","ポリアルキレングリコール系冷凍機油（PAG）"]})
        plastics.update({"エアコン・換気設備用筐体とファン樹脂":["室内機用ABS筐体材","室内機用HIPS筐体材","室内機用難燃PC/ABS筐体材","室内機用PP化粧パネル材","室内機用AS樹脂ファン材","空調用ガラス繊維強化ASファン材","空調用ガラス繊維強化PPファン材","空調用ガラス繊維強化PAファン材","空調用PBTファン材","空調用難燃PBTコネクター材","空調用POM軸受樹脂","空調用樹脂製風向板","空調用樹脂製ルーバー材","空調用ポリプロピレンドレンパン材","空調用ABSドレンパン材","空調用耐候性ASA樹脂外装材","空調用ポリカーボネート表示カバー","換気扇用難燃樹脂筐体材"],"空調用断熱・防振・気密材料":["冷媒管用独立気泡ポリエチレン保温材","冷媒管用架橋ポリエチレン保温材","冷媒管用独立気泡NBR/PVC発泡断熱材","冷媒管用EPDM発泡断熱材","冷媒管用ポリウレタン断熱材","空調ダクト用グラスウール断熱材","アルミ箔付き空調ダクト断熱材","空調用発泡ポリスチレンドレンパン断熱材","空調用発泡ポリエチレン結露防止材","空調用独立気泡気密パッキン","空調用発泡ウレタン気密パッキン","空調用EPDM気密シール","空調用シリコーンゴムシール","圧縮機用防振ゴムブッシュ","室外機用防振エラストマーパッド","空調配管用粘着保温テープ","冷媒管用耐候性保温材外皮","空調配管用非粘着PVCテープ","空調用ブチル系ダクトシール材"],"空調フィルター・換気・排水材料":["ポリプロピレン製エアフィルターネット","ポリエステル製エアフィルターネット","ナイロン製エアフィルターネット","PET不織布エアフィルター","PP不織布エアフィルター","ポリプロピレンメルトブローエアフィルター","エレクトレット不織布フィルター","グラスファイバーろ材","HEPA用微細ガラス繊維ろ材","HEPA用合成繊維ろ材","活性炭担持不織布フィルター","ゼオライト担持フィルター","空調用ハニカム活性炭フィルター","空調用ポリウレタン発泡フィルター","空調用PETフィルター枠材","空調用軟質PVCドレンホース","空調用ポリエチレンドレンホース","空調用硬質PVC排水管","空調用樹脂製フレキシブルダクト","空調用アルミ蒸着樹脂フレキシブルダクト","空調ダクト用ポリエステル補強布","空調用熱交換換気素子（樹脂膜型）","空調用熱交換換気素子（加工紙型）"],"空調回路・圧縮機用樹脂絶縁部材":["圧縮機巻線用ポリエステルイミド絶縁皮膜","圧縮機巻線用ポリアミドイミド絶縁皮膜","圧縮機用耐冷媒絶縁フィルム","圧縮機用絶縁紙","圧縮機用PTFE摺動材","圧縮機用PEEK摺動材","空調基板用防湿樹脂コーティング","空調基板用シリコーン封止材","空調用熱伝導性樹脂パッド","空調用耐熱電線被覆材"]})
        colorants.update({"空調機器・熱交換器用塗装と機能性皮膜":["アルミフィン用親水性アクリル樹脂塗膜","アルミフィン用親水性ビニル樹脂塗膜","アルミフィン用親水性無機系皮膜","アルミフィン用耐食性下塗り塗膜","アルミフィン用親水性プレコート塗料","アルミフィン用撥水性塗膜","熱交換器用エポキシ系防食塗膜","熱交換器用ポリウレタン系防食塗膜","室外機用ポリエステル粉体塗装","室外機用アクリル焼付塗装","室外機用耐候性フッ素樹脂塗装","室外機用防錆プライマー","室内機用白色樹脂着色材","室内機用艶消し塗装","空調用表示印刷インク","空調用アルミフィン表面化成処理皮膜"]})
        metals_and_materials.update({"スマートフォン・筐体とガラス":["化学強化アルミノケイ酸ガラス","リチウムアルミノケイ酸ガラス","スマートフォン用超薄板ガラス（UTG）","スマートフォン用ガラスセラミックス","カメラ保護用サファイアガラス","スマートフォン用アルミニウム合金フレーム","スマートフォン用チタン合金フレーム","スマートフォン用ステンレス鋼フレーム","スマートフォン用マグネシウム合金フレーム","スマートフォン用ジルコニアセラミック背面材","スマートフォン用陽極酸化アルミニウム","スマートフォン用金属製ボタン材"],"スマートフォン・半導体と電子部品":["高純度単結晶シリコン","シリコンオンインシュレーター（SOI）基板","低温ポリシリコン（LTPS）","アモルファスシリコン薄膜","インジウムガリウム亜鉛酸化物（IGZO）","二酸化ケイ素絶縁膜","窒化ケイ素絶縁膜","酸化ハフニウムゲート絶縁膜","タンタル窒化物バリア膜","銅薄膜配線","アルミニウム薄膜配線","金めっき接点","パラジウムめっき接点","電子部品用タンタル","五酸化タンタル誘電体","積層セラミックコンデンサー用チタン酸バリウム","積層セラミックコンデンサー用ニッケル電極","電子部品用酸化亜鉛セラミックス","RF用窒化アルミニウム圧電膜","RF用タンタル酸リチウム","RF用ニオブ酸リチウム","高周波用セラミック誘電体","スマートフォン用高周波シールド金属板","スマートフォン用銅箔アンテナ"],"スマートフォン・電池電極と電解質材料":["コバルト酸リチウム（LCO）","ニッケルマンガンコバルト酸リチウム（NMC）","ニッケルコバルトアルミニウム酸リチウム（NCA）","リン酸鉄リチウム（LFP）","マンガン酸リチウム（LMO）","天然黒鉛負極材","人造黒鉛負極材","シリコン酸化物系負極材（SiOx）","シリコン・炭素複合負極材","電池用銅集電箔","電池用アルミニウム集電箔","リチウムイオン電池用導電性カーボン","ヘキサフルオロリン酸リチウム（LiPF6）","ビスフルオロスルホニルイミドリチウム（LiFSI）","炭酸エチレン（EC）","炭酸ジメチル（DMC）","炭酸エチルメチル（EMC）","炭酸ジエチル（DEC）","フルオロエチレンカーボネート（FEC）","炭酸ビニレン（VC）"],"スマートフォン・カメラと音響・放熱材料":["カメラ用光学クラウンガラス","カメラ用光学フリントガラス","カメラ用赤外線吸収ガラス","カメラ用酸化ケイ素光学薄膜","カメラ用酸化チタン光学薄膜","カメラ用フッ化マグネシウム反射防止膜","CMOS撮像素子用シリコン","スマートフォン用ネオジム鉄ホウ素磁石（NdFeB）","小型スピーカー用軟磁性鋼材","振動モーター用タングステン合金","スマートフォン用銅製放熱板","熱拡散用人造グラファイトシート","熱分解グラファイト放熱シート","銅製ベイパーチャンバー材","窒化ホウ素系熱伝導充填材","フェライト系磁気シールドシート"]})
        plastics.update({"スマートフォン・ディスプレイ樹脂と光学膜":["フレキシブルOLED用ポリイミド基板","透明ポリイミドフィルム（CPI）","OLED用薄膜封止有機層","OLED用光学透明接着フィルム（OCA）","光学透明液状接着剤（LOCA）","ディスプレイ用PVA偏光膜","ディスプレイ用TAC偏光保護フィルム","ディスプレイ用COP位相差フィルム","ディスプレイ用円偏光板","ディスプレイ用反射型偏光フィルム","液晶表示用配向ポリイミド膜","液晶表示用ネマチック液晶混合物","液晶表示用光拡散フィルム","液晶表示用プリズムフィルム","液晶表示用反射PETフィルム","液晶表示用アクリル導光板","タッチパネル用透明導電フィルム","タッチパネル用銀ナノワイヤ透明導電膜","画面保護用PETフィルム","画面保護用TPUフィルム","画面保護用UV硬化樹脂"],"スマートフォン・バッテリー樹脂材料":["電池用微多孔PEセパレーター","電池用微多孔PPセパレーター","電池用PP/PE/PP多層セパレーター","電池用セラミック被覆セパレーター","電池正極用PVDF結着材","電池負極用SBR結着材","電池負極用カルボキシメチルセルロース（CMC）","電池用アルミラミネート外装フィルム","電池用ポリオレフィン封止材","電池用耐熱絶縁テープ"],"スマートフォン・基板と筐体樹脂・接着材":["スマートフォン用ガラスエポキシHDI基板材","フレキシブル基板用ポリイミド銅張積層板","フレキシブル基板用カバーレイフィルム","高周波基板用液晶ポリマー（LCP）フィルム","高周波基板用変性ポリイミド","半導体用エポキシモールド樹脂","半導体用アンダーフィル樹脂","異方性導電フィルム（ACF）","異方性導電ペースト（ACP）","スマートフォン用ポリカーボネート背面材","スマートフォン用PC/ABS筐体材","スマートフォン用ガラス繊維強化樹脂フレーム","スマートフォン用アンテナ絶縁樹脂","スマートフォン用TPU保護ケース材","スマートフォン用シリコーン保護ケース材","スマートフォン用防水粘着テープ","スマートフォン用アクリルフォーム両面テープ","スマートフォン用シリコーン防水ガスケット","スマートフォン用発泡樹脂緩衝材","スマートフォン用熱伝導性ギャップフィラー","スマートフォン用熱伝導性シリコーンシート","スマートフォン用絶縁PETシート"],"スマートフォン・カメラ・スピーカー部材":["カメラ用光学COPレンズ","カメラ用光学COCレンズ","カメラ用光学ポリカーボネートレンズ","カメラ用UV硬化光学接着剤","カメラ用黒色遮光樹脂","カメラ用液晶ポリマーレンズホルダー","小型スピーカー用PET振動膜","小型スピーカー用PEN振動膜","小型スピーカー用PEEK振動膜","小型スピーカー用ポリイミド振動膜","小型スピーカー用TPUエッジ材","マイク用防水透音ePTFE膜","スピーカー用防塵メッシュ","ハプティクス用弾性緩衝樹脂"]})
        colorants.update({"スマートフォン・表示発光材料と色材":["OLED用有機正孔輸送材料","OLED用有機電子輸送材料","OLED用有機正孔注入材料","OLED用有機電子注入材料","OLED用赤色発光有機材料","OLED用緑色発光有機材料","OLED用青色発光有機材料","OLED用リン光イリジウム錯体","OLED用蛍光発光材料","OLED用熱活性化遅延蛍光材料（TADF）","液晶カラーフィルター用赤色顔料","液晶カラーフィルター用緑色顔料","液晶カラーフィルター用青色顔料","ディスプレイ用ブラックマトリックス材料","カメラセンサー用RGBカラーフィルター材料"],"スマートフォン・表面仕上げと機能性皮膜":["画面用フッ素系指紋防止皮膜","画面用撥油性コーティング","画面用反射防止コーティング","画面用防眩コーティング","画面用透明ハードコート","OLED用無機薄膜封止層","スマートフォン用陽極酸化着色皮膜","スマートフォン用PVD装飾皮膜","スマートフォン用DLC表面皮膜","スマートフォン用背面ガラス着色インク","スマートフォン用白色筐体着色材","スマートフォン用黒色筐体着色材","スマートフォン用UV硬化外装塗料","カメラ用遮光黒色塗膜"]})
        metals_and_materials.update({"ベッド・マットレス用金属と木質部材":["マットレス用硬鋼線","マットレス用高炭素鋼ばね線","マットレス用ピアノ線","ボンネルコイル用ばね鋼","ポケットコイル用ばね鋼","連続コイル用ばね鋼","マットレス用亜鉛めっき鋼線","マットレス用鋼製補強枠","ベッド用鋼管フレーム材","ベッド用アルミニウムフレーム材","ベッド用木製すのこ材","ベッド用積層曲げ木材","ベッド用ブナ積層板","ベッド用バーチ積層板","ベッド用パイン集成材","ベッド用天然木化粧板","ベッド用メラミン化粧木質板","ベッド用プリント化粧繊維板","ベッド用籐編み材"]})
        plastics.update({"寝具・天然繊維と再生繊維":["寝具用綿繊維","寝具用長繊維綿","寝具用綿わた","寝具用羊毛わた","寝具用メリノ羊毛","寝具用キャメル毛","寝具用カシミヤ毛","寝具用アルパカ毛","寝具用絹わた（真綿）","寝具用麻繊維（リネン）","寝具用ラミー繊維","寝具用ヘンプ繊維","寝具用カポック繊維","寝具用レーヨン繊維","寝具用モダール繊維","寝具用リヨセル繊維","寝具用再生竹セルロース繊維","寝具用キュプラ繊維","寝具用酢酸セルロース繊維","寝具用ヤシ繊維（コイヤー）","寝具用ラテックス結合ヤシ繊維"],"布団・枕用羽毛と詰め物":["ダックダウン","グースダウン","ダックフェザー","グースフェザー","ダウン・フェザー混合わた","洗浄羽毛","再生羽毛","ポリエステル中空短繊維わた","ポリエステル中空捲縮わた","ポリエステル極細繊維わた","シリコーン加工ポリエステルわた","ポリエステル粒わた","再生ポリエステルわた","低融点ポリエステル熱接着わた","ポリエステル固わた","ポリエステル・綿混合わた","羊毛・ポリエステル混合わた","枕用そば殻","枕用籾殻","枕用ヒノキチップ","枕用コルクチップ","枕用ポリエチレン中空パイプ","枕用ポリプロピレンパイプ","枕用発泡ポリスチレン微粒子","枕用発泡ポリエチレンビーズ","枕用ウレタンチップ","枕用ラテックスチップ"],"マットレス・クッション用発泡材と立体構造材":["寝具用軟質ポリウレタンフォーム","寝具用低反発ポリウレタンフォーム","寝具用高反発ポリウレタンフォーム","寝具用高弾性ポリウレタンフォーム（HR）","寝具用連続気泡ウレタンフォーム","寝具用ゲル含有ウレタンフォーム","寝具用再生ウレタンチップ成形材","寝具用天然ラテックスフォーム","寝具用合成ラテックスフォーム","寝具用ダンロップ製法ラテックスフォーム","寝具用タラレー製法ラテックスフォーム","寝具用ポリエチレン三次元網状繊維材","寝具用ポリエステル三次元網状繊維材","寝具用熱可塑性エラストマー立体格子材","寝具用シリコーンゲルパッド","寝具用ウレタンゲルパッド","マットレス用ポリエステルニードルパンチフェルト","マットレス用再生繊維フェルト","マットレス用綿フェルト","マットレス用硬質繊維クッション層","マットレス用ポケットコイル不織布","寝具用ポリエステル立体スペーサー編地"],"布団側地・シーツ・カバー生地":["綿平織寝具生地","綿サテン寝具生地","綿ブロード寝具生地","綿パーケール寝具生地","綿ガーゼ寝具生地","綿二重ガーゼ寝具生地","綿フランネル寝具生地","綿パイル寝具生地","綿・ポリエステル混紡寝具生地","ポリエステル平織寝具生地","ポリエステルニット寝具生地","ポリエステルマイクロファイバー寝具生地","ポリエステル起毛フリース寝具生地","ポリエステルボア寝具生地","アクリル毛布用繊維","ポリエステル毛布用繊維","羊毛毛布用織地","絹サテン寝具生地","麻平織寝具生地","リヨセル寝具生地","高密度ダウンプルーフ側地","マットレス用ジャカード織地","マットレス用キルティング生地","寝具用トリコット編地","寝具用不織布裏地","寝具用ポリエステル縫製糸","寝具用綿縫製糸"],"寝具・ベッド用機能性素材と副資材":["寝具用防水透湿ポリウレタン膜","寝具用TPU防水ラミネート生地","寝具用PE防水裏地","寝具用高密度防ダニ織地","寝具用吸湿発熱アクリル系繊維","寝具用吸湿速乾ポリエステル繊維","寝具用高熱伝導ポリエチレン繊維","寝具用相変化材料マイクロカプセル","寝具用中空断熱ポリエステル繊維","寝具用難燃ポリエステル繊維","寝具用モダクリル難燃繊維","寝具用難燃レーヨン繊維","寝具用防炎ガラス繊維織物","寝具用面ファスナー材","寝具用ポリアセタールファスナー材","寝具用ポリエステルファスナーテープ","マットレス用水性接着剤","マットレス用ホットメルト接着剤","マットレス用ポリウレタン接着剤","ベッド用樹脂製脚部材","ベッド用フェルト保護パッド","ベッド用ゴム滑り止め材"]})
        colorants.update({"寝具・ベッド用着色と仕上げ材":["寝具用反応染料着色綿生地","寝具用分散染料着色ポリエステル生地","寝具用酸性染料着色羊毛生地","寝具用顔料プリントバインダー","寝具用顔料プリントインク","寝具用蛍光増白仕上げ剤","寝具用シリコーン柔軟仕上げ剤","寝具用親水性仕上げ剤","寝具用帯電防止仕上げ剤","ベッドフレーム用粉体塗膜","ベッドフレーム用木材着色塗膜","ベッドフレーム用透明ウレタン塗膜"]})
        metals_and_materials.update({"筆記具・印刷用金属と無機材料":["ボールペン用炭化タングステン球","ボールペン用ステンレス鋼球","ボールペン用セラミック球","ボールペン用黄銅ペン先","ボールペン用ニッケルシルバー製ペン先","ボールペン用ステンレスペン先","筆記具用鋼製ばね","筆記具用アルミニウム軸材","筆記具用黄銅軸材","筆記具用ステンレスクリップ材","印刷用アルミニウム箔","製紙用カオリン填料","製紙用重質炭酸カルシウム","製紙用軽質炭酸カルシウム","製紙用タルク填料","製紙用二酸化チタン填料"]})
        plastics.update({"紙・パルプ・印刷基材":["針葉樹晒クラフトパルプ","広葉樹晒クラフトパルプ","未晒クラフトパルプ","機械パルプ","脱墨再生パルプ","コットンリンターパルプ","製紙用セルロース繊維","製紙用ヘミセルロース","上質紙","中質紙","更紙","新聞用紙","クラフト紙","晒クラフト紙","再生紙","アート紙","コート紙","マットコート紙","微塗工紙","キャストコート紙（ミラーコート紙）","グロスコート紙","インクジェット専用紙","インクジェット光沢写真用紙","RC写真用紙","感熱紙","ノーカーボン複写紙","グラシン紙","トレーシングペーパー","薄葉紙","白板紙","コート白ボール紙","高級白板紙","色上質紙","ケント紙","書籍用紙","段ボール原紙","耐水紙"],"トレーディングカード・厚紙と積層材":["トレーディングカード用高密度厚紙","トレーディングカード用両面塗工板紙","カード用黒色芯入り積層紙","カード用青色芯入り積層紙","カード用白色芯入り積層紙","カード用セルロース積層基材","カード用紙層間接着樹脂","カード用デンプン系層間接着剤","カード用光沢PETラミネートフィルム","カード用マットPPラミネートフィルム","カード用アルミ蒸着PETフィルム","カード用ホログラム転写フィルム","カード用透明保護ラミネート","カードスリーブ用透明PPフィルム","カードスリーブ用透明CPPフィルム","カードスリーブ用マットPPフィルム","カードローダー用硬質PVCシート","カードローダー用PETシート","カード保護ケース用透明アクリル板"],"シール・ラベル表面基材と離型材":["上質紙タック基材","アート紙タック基材","ミラーコート紙タック基材","クラフト紙タック基材","感熱ラベル用紙","耐水合成紙ラベル基材","透明PETラベル基材","白色PETラベル基材","銀色蒸着PETラベル基材","透明PPラベル基材","白色PPラベル基材","PEラベル基材","軟質PVCステッカー基材","透明PVCステッカー基材","ホログラムラベル基材","アルミ箔ラベル基材","耐候性ラベル用透明保護フィルム","グラシン離型紙","クレーコート離型紙","ポリエチレンラミネート離型紙","シリコーン処理離型紙","シリコーン離型PPフィルム","フッ素系離型フィルム"],"シール・テープ用粘着剤と配合材":["強粘着アクリル系ラベル粘着剤","再剥離型アクリル系ラベル粘着剤","弱粘着アクリル系ラベル粘着剤","冷蔵用ラベル粘着剤","耐熱ラベル粘着剤","耐水ラベル粘着剤","ゴム系ホットメルト粘着剤","アクリル系ホットメルト粘着剤","微球体アクリル粘着剤","再貼付可能ラベル粘着剤","ロジンエステル系粘着付与剤","水添ロジン系粘着付与剤","テルペンフェノール系粘着付与剤","脂肪族石油樹脂系粘着付与剤","水添石油樹脂系粘着付与剤","紙用シリコーン離型剤","UV硬化型シリコーン離型剤"],"筆記具・ペン軸・ペン芯・インク保持材":["油性マーカー用ポリプロピレン軸材","油性マーカー用ポリエチレンキャップ材","油性マーカー用ポリエステル繊維ペン芯","油性マーカー用アクリル繊維ペン芯","油性マーカー用多孔質樹脂ペン芯","マーカー用ポリエステル繊維インク吸蔵体","マーカー用ポリエチレン多孔質インク保持材","フェルトペン用繊維芯","ボールペン用ポリプロピレンインク管","ボールペン用ポリエチレンインク管","ボールペン用ポリカーボネート軸材","ボールペン用ABS軸材","ボールペン用アクリル透明軸材","ボールペン用POM機構部材","ボールペン用TPEグリップ","ボールペン用シリコーンゴムグリップ","ゲルインク用逆流防止グリース","筆記具用インク追従体"],"製紙・印刷用樹脂とバインダー":["製紙用酸化デンプン","製紙用カチオン化デンプン","製紙用表面サイズ剤","製紙用アルキルケテンダイマー（AKD）","製紙用アルケニル無水コハク酸（ASA）","製紙用ロジンサイズ剤","製紙用湿潤紙力増強樹脂","紙塗工用SBRラテックス","紙塗工用アクリルラテックス","紙塗工用ポリビニルアルコール","紙塗工用カゼインバインダー","印刷用ロジン変性フェノール樹脂","印刷用アルキド樹脂","印刷用ニトロセルロース樹脂","印刷用ポリアミド樹脂","印刷用ウレタン樹脂","印刷用UV硬化アクリレート樹脂"]})
        colorants.update({"印刷物・カード用インキと表面仕上げ":["枚葉オフセット印刷インキ","輪転オフセット印刷インキ","植物油系オフセットインキ","大豆油系オフセットインキ","UVオフセットインキ","LED-UV印刷インキ","水性フレキソインキ","溶剤系グラビアインキ","特色印刷インキ","印刷用透明メジウム","印刷用光沢ニス","印刷用マットニス","印刷用UV硬化光沢ニス","印刷用UV硬化マットニス","印刷用水性オーバープリントニス","印刷用油性オーバープリントニス","印刷用パール顔料インキ","印刷用メタリック顔料インキ","印刷用アルミニウムフレーク顔料","ホログラム箔用転写着色層","ホットスタンプ箔用着色層","箔押し用透明保護層","カード用透明表面保護ニス","カード用光沢表面塗工材"],"油性マーカー・ボールペン用インク成分":["アルコール系油性染料マーカーインク","アルコール系不透明ペイントマーカーインク","油性染料ボールペンインク","油性顔料ボールペンインク","低粘度油性ボールペンインク","水性顔料ボールペンインク","水性染料ボールペンインク","顔料系ゲルボールペンインク","染料系ゲルボールペンインク","消せるボールペン用感温変色インク","筆記用カーボンブラック分散体","筆記用酸化チタン白色顔料分散体","筆記用アルコール可溶性染料","筆記用溶剤可溶性染料","筆記用水溶性染料","筆記用アクリル系インクバインダー","筆記用ケトン樹脂系インクバインダー","筆記用ポリビニルブチラール系インクバインダー","筆記用エタノール系溶媒","筆記用イソプロパノール系溶媒","筆記用ベンジルアルコール系溶媒","筆記用フェノキシエタノール系溶媒","水性インク用グリセリン保湿剤","水性インク用プロピレングリコール保湿剤","ゲルインク用キサンタンガム増粘剤","ゲルインク用セルロース系増粘剤","インク用顔料分散剤","インク用界面活性剤","インク用消泡剤","インク用防腐剤"]})
        metals_and_materials.update({"自動車・車体とシャシー用金属":["自動車用冷延鋼板","自動車用高張力鋼板（ハイテン）","自動車用超高張力鋼板","自動車用デュアルフェーズ鋼（DP鋼）","自動車用TRIP鋼","自動車用複合組織鋼（CP鋼）","自動車用マルテンサイト鋼","自動車用ホットスタンプ鋼","自動車用焼付硬化鋼（BH鋼）","自動車用IF鋼","自動車用溶融亜鉛めっき鋼板","自動車用合金化溶融亜鉛めっき鋼板","自動車用電気亜鉛めっき鋼板","自動車用アルミニウム合金5000系板材","自動車用アルミニウム合金6000系板材","自動車用アルミニウム押出形材","自動車用アルミダイカスト構造材","自動車用マグネシウム合金鋳物","ホイール用鋳造アルミニウム合金","ホイール用鍛造アルミニウム合金","ホイール用鋼板","サスペンション用ばね鋼","スタビライザー用ばね鋼","自動車用軸受鋼","自動車用浸炭歯車鋼"],"自動車・エンジンと駆動・制動用材料":["エンジンブロック用ねずみ鋳鉄","エンジンブロック用コンパクテッドグラファイト鋳鉄","エンジン用アルミニウム合金鋳物","ピストン用アルミニウムケイ素合金","シリンダーライナー用鋳鉄","クランクシャフト用鍛造鋼","クランクシャフト用球状黒鉛鋳鉄","コンロッド用鍛造鋼","バルブ用耐熱鋼","バルブシート用焼結合金","ターボチャージャー用耐熱ニッケル合金","排気マニホールド用耐熱鋳鉄","排気管用フェライト系ステンレス鋼","排気管用オーステナイト系ステンレス鋼","ラジエーター用アルミニウムろう付けクラッド材","トランスミッション用アルミ合金鋳物","ブレーキディスク用片状黒鉛鋳鉄","ブレーキ用炭素繊維強化炭化ケイ素複合材","ブレーキパッド用非アスベスト有機摩擦材（NAO）","ブレーキパッド用低金属系摩擦材","ブレーキパッド用半金属系摩擦材","ブレーキパッド用セラミック系摩擦材","クラッチ用摩擦材","排気触媒用コージェライトハニカム","排気触媒用アルミナ担体","排気触媒用セリア・ジルコニア複合酸化物","排気触媒用白金","排気触媒用パラジウム","排気触媒用ロジウム","粒子捕集フィルター用炭化ケイ素多孔体"],"自動車・窓ガラスと電装・EV用材料":["自動車用合わせガラス","自動車用強化ガラス","自動車用熱線吸収ガラス","自動車用遮熱合わせガラス","自動車用赤外線反射ガラス","自動車用低鉄ガラス","自動車用銀系透明導電膜","自動車用リアガラス熱線導体","自動車用ミラーガラス","自動車用銀反射膜","車載モーター用無方向性電磁鋼板","車載モーター用ネオジム磁石","車載モーター用フェライト磁石","車載ワイヤーハーネス用軟銅撚線","車載ワイヤーハーネス用アルミニウム線","車載コネクター用錫めっき銅合金","車載インバーター用炭化ケイ素半導体","車載インバーター用シリコン半導体","EV電池用アルミニウム筐体材","EV電池用鋼製筐体材","EV電池用銅バスバー","EV電池用アルミニウムバスバー","鉛蓄電池用二酸化鉛","鉛蓄電池用海綿状鉛","鉛蓄電池用希硫酸","車載燃料電池用白金担持カーボン","車載燃料電池用炭素繊維ガス拡散層"],"自動車用作動油・冷却液と燃料名称":["自動車用ガソリン","自動車用軽油","自動車用LPG","自動車用エタノール混合燃料","自動車用エンジンオイル","鉱物油系エンジンオイル","合成油系エンジンオイル","ポリアルファオレフィン系潤滑油","エステル系潤滑油","自動車用ATF","自動車用CVTフルード","自動車用ギヤオイル","自動車用ブレーキフルード（グリコール系）","自動車用シリコーン系ブレーキフルード","自動車用エチレングリコール系冷却液","自動車用プロピレングリコール系冷却液","自動車用ウォッシャー液","自動車用尿素水（排気後処理用）","自動車用リチウム石けん系グリース","自動車用ウレア系グリース"]})
        plastics.update({"自動車・外装と機能性樹脂":["自動車バンパー用耐衝撃PP","自動車用TPO外装材","自動車用PP/EPDM複合樹脂","自動車用タルク充填PP","自動車用長繊維強化PP","自動車用PC/ABS外装材","自動車用ASA外装材","自動車用PMMA外装材","自動車用ガラス繊維強化PA6","自動車用ガラス繊維強化PA66","自動車用ガラス繊維強化PBT","自動車用PPS複合材","自動車用CFRP積層材","自動車用SMC成形材","自動車用BMC成形材","自動車用GMT複合材","自動車用ポリカーボネートヘッドランプレンズ","自動車用PMMAテールランプレンズ","自動車用HDPE燃料タンク材","自動車用多層燃料タンク樹脂","自動車用PA12配管材","自動車用POM摺動部材","自動車用PTFE摺動部材"],"自動車・タイヤとゴム部材":["タイヤ用天然ゴムコンパウンド","タイヤ用溶液重合SBR","タイヤ用乳化重合SBR","タイヤ用高シスBR","タイヤ用シリカ配合ゴム","タイヤ用カーボンブラック配合ゴム","タイヤ用ブチルゴムインナーライナー","タイヤ用ハロゲン化ブチルゴム","タイヤ用トレッドゴム","タイヤ用サイドウォールゴム","タイヤ用ビードゴム","タイヤ用ポリエステルコード","タイヤ用ナイロンコード","タイヤ用レーヨンコード","タイヤ用アラミドコード","タイヤ用黄銅めっき鋼コード","タイヤ用高炭素鋼ビードワイヤ","自動車用EPDMウェザーストリップ","自動車用発泡EPDMシール","自動車用NBR耐油ホース材","自動車用HNBRシール材","自動車用FKM耐油シール材","自動車用シリコーンゴムホース材","自動車用クロロプレンゴムブーツ材","自動車用防振天然ゴム","自動車用ウレタン弾性ブッシュ"],"自動車・内装と座席・安全装備素材":["自動車用PP内装トリム","自動車用ABS内装樹脂","自動車用PC/ABS内装樹脂","自動車用PVC内装表皮","自動車用TPO内装表皮","自動車用TPU内装表皮","自動車用ポリウレタン合成皮革","自動車用天然皮革","自動車用マイクロファイバー人工皮革","自動車用ポリエステルシート織地","自動車用ナイロンシート織地","自動車用シートクッションウレタンフォーム","自動車用高弾性ウレタンフォーム","自動車用発泡PP衝撃吸収材","自動車用発泡PE緩衝材","自動車用ポリエステルカーペット","自動車用ナイロンカーペット","自動車用再生繊維フェルト","自動車用ダッシュインシュレーター","自動車用ポリエステル吸音不織布","自動車用ルーフライニング基材","自動車用シートベルトポリエステル織帯","自動車用エアバッグナイロン66織布","自動車用エアバッグポリエステル織布","エアバッグ用シリコーン被覆織布","自動車用木目化粧フィルム"],"自動車・接着・気密・電池用樹脂":["自動車用構造エポキシ接着剤","自動車用構造ウレタン接着剤","自動車用ガラス接着ウレタンシーラント","自動車用ヘミング接着剤","自動車用PVCプラスチゾルシーラント","自動車用ブチル系シール材","自動車用制振アスファルトシート","自動車用粘弾性制振樹脂シート","自動車用PVB合わせガラス中間膜","自動車用EVAガラス中間膜","自動車用架橋ポリエチレン電線被覆材","自動車用耐熱PVC電線被覆材","自動車用PA66コネクター樹脂","自動車用PBTコネクター樹脂","EV電池用耐熱絶縁フィルム","EV電池用マイカ複合絶縁板","EV電池用エアロゲル断熱複合材","EV電池用熱伝導性シリコーンパッド","EV電池用熱伝導性接着剤","EV電池用難燃樹脂筐体材","燃料電池用フッ素系プロトン交換膜","燃料電池用イオノマー結着材"]})
        colorants.update({"自動車・車体塗装と防錆・装飾材":["自動車用リン酸亜鉛化成皮膜","自動車用ジルコニウム系化成皮膜","自動車用カチオン電着塗膜","自動車用エポキシ系防錆下塗り","自動車用中塗りサーフェーサー","自動車用水性ベースコート","自動車用溶剤系ベースコート","自動車用アクリルメラミン塗膜","自動車用二液ウレタンクリア塗膜","自動車用耐擦傷クリア塗膜","自動車用ソリッドカラー塗料","自動車用メタリック塗料","自動車用パールマイカ塗料","自動車用アルミフレーク顔料","自動車用干渉パール顔料","自動車用バンパープライマー","自動車用樹脂部品着色マスターバッチ","自動車用アンダーコート","自動車用防錆ワックス","自動車用耐チッピング塗膜","自動車用ホイール粉体塗装","自動車用無電解めっき装飾皮膜","自動車用真空蒸着装飾膜","自動車用ガラス黒色セラミック印刷","自動車用ヘッドランプ耐候ハードコート","自動車用ガラス撥水コーティング","自動車用ボディガラス系保護コーティング","自動車用PVCラッピングフィルム","自動車用TPU塗装保護フィルム（PPF）","自動車用窓ガラス着色フィルム"]})
        metals_and_materials.update({"冷蔵庫・冷凍庫用金属と無機材":["冷蔵庫用冷延鋼板","冷蔵庫用亜鉛めっき鋼板","冷蔵庫用塗装鋼板","冷蔵庫用ステンレス外装板","冷蔵庫用アルミニウム蒸発器","冷蔵庫用銅冷媒管","冷蔵庫用鋼製凝縮器管","冷蔵庫用強化ガラス棚材","冷蔵庫用真空断熱芯材（グラスウール）","冷蔵庫用真空断熱芯材（ヒュームドシリカ）","冷蔵庫用フェライト磁性粉","冷蔵庫用圧縮機鋳鉄部材"],"洗濯機・乾燥機・食洗機用金属":["洗濯槽用フェライト系ステンレス鋼","洗濯槽用オーステナイト系ステンレス鋼","洗濯機用亜鉛めっき鋼板","洗濯機用鋼製回転軸","洗濯機用アルミ合金ドラム支持材","洗濯機用鋳鉄カウンターウェイト","洗濯機用コンクリートカウンターウェイト","洗濯機用ばね鋼支持部材","ドラム式洗濯機用耐熱ガラス窓","衣類乾燥機用アルミニウム熱交換器","食器洗い機用ステンレス槽材","食器洗い機用鋼製ヒーター外管"],"調理家電・加熱器具用金属とセラミックス":["炊飯器用アルミニウム内釜材","炊飯器用ステンレス内釜材","炊飯器用鉄系内釜材","炊飯器用銅クラッド内釜材","炊飯器用ステンレス・アルミ積層内釜材","炊飯器用炭素系内釜材","炊飯器用陶磁器内釜材","電気ケトル用ステンレス容器材","電気ポット用真空二重ステンレス容器材","ホットプレート用アルミダイカスト加熱板","IH調理器用結晶化ガラストッププレート","調理家電用耐熱ホウケイ酸ガラス","電子レンジ用耐熱ガラス皿","電子レンジ用鋼製加熱庫材","電子レンジ用ステンレス加熱庫材","電子レンジ用マイカ絶縁板","電子レンジ扉用金属メッシュ","電子レンジ用フェライト部材","オーブン用ホーロー鋼板","オーブン用耐熱セラミックス","トースター用ステンレス反射板","電熱器用ニクロム線","電熱器用鉄クロムアルミニウム線","シーズヒーター用ステンレス外管","シーズヒーター用酸化マグネシウム絶縁材","石英管ヒーター用石英ガラス","PTCヒーター用チタン酸バリウム系セラミックス","遠赤外線ヒーター用セラミック基材","温度センサー用NTC酸化物セラミックス","温度ヒューズ用低融点合金"],"テレビ・音響・PC・記録機器用無機材":["テレビ用無アルカリガラス基板","テレビ用アルミニウム背面放熱板","テレビ用鋼製背面パネル","ブラウン管用前面ガラス","ブラウン管用鉛含有ファンネルガラス","プラズマテレビ用ガラス基板","液晶バックライト用ガラス管","スピーカー用フェライト磁石","スピーカー用ネオジム磁石","スピーカー用銅ボイスコイル","スピーカー用アルミニウム振動板","ヘッドホン用金属振動板","PC用銅製ヒートパイプ材","PC用アルミニウム放熱フィン","PC用鋼製筐体板材","PC用アルミニウム筐体材","HDD用アルミニウムディスク基板","HDD用ガラスディスク基板","HDD用コバルト系磁性薄膜","HDD用炭素系保護膜","光ディスク用アルミニウム反射層","光ディスク用銀合金反射層","光ディスク用相変化記録合金","プリンター用ステンレス精密部材"],"小型家電・モーター・センサー用金属":["掃除機用電磁鋼板","掃除機用銅巻線","掃除機用アルミニウムファン材","掃除機用ステンレス延長管材","扇風機用鋼製支柱材","扇風機用鋼線ガード材","ドライヤー用ニクロム発熱線","ドライヤー用マイカ支持板","電気アイロン用アルミニウム底板","電気アイロン用ステンレス底板","電気シェーバー用ステンレス刃材","電気シェーバー用ニッケル合金網刃材","ミキサー用ステンレス刃材","ミキサー用耐熱ガラス容器材","加湿器用圧電セラミックス","加湿器用ステンレス振動板","電気歯ブラシ用磁性鋼部材","家電用リレー銀合金接点","家電用銅端子材","家電用アルミ電解コンデンサー箔"]})
        plastics.update({"冷蔵庫・冷凍庫用樹脂と断熱材":["冷蔵庫用HIPS内箱材","冷蔵庫用ABS内箱材","冷蔵庫用PP収納ケース材","冷蔵庫用GPPS透明棚部材","冷蔵庫用AS透明収納ケース材","冷蔵庫用ポリカーボネート透明棚材","冷蔵庫用硬質ウレタン発泡断熱材","冷蔵庫用真空断熱外装ガスバリアフィルム","冷蔵庫用軟質PVCドアパッキン","冷蔵庫用TPEドアパッキン","冷蔵庫用磁性粉充填樹脂ガスケット","冷蔵庫用ポリエチレン製氷皿材","冷蔵庫用シリコーン製氷皿材","冷蔵庫用発泡ポリエチレン結露防止材","冷蔵庫用樹脂製断熱仕切り材"],"洗濯機・乾燥機・食洗機用樹脂とゴム":["洗濯機用PP外槽材","洗濯機用ガラス繊維強化PP外槽材","洗濯機用ABS操作パネル材","洗濯機用ポリカーボネート蓋材","洗濯機用PPパルセーター材","洗濯機用POM摺動部材","洗濯機用EPDMドアベローズ","洗濯機用EPDM給排水ホース材","洗濯機用軟質PVC排水ホース材","洗濯機用NBR防水シール材","洗濯機用防振エラストマー","洗濯機用ポリエステル糸くずフィルター","洗濯機用ナイロンろ過網","衣類乾燥機用耐熱PBT部材","衣類乾燥機用耐熱シリコーンシール","食器洗い機用耐熱PP槽材","食器洗い機用ガラス繊維強化樹脂部材","食器洗い機用ナイロン被覆ラック材","食器洗い機用EPDMシール材"],"調理家電・電熱器具用樹脂と絶縁材":["炊飯器用耐熱PP筐体材","炊飯器用ABS外装材","炊飯器用PPS蒸気経路材","炊飯器用シリコーン内蓋パッキン","炊飯器用耐熱樹脂蒸気弁材","電気ポット用耐熱PP容器部材","電気ケトル用耐熱PP筐体材","電気ケトル用フェノール樹脂底部材","電気ケトル用シリコーンシール","電子レンジ用耐熱PBT部材","電子レンジ用耐熱PPS部材","電子レンジ用ポリカーボネート操作パネル","電子レンジ用樹脂製回転皿支持材","オーブン用シリコーン耐熱パッキン","オーブン用ガラス繊維断熱材","ホットプレート用フェノール樹脂取手材","ホットプレート用耐熱PA取手材","IH調理器用難燃樹脂筐体材","IH調理器用樹脂絶縁シート","トースター用フェノール樹脂部材","ミキサー用コポリエステル容器材","ミキサー用ポリカーボネート容器材","ミキサー用シリコーンガスケット","電気圧力鍋用シリコーンパッキン","コーヒーメーカー用耐熱PP部材","コーヒーメーカー用シリコーン水路材","電気アイロン用耐熱樹脂筐体材"],"テレビ・オーディオ・パソコン用樹脂と光学材":["テレビ用難燃HIPS筐体材","テレビ用難燃ABS筐体材","テレビ用難燃PC/ABS筐体材","テレビ用光学PMMA導光板","テレビ用光拡散ポリスチレン板","テレビ用光拡散PET膜","テレビ用反射PET膜","テレビ用プリズム光学膜","テレビ用PVA偏光膜","テレビ用液晶配向膜","テレビ用光学透明接着剤","テレビ用難燃樹脂基板支持材","スピーカー用紙パルプ振動板","スピーカー用PP振動板","スピーカー用織布振動板","スピーカー用ウレタンエッジ材","スピーカー用ゴムエッジ材","スピーカー用フェノール樹脂コイルボビン","ヘッドホン用人工皮革イヤーパッド","ヘッドホン用低反発フォームイヤーパッド","PC用難燃PC/ABS筐体材","PC用難燃樹脂コネクター材","PC用熱伝導性グリース","PC用樹脂製冷却ファン材","キーボード用ABSキートップ","キーボード用PBTキートップ","キーボード用シリコーンラバードーム","マウス用ABS筐体材","マウス用PTFE滑走パッド","CD・DVD用光学ポリカーボネート基板","光ディスク用UV硬化保護樹脂","プリンター用耐熱POM歯車材","プリンター用EPDM給紙ローラー","プリンター用ウレタン搬送ローラー","レーザープリンター用フッ素樹脂定着フィルム"],"掃除機・空気清浄機・生活家電用樹脂":["掃除機用耐衝撃ABS筐体材","掃除機用PP集じんケース材","掃除機用ポリカーボネート透明ダスト容器","掃除機用ポリエチレン蛇腹ホース材","掃除機用軟質PVCホース材","掃除機用ナイロンブラシ毛","掃除機用ポリプロピレンブラシ毛","掃除機用セルロース紙パックろ材","掃除機用合成繊維紙パックろ材","掃除機用不織布集じんフィルター","掃除機用ウレタンプレフィルター","掃除機用EPDM気密パッキン","掃除機用TPE車輪材","扇風機用PP羽根材","扇風機用AS透明羽根材","扇風機用ABS筐体材","空気清浄機用PPプリーツろ材","空気清浄機用PETろ材","空気清浄機用活性炭ハニカム担体","加湿器用セルロース気化フィルター","加湿器用PET気化フィルター","加湿器用PP水タンク材","除湿機用樹脂製水タンク材","除湿機用ゼオライト担持ハニカム材","ドライヤー用耐熱PA筐体材","ドライヤー用耐熱PBT筐体材","ドライヤー用ガラス繊維強化樹脂ノズル材","電気シェーバー用TPEグリップ材","電気歯ブラシ用PBTブラシ毛","電気歯ブラシ用ナイロンブラシ毛","電気歯ブラシ用ABS筐体材","美容家電用シリコーン接触部材"],"家電共通・電装と耐熱絶縁材料":["家電用難燃エポキシ基板樹脂","家電用ポリエステル絶縁フィルム","家電用ポリイミド耐熱絶縁膜","家電用ポリアミド巻線ボビン","家電用PBTリレー筐体材","家電用難燃PBT端子台","家電用難燃PA66端子台","家電用シリコーン耐熱電線被覆材","家電用ガラス繊維スリーブ","家電用エポキシ封止材","家電用シリコーン放熱シート","家電用樹脂製防振ブッシュ","家電用アクリル系両面接着テープ","家電用シリコーン防水パッキン"]})
        colorants.update({"家電外装・調理面の表面加工と塗料":["家電用白色粉体塗装","家電用ポリエステル焼付塗膜","家電用アクリル焼付塗膜","家電用白色樹脂マスターバッチ","家電用抗菌樹脂マスターバッチ","家電用ステンレス調装飾フィルム","家電用木目調装飾フィルム","家電用ヘアライン調装飾フィルム","家電用真空蒸着装飾膜","家電用操作パネル印刷インク","家電用耐擦傷透明塗膜","冷蔵庫用防汚性表面塗膜","洗濯機用耐水性外装塗膜","炊飯器内釜用PTFE系フッ素樹脂塗膜","炊飯器内釜用PFA系塗膜","調理家電用セラミック系非粘着塗膜","ホットプレート用フッ素樹脂塗膜","電気アイロン用フッ素樹脂底面塗膜","電気アイロン用セラミック底面塗膜","オーブン用ガラス質ホーロー皮膜","調理家電用遠赤外線セラミック塗膜","電子レンジ用耐熱庫内塗膜","テレビ画面用反射防止皮膜","テレビ画面用防眩ハードコート","光ディスク用記録色素層","プリンター用ポリエステル系トナーバインダー","プリンター用スチレンアクリル系トナーバインダー","プリンター用トナー離型ワックス"]})
        hazards.update({"ノミ類・種別追加":["Cediopsylla simplex","Ceratophyllus gallinae","Ctenophthalmus pseudargyrtes","Echidnophaga gallinacea","Hoplopsyllus anomalus","Leptopsylla segnis","Nosopsyllus fasciatus","Oropsylla montana","Tunga penetrans","Spilopsyllus cuniculi","Archaeopsylla erinacei","Archaeopsylla gliris","Chaetopsylla mikado","Paraceras melis","Monopsyllus argus","Stenoponia montana","Palaeopsylla nippon","Ctenophthalmus congener","Rhadinopsylla attenuata","Neopsylla japonica","Ceratophyllus farreni","Neopsylla specialis","Frontopsylla setigera","Ischnopsyllus obscurus","Ischnopsyllus dictena","Megabothris rhipisoides","Ceratophyllus olsufjevi","Nycteridopsylla sakagutii","Myodopsylla trisellis","Pulex simulans","Xenopsylla brasiliensis","Xenopsylla astia","Tunga trimamillata"],"シラミ・吸血性種別追加":["Haematopinus eurysternus","Haematopinus quadripertusus","Haematopinus tuberculatus","Haematopinus asini","Haematopinus suis","Haematopinus oliveri","Linognathus vituli","Linognathus ovillus","Linognathus pedalis","Linognathus africanus","Linognathus stenopsis","Linognathus setosus","Solenopotes capillatus","Haemodipsus ventricosus","Polyplax serrata","Polyplax spinulosa","Hoplopleura captiosa","Hoplopleura pacifica"],"シラミ・ハジラミ類種別追加":["Bovicola bovis","Bovicola ovis","Bovicola caprae","Bovicola limbatus","Bovicola crassipes","Bovicola equi","Trichodectes canis","Felicola subrostratus","Heterodoxus spiniger","Gyropus ovalis","Gliricola porcelli","Columbicola columbae","Menacanthus stramineus","Bonomiella columbae","Ciconiphilus pectiniventris","Colpocephalum turbinatum","Hohorstiella lata","Holomenopon cairinae","Holomenopon leucoxanthum","Menacanthus cornutus","Menacanthus pallidulus","Menopon gallinae","Trinoton anserinum","Trinoton querquedulae","Myrsidea cucullaris","Myrsidea elegans","Craspedorrhynchus spathulatus","Trimenopon hispidum"],"トコジラミ科・種別追加":["Cimex adjunctus","Cimex antennatus","Cimex brevis","Cimex burmanus","Cimex cavernicola","Cimex columbarius","Cimex dissimilis","Cimex emarginatus","Cimex flavifuscus","Cimex himalayanus","Cimex incrassatus","Cimex insuetus","Cimex japonicus","Cimex latipennis","Cimex limai","Cimex pilosellus","Cimex pipistrelli","Cimex pulveratus","Cimex vicarius","Cimex hirundinis","Leptocimex boueti","Haematosiphon inodorus"],"ダニ類・マダニ科追加":["Haemaphysalis concinna","Haemaphysalis cornigera","Haemaphysalis formosensis","Haemaphysalis japonica","Haemaphysalis hystricis","Haemaphysalis kitaokai","Haemaphysalis megaspinosa","Haemaphysalis yeni","Ixodes monospinosus","Ixodes nipponensis","Ixodes pavlovskyi","Ixodes tanuki","Ixodes turdus","Dermacentor taiwanensis","Ixodes ricinus","Ixodes scapularis","Ixodes pacificus","Ixodes holocyclus","Ixodes hexagonus","Ixodes uriae","Dermacentor variabilis","Dermacentor andersoni","Dermacentor reticulatus","Dermacentor marginatus","Amblyomma americanum","Amblyomma maculatum","Amblyomma variegatum","Amblyomma hebraeum","Amblyomma sculptum","Amblyomma aureolatum","Hyalomma marginatum","Hyalomma anatolicum","Hyalomma dromedarii","Rhipicephalus appendiculatus","Rhipicephalus microplus","Rhipicephalus annulatus","Rhipicephalus evertsi"],"ダニ類・ヒメダニ科追加":["Argas persicus","Argas reflexus","Argas japonicus","Argas vespertilionis","Ornithodoros moubata","Ornithodoros hermsi","Ornithodoros turicata","Ornithodoros sonrai","Ornithodoros savignyi","Ornithodoros tholozani","Ornithodoros erraticus","Otobius megnini"],"ダニ類・室内と貯蔵食品関連種別追加":["Dermatophagoides microceras","Dermatophagoides siboney","Dermatophagoides evansi","Dermatophagoides neotropicalis","Hirstia chelidonis","Hirstia domicola","Sturnophagoides bakeri","Malayoglyphus intermedius","Malayoglyphus carmelitus","Euroglyphus maynei","Gymnoglyphus longior","Hughesiella africana","Acarus siro","Glycyphagus domesticus","Lepidoglyphus destructor","Chortoglyphus arcuatus","Blomia tropicalis","Blomia kulagini","Suidasia medanensis","Suidasia pontifica","Glycycometus malaysiensis","Aleuroglyphus ovatus","Thyreophagus entomophagus","Cheyletus fortis","Cheyletus tenuipilis","Cheyletus eruditus","Cheyletus malaccensis","Androlaelaps casalis","Tyrophagus longior","Tyrophagus similis"],"ダニ類・寄生性とツツガムシ類追加":["Demodex folliculorum","Demodex brevis","Demodex canis","Demodex cati","Demodex gatoi","Otodectes cynotis","Notoedres cati","Psoroptes ovis","Chorioptes bovis","Cheyletiella yasguri","Cheyletiella blakei","Cheyletiella parasitivorax","Knemidocoptes mutans","Knemidocoptes pilae","Ornithonyssus bacoti","Pneumonyssoides caninum","Trixacarus caviae","Leptotrombidium akamushi","Leptotrombidium pallidum","Leptotrombidium scutellare","Leptotrombidium deliense","Leptotrombidium intermedium","Leptotrombidium fuji","Leptotrombidium kitasatoi","Neotrombicula autumnalis","Eutrombicula alfreddugesi"],"ヌカカ科・Culicoides属種別追加":["Culicoides amamiensis","ニワトリヌカカ（Culicoides arakawae）","Culicoides aterinervis","Culicoides balius","Culicoides brevipalpis","Culicoides charadraeus","Culicoides dendrophilus","Culicoides jacobsoni","Culicoides japonicus","Culicoides kibunensis","Culicoides matsuzawai","Culicoides megaforticeps","Culicoides nagahanai","ニッポンヌカカ（Culicoides nipponensis）","Culicoides obsoletus","Culicoides okinawensis","Culicoides okumensis","Culicoides pampangensis","Culicoides paucidentatus","Culicoides schultzei","Culicoides sigaensis","Culicoides suzukii","Culicoides wakuensis","Culicoides cylindratus","Culicoides homotomus","Culicoides lungchiensis","Culicoides maculatus","Culicoides ohmorii","ウシヌカカ（Culicoides oxystoma）","ホシヌカカ（Culicoides punctatus）","Culicoides sumatrae","Culicoides morisitai","Culicoides pictimargo","Culicoides sinanoensis","Culicoides tainanus","Culicoides asiana","Culicoides palawanensis","Culicoides imicola","Culicoides sonorensis","Culicoides variipennis","Culicoides impunctatus","Culicoides pulicaris","Culicoides dewulfi","Culicoides chiopterus","Culicoides scoticus","Culicoides nubeculosus","Culicoides furens","Culicoides hollensis","Culicoides paraensis","Culicoides insignis","Culicoides brevitarsis","Culicoides wadai","Culicoides actoni","Culicoides peregrinus"]})
        hazards.update({"ノミ類・学名補完２":["Xenopsylla acomydis","Xenopsylla conformis","Xenopsylla cunicularis","Xenopsylla gratiosa","Xenopsylla guancha","Xenopsylla magdalinae","Xenopsylla ramensis","Xenopsylla vexabilis","Xenopsylla culsancei","Ctenophthalmus agyrtes","Ctenophthalmus andorrensis","Ctenophthalmus apertus","Ctenophthalmus assimilis","Ctenophthalmus baeticus","Ctenophthalmus breviprojiciens","Ctenophthalmus caballeroi","Ctenophthalmus calceatus","Ctenophthalmus congeneroides","Ctenophthalmus cryptotis","Ctenophthalmus dolichus","Ctenophthalmus formosanus","Ctenophthalmus nobilis","Ctenophthalmus obtusus","Ctenophthalmus quadratus","Ctenophthalmus rettigi","Ctenophthalmus sanborni","Ctenophthalmus tecpin","Ctenophthalmus uncinatus","Ctenophthalmus yunnanus","Ctenophthalmus allousei","Ctenophthalmus bisoctodentatus","Hectopsylla knighti","Hectopsylla psittaci","Hectopsylla pulex","Orchopeas caedens","Orchopeas leucopus","Orchopeas howardi","Oropsylla arctomys","Oropsylla hirsuta","Pulex echidnophagoides","Pulex porcinus","Pulex sinoculus","Hystrichopsylla dippiei","Hystrichopsylla schefferi","Hystrichopsylla talpae","Ctenocephalides orientis","Echidnophaga ambulans","Dolichopsyllus stylosus","Epitedia wenmanni","Glaciopsyllus antarcticus"],"シラミ・Polyplax属学名補完":["Polyplax abyssinica","Polyplax acomydis","Polyplax alaskensis","Polyplax antennata","Polyplax arvicanthis","Polyplax asiatica","Polyplax auricularis","Polyplax biseriata","Polyplax blanfordi","Polyplax borealis","Polyplax brachyrrhyncha","Polyplax brachyuromyis","Polyplax bullimae","Polyplax bureschi","Polyplax calomysci","Polyplax caluri","Polyplax cannomydis","Polyplax chinensis","Polyplax cummingsi","Polyplax cutchicus","Polyplax dacnomydis","Polyplax dentaticornis","Polyplax deomydis","Polyplax dolichura","Polyplax ellobii","Polyplax eropepli","Polyplax expressa","Polyplax gerbilli","Polyplax gracilis","Polyplax grammomydis","Polyplax guatemalensis","Polyplax hannswrangeli","Polyplax hoogstraali","Polyplax hopkinsi","Polyplax humae","Polyplax hurrianicus","Polyplax indica","Polyplax insulsa","Polyplax jonesi","Polyplax kaiseri","Polyplax kondana","Polyplax longus","Polyplax melasmothrixi","Polyplax meridionalis","Polyplax miacantha","Polyplax myotomydis","Polyplax nesomydis","Polyplax opimi","Polyplax otomydis","Polyplax oxyrrhyncha","Polyplax paradoxa","Polyplax parataterae","Polyplax phloeomydis","Polyplax phthisica","Polyplax plesia","Polyplax praecisa","Polyplax praomydis","Polyplax pricei","Polyplax qiuae","Polyplax reclinata","Polyplax rhizomydis","Polyplax roseinnesi","Polyplax sindensis","Polyplax smallwoodae","Polyplax solivaga","Polyplax spinigera","Polyplax steatomydis","Polyplax stephensi","Polyplax subtaterae","Polyplax tarsomydis","Polyplax taterae","Polyplax thamnomydis","Polyplax vacillata","Polyplax vicina","Polyplax visenda","Polyplax wallacei","Polyplax waterstoni","Polyplax werneri"],"シラミ・Hoplopleura属とその他の学名補完":["Hoplopleura acanthopus","Hoplopleura aethomydis","Hoplopleura affinis","Hoplopleura arboricola","Hoplopleura arizonensis","Hoplopleura biseriata","Hoplopleura capensis","Hoplopleura confuciana","Hoplopleura dissicula","Hoplopleura emphereia","Hoplopleura enormis","Hoplopleura erratica","Hoplopleura ferrisi","Hoplopleura hesperomydis","Hoplopleura hirsuta","Hoplopleura intermedia","Hoplopleura mendezi","Hoplopleura mulleri","Hoplopleura musseri","Hoplopleura oenomydis","Hoplopleura onychomydis","Hoplopleura oryzomydis","Hoplopleura pectinata","Hoplopleura reithrodontomyis","Hoplopleura rukenyae","Hoplopleura sciuricola","Hoplopleura sicata","Hoplopleura trispinosa","Hoplopleura akanezumi","Hoplopleura kitti","Haematopinus apri","Pediculus schaeffi","Pedicinus obtusus","Pedicinus badii","Haematomyzus elephantis"],"トコジラミ科・近縁種学名補完":["Cimex usingeri","Propicimex tucmatiani","Latrocimex spectans","Bucimex chilensis","Stricticimex parvus"],"ダニ類・マダニとヒメダニ学名補完２":["Amblyomma arawakan","Amblyomma formosanum","Amblyomma pakhtunensis","Dermacentor pseudotamokensis","Haemaphysalis eleonorae","Haemaphysalis mariae","Haemaphysalis vasilisae","Haemaphysalis pospelovashtromae","Haemaphysalis kopetdaghica","Haemaphysalis tibetensis","Haemaphysalis moschisuga","Haemaphysalis aponommoides","Ixodes abramovin","Ixodes algericus","Ixodes ampullaceus","Ixodes colboi","Ixodes hyracis","Ixodes lanigeri","Ixodes paragibbosus","Ixodes tatei","Ixodes zacateco","Ixodes alluaudi","Ixodes aulacodi","Ixodes bakeri","Ixodes bedfordi","Ixodes catherinei","Ixodes cavipalpus","Ixodes corwini","Ixodes drakensbergensis","Ixodes elongatus","Ixodes fynbosensis","Ixodes myotomys","Ixodes neitzi","Ixodes pilosus","Ixodes procaviae","Ixodes rhabdomysae","Ixodes rubicundus","Ixodes simplex","Ixodes spinae","Ixodes theilerae","Ixodes transvaalensis","Ixodes ugandanus","Ixodes vespertilionis","Alectorobius cerradoensis","Alectorobius montensis","Alectorobius octodontus","Alectorobius tabajara","Ornithodoros huajianensis","Ornithodoros daga","Ornithodoros improvisus","Ornithodoros pakistanensis","Nuttalliella namaqua"],"ヌカカ・Culicoides属学名補完 A-C":["Culicoides abchazicus","Culicoides acanthostomus","Culicoides accraensis","Culicoides achkamalicus","Culicoides achrayi","Culicoides acotylus","Culicoides adamskii","Culicoides adersi","Culicoides africanus","Culicoides agas","Culicoides aitkeni","Culicoides alachua","Culicoides alahialinus","Culicoides alaskensis","Culicoides alatavicus","Culicoides alazanicus","Culicoides albibasis","Culicoides albicans","Culicoides albifascia","Culicoides albipennis","Culicoides albomacula","Culicoides albomotatus","Culicoides albopunctatus","Culicoides albosparsus","Culicoides albovenosus","Culicoides alexanderi","Culicoides alexandrae","Culicoides algecirensis","Culicoides algeriensis","Culicoides alishenensis","Culicoides allantothecus","Culicoides almeidae","Culicoides almirantei","Culicoides alpicola","Culicoides altaicus","Culicoides alticola","Culicoides alvarezi","Culicoides amaniensis","Culicoides amazonicus","Culicoides ameliae","Culicoides amossovae","Culicoides anadyriensis","Culicoides analis","Culicoides andicola","Culicoides andinus","Culicoides andrewsi","Culicoides angkaensis","Culicoides angolensis","Culicoides beaveri","Culicoides beckae","Culicoides bedfordi","Culicoides begueti","Culicoides bernardae","Culicoides beybienkoi","Culicoides biarcuatus","Culicoides bickleyi","Culicoides biestroi","Culicoides bifasciatus","Culicoides bigeminus","Culicoides biguttatus","Culicoides bilobatus","Culicoides bimaculatus","Culicoides birabeni","Culicoides biscapus","Culicoides bisignatus","Culicoides bisolis","Culicoides blantoni","Culicoides bodemensis","Culicoides bodemheimeri","Culicoides bolitinos","Culicoides boliviensis","Culicoides boophagus","Culicoides boormani","Culicoides borinqueni","Culicoides bottimeri","Culicoides bougainvillae","Culicoides boydi","Culicoides boyi","Culicoides brasilianus","Culicoides bredini","Culicoides brevifrontis","Culicoides bricenoi","Culicoides brinchangensis","Culicoides bromophilus","Culicoides brookmani","Culicoides brosseti","Culicoides brownei","Culicoides brucei","Culicoides brunnicans","Culicoides bubalus","Culicoides buettikeri","Culicoides buhetoensis","Culicoides bulbostylus","Culicoides bundyensis","Culicoides bunrooensis","Culicoides burylovi","Culicoides butleri","Culicoides bwambanus","Culicoides bychowskyi","Culicoides byersi","Culicoides cacticola","Culicoides calcaratus","Culicoides caldasi","Culicoides calexicanus","Culicoides californiensis","Culicoides caliginosus","Culicoides calloti","Culicoides cambodiensis","Culicoides cameronensis","Culicoides cameroni","Culicoides camicasi","Culicoides camposi","Culicoides canadensis","Culicoides cancer","Culicoides cancrisocius","Culicoides capillosus","Culicoides capricorniae","Culicoides caprilesi","Culicoides caridei","Culicoides carpenteri","Culicoides carpophilus","Culicoides carsiomelas","Culicoides castillae","Culicoides cataneii","Culicoides catharinae"],"ヌカカ・Culicoides属学名補完 D-E":["Culicoides daedaloides","Culicoides daedalus","Culicoides dalessandroi","Culicoides damnosus","Culicoides dampfi","Culicoides darlingtonae","Culicoides dasyophus","Culicoides dasyops","Culicoides davidi","Culicoides daviesi","Culicoides davisi","Culicoides deanei","Culicoides debilipalpis","Culicoides decor","Culicoides definitus","Culicoides defoliarti","Culicoides dekeyseri","Culicoides delfinadoae","Culicoides delta","Culicoides dendriticus","Culicoides denisae","Culicoides denisoni","Culicoides denningi","Culicoides dentatus","Culicoides denticulatus","Culicoides dentiformis","Culicoides derisor","Culicoides desertorum","Culicoides desytoculus","Culicoides diabolicus","Culicoides diamouanganai","Culicoides dicrourus","Culicoides diffusus","Culicoides digitalis","Culicoides dikhros","Culicoides diplus","Culicoides discrepans","Culicoides dispar","Culicoides dispersus","Culicoides distinctipennis","Culicoides distinctus","Culicoides diversus","Culicoides divisus","Culicoides doeringae","Culicoides dominicanus","Culicoides donajil","Culicoides downesi","Culicoides duartei","Culicoides dubiosum","Culicoides dubitatus","Culicoides dubius","Culicoides duddingstoni","Culicoides dukinensis","Culicoides dumdumi","Culicoides dungunensis","Culicoides dunhuaensis","Culicoides dunni","Culicoides duodenarius","Culicoides dureti","Culicoides dutoiti","Culicoides dycei","Culicoides dzhafarovi","Culicoides eadsi","Culicoides edeni","Culicoides efferus","Culicoides effusus","Culicoides elbeli","Culicoides eldridgei","Culicoides elemae","Culicoides elizabethae","Culicoides elongatus","Culicoides elutus","Culicoides enderleini","Culicoides engubandei","Culicoides equatoriensis","Culicoides erairai","Culicoides erikae","Culicoides eriodendroni","Culicoides esakii"],"ヌカカ・Culicoides属学名補完 H-Z":["Culicoides haematopotus","Culicoides hainanensis","Culicoides haitiensis","Culicoides halonostictus","Culicoides halophilus","Culicoides hamiensis","Culicoides hanae","Culicoides haranti","Culicoides hasegawai","Culicoides hawsi","Culicoides hayakawai","Culicoides hayesi","Culicoides hegneri","Culicoides heliconiae","Culicoides heliophilus","Culicoides helveticus","Culicoides hengduanshanensis","Culicoides henryi","Culicoides herero","Culicoides hermani","Culicoides heteroclitus","Culicoides hewitti","Culicoides hieroglyphicus","Culicoides hildae","Culicoides himalayae","Culicoides hinmani","Culicoides hinnoi","Culicoides hirstus","Culicoides hirsutus","Culicoides hirtipennis","Culicoides hirtulus","Culicoides histrio","Culicoides hitchcocki","Culicoides hoffmani","Culicoides hoffmanioides","Culicoides hoguei","Culicoides hokkaidoensis","Culicoides holcus","Culicoides hollandiensis","Culicoides homochorus","Culicoides hondurensis","Culicoides hornsbyensis","Culicoides hortensis","Culicoides horticola","Culicoides huambensis","Culicoides huayingensis","Culicoides huberti","Culicoides huffi","Culicoides hui","Culicoides hulinensis","Culicoides humeralis","Culicoides husseyi","Culicoides hyalinus","Culicoides hylas","Culicoides hypsipyles","Culicoides ibericus","Culicoides ibriensis","Culicoides ichesi","Culicoides ignacioi","Culicoides iliensis","Culicoides imitador","Culicoides immaculatus","Culicoides imperceptus","Culicoides impusilloides","Culicoides indecorus","Culicoides indianus","Culicoides inexploratus","Culicoides inflatipalpalis","Culicoides infulatus","Culicoides ingignipennis","Culicoides innoxius","Culicoides yoosti","Culicoides yoshimurai","Culicoides youngi","Culicoides yuchihensis","Culicoides yukonensis","Culicoides yunanensis","Culicoides zhogolevi","Culicoides zikaensis","Culicoides zuluensis","Culicoides zumbadoi"]})
        catalogs=[water, water, water, metals_and_materials, plastics, colorants, food, plants, {**human, **{"動物｜"+k:v for k,v in animals.items()}}, hazards]
        prior=old.get('material_groups',[])
        if old.get('model') in ('g1_g10_water','g1_g6_water'):
            prior=prior[:6]
        elif old.get("model") == "g1_g7_food":
            prior=prior[:7]
        elif old.get('model') in ('g1_g10_life','g1_g9_life'):
            prior=prior[:9]
        if old.get('model') not in ('g1_g10_water','g1_g6_water','g1_g7_food','g1_g10_life','g1_g9_life','g1_g10_hazards'):
            if old.get('model') not in ('g5_g7','g5_g8'):
                prior=prior[4:8]
            # Only old G5 describes water; retain its settings at G5.
            previous_water=prior[0] if prior else {}
            prior=[{} for _ in MATERIAL_GROUP_LABELS]
            prior[4]=previous_water
        for i,catalog in enumerate(catalogs):
            names=[n for items in catalog.values() for n in items]
            mapping={n:f for f,items in catalog.items() for n in items}
            prev=prior[i] if i<len(prior) else {}
            aliases={}
            catalog=dict.fromkeys(mapping.values())
            rates=prev.get('common_rates',{'transmission':'100','absorption':'0','reflection':'0'})
            known=set(prev.get('folders',prev.get('folder_map',{}).values()))
            closed=(set(prev.get('closed_folders',catalog)) | (set(catalog)-known)) & set(catalog)
            saved.append(dict(enabled=bool(prev.get('enabled',True)),materials=names,
                              folder_map=mapping,closed_folders=sorted(closed),
                              common_rates=rates,merge_aliases=aliases,
                              wave_details=prev.get('wave_details',{})))
        self.material_group_states=saved
        self.body_settings={'model':'g1_g10_hazards','material_groups':saved}
        self.material_panels=[]
        panes = ttk.Panedwindow(parent, orient='vertical')
        panes.pack(fill='both', expand=True)
        settings = ttk.LabelFrame(panes, text='空間伝搬・波の詳細設定', padding=3)
        panes.add(settings, weight=3)
        view = tk.Canvas(settings, height=335, highlightthickness=0, background=self.cget('background'))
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
        panes.insert(0, materials, weight=2)
        self.material_search = tk.StringVar()
        self.material_search.trace_add('write', self.material_search_changed)
        grid = ttk.Notebook(materials)
        grid.pack(fill='both', expand=True)
        detail_tabs=ttk.Notebook(forms)
        detail_tabs.pack(fill='both', expand=True)
        for i, label in enumerate(MATERIAL_GROUP_LABELS):
            box = ttk.Frame(grid, padding=3)
            grid.add(box, text=f'G{i+1}')
            panel = MaterialGroupPanel(box, self, i, saved[i])
            self.material_panels.append(panel)
            panel.pack(fill='both', expand=True)
            controls = ttk.Frame(detail_tabs, padding=3)
            detail_tabs.add(controls, text=f'G{i+1}')
            panel.build_propagation_controls(controls)
        def select_peer(source, peer):
            index=source.index(source.select())
            if peer.index(peer.select()) != index:
                peer.select(index)
        grid.bind('<<NotebookTabChanged>>', lambda event: select_peer(grid, detail_tabs))
        detail_tabs.bind('<<NotebookTabChanged>>', lambda event: select_peer(detail_tabs, grid))

    def build_sky(self,parent):
        ttk.Label(parent,text='電離層と地表の多跳伝搬（仮想）').pack(anchor='w')
        ttk.Label(parent,text='球形地球と単一の仮想反射層による短波の試算。登録帯域・物質設定とは独立しています。',wraplength=720).pack(anchor='w')
        form=ttk.Frame(parent)
        form.pack(fill='x',pady=5)
        entries={}
        message=tk.StringVar()
        for i,(key,label,default,lo,hi) in enumerate(SKY_FIELDS):
            row,col=divmod(i,2)
            ttk.Label(form,text=label).grid(row=row,column=2*col,sticky='w',pady=2)
            entries[key]=tk.StringVar()
            editor=ttk.Frame(form)
            editor.grid(row=row,column=2*col+1,padx=3)
            add_adjust_buttons(editor, lambda d,k=key,v=default,bounds=(lo,hi): step_wave_value(entries[k],k,v,d,bounds))
            ttk.Entry(editor,width=7,textvariable=entries[key]).pack(side='left')
        canvas=tk.Canvas(parent,height=95,bg='#eff6fc',highlightthickness=0)
        canvas.pack(fill='x')
        summary=tk.StringVar()
        ttk.Label(parent,textvariable=summary,wraplength=735,foreground='#075d66').pack(anchor='w',pady=3)
        ttk.Label(parent,text='地表距離は経路に沿った累計。損失は全経路の自由空間損失と各回の指定損失の合計です。実際の受信可否は予測できません。',wraplength=740).pack(anchor='w')
        table=ttk.Treeview(parent,columns=('n','ground','path','loss'),show='headings',height=8)
        for key,title in zip(table['columns'],('ホップ','累計地表距離 (km)','累計経路長 (km)','累計損失 (dB)')):
            table.heading(key,text=title)
            table.column(key,width=130,anchor='center')
        bar=ttk.Scrollbar(parent,command=table.yview)
        table.configure(yscrollcommand=bar.set)
        bar.pack(side='right',fill='y')
        table.pack(fill='both',expand=True)

        def draw(event=None):
            w=max(100,canvas.winfo_width())-28
            canvas.delete('all')
            for y,title in [(24,'電離層'),(76,'地表')]:
                canvas.create_line(14,y,w+14,y,fill='#97afbe')
                canvas.create_text(14,y-10,text=title,anchor='w',fill='#35516a')
            canvas.create_text(w+14,12,text='模式図',anchor='e')
            if not sky_path(self.sky)[1]:
                canvas.create_line(14,76,14+w/2,6,arrow='last',fill='#b45c17',width=2)
                return
            hops=self.sky['hops']
            for n in range(hops):
                x=14+n*w/hops
                canvas.create_line(x,76,x+w/(2*hops),24,x+w/hops,76,width=2,fill='#087780',arrow='last')
                canvas.create_text(x+w/hops,85,text=str(n+1))
        canvas.bind('<Configure>',draw)

        def refresh_result(*_):
            limit,rows=sky_path(self.sky)
            duty=self.groups[0].duty_percent.get()
            if not rows:
                result='上限を超えるため地上に戻りません'
            else:
                average=f'{10*math.log10(duty/100)-rows[-1][3]:.1f} dB' if duty else '0（送信なし）'
                result=f'{len(rows)}ホップで累計 {rows[-1][1]:,.1f} km ｜ 時間連続性 {duty}%・送信時基準の平均強度比 {average}'
            summary.set(f'推定最高使用周波数 {limit:.2f} MHz ｜ {result}')
        self.groups[0].duty_percent.trace_add('write',refresh_result)

        refreshing = False
        pending = None
        def refresh():
            nonlocal refreshing
            refreshing = True
            try:
                for key,var in entries.items():
                    var.set(str(self.sky[key]))
            finally:
                refreshing = False
            limit,rows=sky_path(self.sky)
            table.delete(*table.get_children())
            for n,d,l,loss in rows:
                table.insert('','end',values=(n,f'{d:,.1f}',f'{l:,.1f}',f'{loss:.1f}'))
            refresh_result()
            message.set('')
            draw()
        self.refresh_sky=refresh

        def commit(reset=False):
            nonlocal pending
            if pending is not None:
                form.after_cancel(pending)
                pending = None
            try:
                cfg=sky_settings() if reset else sky_settings({k:float(v.get()) for k,v in entries.items()})
            except (ValueError,OverflowError):
                message.set('範囲または数値を確認してください')
                return
            previous=self.sky
            self.sky=cfg
            try:
                self.persist()
            except OSError:
                self.sky=previous
                message.set('保存できませんでした')
                return
            refresh()
            message.set('保存済み')
        actions=ttk.Frame(form)
        actions.grid(row=2,column=2,columnspan=4,sticky='w')
        ttk.Label(actions,text='変更時に自動計算・保存').pack(side='left')
        ttk.Button(actions,text='初期値',command=lambda:commit(True)).pack(side='left')
        ttk.Label(actions,textvariable=message).pack(side='left')
        def schedule(*_):
            nonlocal pending
            if refreshing:
                return
            if pending is not None:
                form.after_cancel(pending)
            pending = form.after(500,commit)
        refresh()
        for var in entries.values():
            var.trace_add('write',schedule)

    def material_search_changed(self, *_):
        job=getattr(self,"_material_search_job",None)
        if job is not None: self.after_cancel(job)
        self._material_search_job=self.after(300,self._run_material_search)

    def _run_material_search(self):
        self._material_search_job=None
        query=self.material_search.get().strip()
        for panel in self.material_panels: panel.filter_materials(query)

    def make_shared_table(self,master):
        frame=ttk.Frame(master)
        frame.pack(fill='both',expand=True)
        labels={'positive':'正 / 0','negative':'負','name':'元の帯域','memo':'メモ（F2）'}
        t=ttk.Treeview(frame,columns=tuple(labels),show='headings',height=8,selectmode='browse')
        for column,label in labels.items():
            wide=column in ('name','memo')
            t.heading(column,text=label)
            t.column(column,width=105 if wide else 48,minwidth=35,
                     stretch=wide,anchor='w' if wide else 'center')
        y=ttk.Scrollbar(frame,orient='vertical',command=t.yview); y.pack(side='right',fill='y')
        t.pack(side='left',fill='both',expand=True); t.configure(yscrollcommand=y.set)
        for mask,color in ((0,'#EEEEEE'),(1,'#BBD9FF')):
            t.tag_configure(f'reg_{mask}',background=color,foreground='#172033')
        t.bind('<ButtonPress-1>',self.shared_click)
        t.bind('<ButtonRelease-1>',self.shared_release)
        def wheel(e):
            delta=getattr(e,'delta',0)
            direction=-1 if getattr(e,'num',0)==4 or delta>0 else 1
            t.yview_scroll(direction*max(1,abs(delta)//120)*3,'units')
            return 'break'
        for event in ('<MouseWheel>','<Button-4>','<Button-5>'):
            t.bind(event,wheel)
        for key,edge in (('Home',0),('End',-1)):
            t.bind(f'<{key}>',lambda e,i=edge:self.shared_edge(e,i))
        for key in ('space','Left','Right','Key-1'):
            t.bind(f'<{key}>',self.shared_key)
        t.bind('<Key-2>',lambda e:self.shared_key(e,-1))
        for key,delta in (('Up',-1),('Down',1)):
            t.bind(f'<{key}>',lambda e,d=delta:self.shared_move(e,d))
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
            tree=self.shared_sound if b[0]=='音波' else self.shared_other if b in BANDS[37:] else t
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
        if not hasattr(self,'shared_parent') or len(self.groups)!=1: return
        self.summary_var.set(f'登録 {len(self.groups[0].active):,} / {len(BANDS):,}')
        g = self.groups[0]
        for tree in (self.shared_parent,self.shared_sound,self.shared_other,):
            for iid in tree.get_children():
                name = BANDS[int(iid)][1]
                self.update_band_checks(tree, iid, name)
    def update_band_checks(self, tree, iid, name):
        signs = self.groups[0].signs(name)
        tree.set(iid, 'positive', '☑' if 1 in signs else '☐')
        tree.set(iid, 'negative', '—' if name == STATIC_BAND else '☑' if -1 in signs else '☐')
        tree.item(iid, tags=(f'reg_{int(bool(signs))}',))

    def shared_edge(self,event,edge):
        t=event.widget; rows=t.get_children()
        if rows:
            iid=rows[edge]; t.selection_set(iid); t.focus(iid); t.see(iid)
        return 'break'

    def shared_click(self,event):
        t=event.widget
        t._band_press=None
        if t.identify_region(event.x,event.y) != 'cell': return
        iid=t.identify_row(event.y); col=t.identify_column(event.x)
        if not iid or not t.exists(iid): return 'break'
        t.focus_set(); t.selection_set(iid); t.focus(iid)
        if col in ('#1', '#2', '#3'):
            t._band_press=(iid,col)
        return 'break'

    def shared_release(self,event):
        t=event.widget
        pressed=getattr(t,'_band_press',None); t._band_press=None
        if not pressed: return
        iid,col=pressed
        if t.identify_region(event.x,event.y)=='cell' and t.identify_row(event.y)==iid and t.identify_column(event.x)==col and t.exists(iid):
            t.selection_set(iid); t.focus(iid); t.focus_set()
            self.toggle_shared(iid, -1 if col == '#2' else 1)
        return 'break'

    def shared_key(self,event,sign=1):
        t=event.widget
        selected=t.selection()
        iid=selected[0] if selected else t.focus()
        if not iid or not t.exists(iid):
            rows=t.get_children()
            if not rows: return 'break'
            iid=rows[0]
        t.selection_set(iid); t.focus(iid); t.see(iid)
        self.toggle_shared(iid,sign)
        return 'break'

    def shared_move(self,event,delta):
        t=event.widget; rows=t.get_children()
        if not rows: return 'break'
        selected=t.selection(); iid=selected[0] if selected else t.focus()
        pos=rows.index(iid) if iid in rows else (-1 if delta>0 else len(rows))
        iid=rows[max(0,min(len(rows)-1,pos+delta))]
        t.selection_set(iid); t.focus(iid); t.see(iid)
        return 'break'

    def toggle_shared(self, iid, sign):
        g = self.groups[0]
        name = BANDS[int(iid)][1]
        if sign == -1 and name == STATIC_BAND:
            return
        signs = set(g.signs(name))
        g.set_signs(name, signs ^ {sign})
        try:
            g.save()
        except (ValueError, OSError) as exc:
            g.refresh()
            g.status.set(f"帯域は変更済み・保存エラー: {exc}")
            return
        g.refresh()

    def persist(self):
        if len(self.groups)!=1 or self.body_settings.get("model")!="g1_g10_hazards": return
        self.refresh_linked_rates()
        DATA.mkdir(parents=True,exist_ok=True)
        tmp=self.path.with_suffix('.tmp')
        serialized=json.dumps({'groups':[g.state_data for g in self.groups],
                               'band_memos':self.band_memos,'body_settings':self.body_settings,'skywave':self.sky},
                              ensure_ascii=False,separators=(',',':'))
        if getattr(self,'_last_saved_serialized',None)==serialized and self.path.exists(): return
        tmp.write_text(serialized,encoding='utf-8')
        os.replace(tmp,self.path)
        self._last_saved_serialized=serialized

    def close(self):
        for panel in self.material_panels:
            panel.edit_rate_changed()
            flush = getattr(panel, '_flush_propagation', None)
            if flush:
                flush()
            if panel._body_job is not None:
                panel.after_cancel(panel._body_job); panel.apply_body()
        try:
            for g in self.groups:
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
        ttk.Button(form, text='パスワード再設定', command=self.cloud_reset_password).grid(row=5, columnspan=2, sticky='w', pady=(6, 0))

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

    def cloud_reset_password(self):
        import threading, queue, time
        email = self.cloud_email.get().strip()
        if not email or '@' not in email:
            messagebox.showinfo('パスワード再設定', '登録済みメールアドレスを入力してください。', parent=self)
            return
        if time.monotonic() < getattr(self, '_reset_until', 0):
            messagebox.showinfo('パスワード再設定', '時間をおいて再試行してください。', parent=self)
            return
        if not messagebox.askyesno('パスワード再設定', '入力したメールアドレスに再設定メールを送信しますか？', parent=self):
            return
        self._reset_until = time.monotonic() + 30
        q = queue.Queue()
        def worker():
            import urllib.request, urllib.error
            url = 'https://identitytoolkit.googleapis.com/v1/accounts:sendOobCode?key=AIzaSyDBXgzBUuGZeAuNPUOWe9iktIzda79ghsA'
            body = json.dumps({'requestType':'PASSWORD_RESET','email':email}).encode('utf-8')
            ok = '登録済みであれば再設定メールが届きます。迷惑メールも確認してください。'
            try:
                req = urllib.request.Request(url, data=body, headers={'Content-Type':'application/json','X-Firebase-Locale':'ja'})
                with urllib.request.urlopen(req, timeout=15) as response:
                    response.read(65536)
                q.put(ok)
            except urllib.error.HTTPError as exc:
                try:
                    reason = json.loads(exc.read(65536)).get('error', {}).get('message', '')
                except Exception:
                    reason = ''
                q.put(ok if reason == 'EMAIL_NOT_FOUND' else '再設定要求に失敗しました。通信・認証設定を確認してください（HTTP %s）。' % exc.code)
            except Exception:
                q.put('通信に失敗しました。ネット接続を確認してください。')
        def poll():
            try:
                result = q.get_nowait()
            except queue.Empty:
                self.after(200, poll)
                return
            messagebox.showinfo('パスワード再設定', result, parent=self)
        threading.Thread(target=worker, daemon=True).start()
        self.after(200, poll)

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
                    incoming = json.loads(v['frequency']) if v is not None else {}
                    legacy = v is not None and (incoming.get('material_layout') != 'g1-g10-water' or incoming.get('food_group') != 7 or incoming.get('life_groups') is not True or incoming.get('hazard_group') != 10 or
                        len(incoming.get('additional_groups',{}).get('rates',[])) > len(self.material_panels))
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

    def linked_material_rates(self):
        # Frequency-independent symbolic model shared by every registered band.
        return [dict(p.common_rates) if p.body_enabled.get() else dict.fromkeys(('transmission','absorption','reflection'),'0') for p in self.material_panels]

    def refresh_linked_rates(self):
        if not hasattr(self,'linked_rates_label'): return
        rates=self.linked_material_rates()
        self.linked_rates_label.set('電磁波・音波 共通（仮想） T/A/R%：'+' / '.join(f"G{i+1}: {r['transmission']}/{r['absorption']}/{r['reflection']}" for i,r in enumerate(rates)))

    def cloud_snapshot(self):
        g = self.groups[0]
        f = dict(bit=FIXED_BIT_INDEX, bands=[b[1] for b in BANDS if b[1] in g.active],
                 basic_waves=[SINE_WAVE], waves=[SINE_WAVE], composite=[], modes=[],
                 continuous=g.continuous.get(), duty_percent=g.duty_percent.get(), interference_model='incoherent',
                 moving_receiver=dict(g.moving_receiver),
                 harmonics=dict(g.harmonics), resonance=g.resonance_settings())
        propagation = [panel.wave_details['propagation'] for panel in self.material_panels]
        f['skywave'] = self.sky
        f['material_layout'] = 'g1-g10-water'
        f['food_group'] = 7
        f['life_groups'] = True
        f['hazard_group'] = 10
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
        sky = sky_settings(f['skywave']) if 'skywave' in f else None
        new_layout=f.get('material_layout') == 'g1-g10-water'
        old_ultrasound = ["音波：超音波（20kHz超〜1MHz未満）","音波：高周波超音波（1MHz〜1GHz未満）","音波：極超音波（1GHz〜1THz未満）","音波：テラヘルツ音響波（1〜10THz）","音波：高周波フォノン（THz帯・仮想）","音波：極超音波（1GHz以上）"]
        aliases = dict.fromkeys(old_ultrasound, '音波：超音波（20kHz超・上限なし）')
        bands = promote_bands(f['bands'], f.get('band_signs') or {}, aliases)
        if not bands.keys() <= BAND_NAMES:
            raise ValueError('未対応の帯域があります')
        harmonics = normalize_harmonics(f['harmonics']) if 'harmonics' in f else None
        if not isinstance(rates, list) or not 3 <= len(rates) <= 8:
            raise ValueError('グループ数が不正です')
        extra = f.get('additional_groups', {})
        if not isinstance(extra, dict) or any(
            not isinstance(rows, list) or len(rows) > (10 if new_layout else 4)
            for rows in (extra.get('rates', []), extra.get('propagation', []))
        ):
            raise ValueError('追加グループの同期設定が不正です')
        # Old ten-group snapshots used G7 for water.
        limit = 10 if f.get("hazard_group") == 10 else 9 if f.get("life_groups") is True else 7 if f.get("food_group") == 7 else 6
        rates = (rates[4:] if len(rates)>4 else extra.get('rates', []))[:limit]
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
        if 'propagation' in f and (not isinstance(propagation, list) or not 4 <= len(propagation) <= 8):
            raise ValueError('空間伝搬設定の形式が不正です')
        extra_propagation = extra.get('propagation', [])
        if not all(isinstance(item, dict) for item in propagation + extra_propagation):
            raise ValueError('空間伝搬設定の形式が不正です')
        rows = f.get('wave_details', [])
        if not isinstance(rows, list) or len(rows) > (10 if new_layout else 8):
            raise ValueError('波の詳細設定の形式が不正です')
        if f.get('material_layout') not in ('g5-g7','g5-g8','g1-g10-water'):
            rows = rows[4:]
        rows = rows[:limit]
        waves = [MaterialGroupPanel.cloud_wave_row(row) if row is not None else None for row in rows]
        active_settings = (propagation[4:] or extra_propagation)[:limit]
        for i, panel in enumerate(self.material_panels):
            if i >= limit or (not new_layout and i != 4):
                continue
            source_i=i if new_layout else 0
            settings = active_settings[source_i] if source_i < len(active_settings) else None
            panel.apply_cloud_wave(settings, waves[source_i] if source_i < len(waves) else None)
        g = self.groups[0]
        g.active = set(bands)
        g.continuous.set(f.get('continuous') is not False)
        g.duty_percent.set(normalize_duty(f.get('duty_percent')))
        g.moving_receiver = normalize_moving_receiver(f.get('moving_receiver'))
        g.resonance_enabled.set(registered_resonance_enabled(f.get('resonance')))
        g.band_signs = bands
        if harmonics is not None:
            g.set_harmonics(harmonics)
        for source_i,r in enumerate(checked):
            if not new_layout and source_i != 0:
                continue
            panel=self.material_panels[source_i if new_layout else 4]
            panel.loading_editor=True
            try:
                enabled = len(rates[source_i])==2 or any(float(v)>0 for v in rates[source_i])
                if enabled == panel.body_enabled.get() and r == panel.common_rates:
                    continue
                panel.body_enabled.set(enabled)
                panel.common_rates=r
                for k,value in r.items():
                    if k in panel.edit_rates: panel.edit_rates[k].set(value)
            finally: panel.loading_editor=False
            panel.apply_body()
        if sky is not None and self.sky != sky:
            self.sky=sky
            self.refresh_sky()
        g.save()
        self.rebuild_shared()
        g.refresh()
        self.title('XWAV - クラウド受信済み')

if __name__ == '__main__':
    CloudDualApp().mainloop()
