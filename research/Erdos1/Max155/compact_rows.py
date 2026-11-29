"""Reassemble smaller finite checks under shared, local Lean resource options.

Each numeric declaration still proves its stated Boolean equality by kernel reduction.
Only independent numeric definitions are grouped. Dependencies between prefix masks
and interval-composition lemmas are preserved.
"""

import argparse
from pathlib import Path
import re

from assemble import build


OPTIONS = ('set_option maxRecDepth 10000 in', 'set_option maxHeartbeats 0 in')
ROW = re.compile(r'(?ms)^namespace (B\d+C\d+)\n(.*?)^end \1\n')


def compact_row(match, group_size):
    name, body = match.group(1), match.group(2)
    masks, numeric, proofs = [], [], []
    for line in body.splitlines():
        if not line or line in OPTIONS:
            continue
        if line.startswith('abbrev '):
            masks.append(line)
        elif line.startswith('def c'):
            if not re.fullmatch(r'def c\d+ : T[3-6] (?:thirdMask|secondMask|f\d+) \d+ \d+ := ⟨by decide \+kernel⟩', line):
                raise ValueError(f'Unexpected numeric declaration: {line}')
            numeric.append(line)
        elif line.startswith('theorem ') or line.startswith('  '):
            proofs.append(line)
        else:
            raise ValueError(f'Unexpected certificate line: {line}')
    parts = ['namespace ' + name, '', *masks, '']
    for start in range(0, len(numeric), group_size):
        group = numeric[start:start+group_size]
        parts.extend(OPTIONS)
        if len(group) == 1:
            parts.append(group[0])
        else:
            parts.append('mutual')
            parts.extend('  ' + line for line in group)
            parts.append('end')
    parts.extend(['', *proofs, '', 'end ' + name, ''])
    return '\n'.join(parts)


def compact(repo, rows, group_size):
    original = build(repo, rows)
    updated, count = ROW.subn(lambda m: compact_row(m, group_size), original)
    if count != 100:
        raise ValueError(f'Expected 100 third-entry rows, got {count}')
    return updated


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('rows', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--group-size', type=int, default=12)
    args = parser.parse_args()
    if args.group_size < 1:
        parser.error('group size must be positive')
    repo = Path(__file__).resolve().parents[3]
    args.output.write_text(compact(repo, args.rows, args.group_size))
