"""Reproduce the last-layer rank bounds and the amount of remaining finite search."""

import argparse
import csv
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from assemble import text_of_sibling
from enumerate import EMPTY, ORIGIN, insert


def cube_table(repo):
    sibling = text_of_sibling(repo)
    source = sibling[sibling.index('def row :'):sibling.index('def expand')]
    encoded = {int(n): int(value, 0) for n, value in re.findall(
        r'\|\s*(\d+)\s*=>\s*(0x[0-9a-fA-F]+|\d+)', source)}
    if set(encoded) != set(range(9)):
        raise ValueError('The pinned cube table has an unexpected shape')
    return [[(encoded[n] >> (10 * m)) & 1023 for m in range((1 << n) + 1)] for n in range(9)]


def calculate(repo, dump=None):
    rows = cube_table(repo)
    data = '\n'.join(' '.join(map(str, row)) for row in rows)
    with tempfile.TemporaryDirectory() as temp:
        binary = str(Path(temp) / 'rank_bounds')
        subprocess.run(['c++', '-std=c++17', '-O3', str(HERE/'rank_bounds.cpp'), '-o', binary], check=True)
        command = [binary] if dump is None else [binary, str(dump)]
        result = subprocess.run(command, input=data, text=True, capture_output=True, check=True)
    return [tuple(map(int, row)) for row in csv.reader(result.stdout.splitlines())]


def visits(remaining, upper, free, bounds):
    if upper <= bounds[remaining]:
        return 1
    possible = (free >> ORIGIN) & ((1 << upper) - (1 << bounds[remaining]))
    if remaining == 1:
        if possible:
            raise ValueError('A full nine-element set survived')
        return 1
    total = 1
    while possible:
        bit = possible & -possible
        possible -= bit
        x = bit.bit_length() - 1
        total += visits(remaining - 1, x, insert(free, x), bounds)
    return total


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--csv', type=Path)
    parser.add_argument('--dense', type=Path, help='Write all earlier exact Bell stages')
    parser.add_argument('--census', action='store_true', help='Run both complete search replays')
    args = parser.parse_args()
    results = calculate(HERE.parents[3], args.dense)
    bounds = {b: [0] + [z for _, width, z, _ in results if b == width] for b in range(143,156)}
    if bounds[155] != [0,2,25,44,74,100,120,134,143]:
        raise ValueError('The zero-slack control did not reproduce the registered 155 bounds')
    if args.csv:
        with args.csv.open('w', newline='') as stream:
            writer = csv.writer(stream, lineterminator='\n')
            writer.writerow(['residual_cardinality','width','rank_bound','cut'])
            writer.writerows(results)
    for b in range(143,151):
        print(b, bounds[b][1:])
    if args.census:
        for fixed_width in (150, None):
            counts = []
            for b in range(143,151):
                mask = insert(insert(EMPTY,155),b)
                counts.append(visits(7,b,mask,bounds[fixed_width if fixed_width else b]))
            print('uniform' if fixed_width else 'second-specific', counts, sum(counts), flush=True)
