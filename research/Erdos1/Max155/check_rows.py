"""Check coverage and every generated interval with occupied signed differences.

The source generator tracks free offsets by intersection. This independent replay
starts from the single occupied difference zero and builds differences by union.
"""

import argparse
from collections import defaultdict
from pathlib import Path
import re


ORIGIN = 1450
MINIMUM = (0, 2, 25, 44, 74, 100, 120, 134, 143)


def extend(occupied, value):
    return occupied | (occupied << value) | (occupied >> value)


def options(occupied, lo, hi):
    if lo >= hi:
        return 0
    return ((1 << hi) - (1 << lo)) & ~(occupied >> ORIGIN)


def visit(occupied, remaining, hi, visited, minimum=MINIMUM):
    visited[remaining] += 1
    bits = options(occupied, minimum[remaining], hi)
    if remaining == 1:
        if bits:
            raise ValueError('A complete nine-element candidate survived')
        return
    while bits:
        change = bits & -bits
        number = change.bit_length() - 1
        bits -= change
        visit(extend(occupied, number), remaining - 1, number, visited, minimum)


def check_file(path, minimum=MINIMUM):
    match = re.fullmatch(r'B(\d+)C(\d+)\.lean', path.name)
    second, third = map(int, match.groups())
    top = (155, second)
    masks = {'mask155': ((155,), extend(1 << ORIGIN, 155))}
    spans = defaultdict(list)
    leaves, peak, total = 0, 0, 0
    for line in path.read_text().splitlines():
        mask = re.match(r'^abbrev (\w+) := descend (\w+) (\d+)$', line)
        if mask:
            name, parent, value = mask.groups()
            value = int(value)
            prefix, occupied = masks[parent]
            if len(prefix) >= 2:
                spans[prefix].append((value, value + 1))
            masks[name] = (prefix + (value,), extend(occupied, value))
            continue
        leaf = re.fullmatch(r'def c\d+ : T([3-6]) (\w+) (\d+) (\d+) := ⟨by decide \+kernel⟩',line)
        if not leaf:
            continue
        remaining, name, low, high = leaf.groups()
        remaining, low, high = map(int, (remaining, low, high))
        prefix, occupied = masks[name]
        if remaining != 8 - len(prefix):
            raise ValueError((path, prefix, remaining))
        spans[prefix].append((low, high))
        bits = options(occupied, low, high)
        visited = [0] * 9
        while bits:
            bit = bits & -bits
            value = bit.bit_length() - 1
            bits -= bit
            visit(extend(occupied, value), remaining, value, visited, minimum)
        cost = sum(visited)
        peak = max(peak, cost)
        total += cost
        leaves += 1
    for prefix, intervals in spans.items():
        low, high = (third, third + 1) if prefix == top else (minimum[9-len(prefix)],prefix[-1])
        at = low
        for start, end in sorted(intervals):
            if start != at or start >= end:
                raise ValueError(f'{path.name}: invalid coverage {prefix} {(at,start,end)}')
            at = end
        if at != high:
            raise ValueError(f'{path.name}: missing {prefix} {(at,high)}')
    return leaves, peak, total


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('rows', type=Path)
    parser.add_argument('--budget', required=True, type=int)
    args = parser.parse_args()
    leaf_count = max_cost = total_work = 0
    for second in range(143, 151):
        group = [check_file(args.rows / f'B{second}C{third}.lean') for third in range(134,second)]
        leaves = sum(x[0] for x in group)
        peak = max(x[1] for x in group)
        visited = sum(x[2] for x in group)
        print(f'{second}  {leaves} intervals  max {peak}  visits {visited}', flush=True)
        if peak > args.budget:
            raise ValueError((second,peak,args.budget))
        leaf_count += leaves
        max_cost = max(max_cost,peak)
        total_work += visited
    print(f'All 100 rows cover their domains. {leaf_count} intervals, max {max_cost}, {total_work} visits, zero surviving nine-sets.')
