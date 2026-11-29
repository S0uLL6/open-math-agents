"""Generate small, independently kernel-checkable Lean subtrees, one per top triple."""

import argparse
from pathlib import Path

from enumerate import EMPTY, MINIMUM, ORIGIN, Census, insert


def inside(free, element):
    return (free >> (ORIGIN + element)) & 1


def count(remaining, upper, free, minimum=MINIMUM):
    census = Census(minimum=minimum)
    census.visit(remaining, upper, free)
    if census.solutions:
        raise ValueError(f'Unexpected surviving prefix at {upper}')
    return sum(census.nodes)


def binary_join(proofs):
    if len(proofs) == 1:
        return proofs[0]
    split = len(proofs) // 2
    return f'(cutJoin {binary_join(proofs[:split])} {binary_join(proofs[split:])})'


class Row:
    def __init__(self, second, third, budget, minimum=MINIMUM):
        self.budget = budget
        self.minimum = minimum
        self.lines = []
        self.serial = 0
        self.second, self.third = second, third

    def name(self, prefix):
        self.serial += 1
        return prefix + str(self.serial)

    def proved_interval(self, remaining, lower, upper, name):
        leaf = self.name('c')
        self.lines.append(
            f'def {leaf} : T{remaining} {name} {lower} {upper} := ⟨by decide +kernel⟩')
        return f'(checked{remaining} {leaf})'

    def partition(self, remaining, lower, upper, free, name):
        done = []
        group = lower
        cost = 0
        for number in range(lower, upper):
            allowed = inside(free, number)
            new = insert(free, number)
            effort = count(remaining, number, new, self.minimum) if allowed else 0
            if effort > self.budget and remaining > 3:
                if group < number:
                    done.append(self.proved_interval(remaining, group, number, name))
                child = self.name('f')
                self.lines.append(f'abbrev {child} := descend {name} {number}')
                proof = self.partition(remaining - 1, self.minimum[remaining], number, new, child)
                lemma = self.name('h')
                self.lines.append(f'theorem {lemma} : Cut {remaining} {number} {number + 1} {name} :=\n  cutDescend (by decide) {proof}')
                done.append(lemma)
                group, cost = number + 1, 0
            else:
                if cost and cost + effort > self.budget:
                    done.append(self.proved_interval(remaining, group, number, name))
                    group, cost = number, 0
                cost += effort
        if group < upper:
            done.append(self.proved_interval(remaining, group, upper, name))
        return binary_join(done)

    def generate(self):
        b, c = self.second, self.third
        fb = insert(insert(EMPTY, 155), b)
        self.lines = [f'abbrev secondMask := descend mask155 {b}']
        if inside(fb, c):
            self.lines.append(f'abbrev thirdMask := descend secondMask {c}')
            h = self.partition(5, self.minimum[6], c, insert(fb, c), 'thirdMask')
            proof = f'cutDescend (by decide) {h}'
        else:
            proof = self.proved_interval(6, c, c + 1, 'secondMask')
        self.lines.append(f'theorem row : Cut 6 {c} {c+1} secondMask :=\n  {proof}')
        return f'namespace B{b}C{c}\n\n' + '\n'.join(self.lines) + f'\n\nend B{b}C{c}\n'


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('output', type=Path)
    parser.add_argument('--second', type=int, choices=range(143, 151))
    parser.add_argument('--third', type=int)
    parser.add_argument('--budget', type=int, default=45000)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    for b in [args.second] if args.second else range(143, 151):
        for c in [args.third] if args.third else range(134, b):
            name = f'B{b}C{c}'
            data = Row(b, c, args.budget).generate()
            source = ('module\npublic import Thresholds\n@[expose] public section\n'
                      'namespace OMA.SumDistinct9.N155\nset_option maxHeartbeats 0\n'
                      'set_option maxRecDepth 10000\n\n' + data + '\nend OMA.SumDistinct9.N155\n')
            (args.output / (name + '.lean')).write_text(source)
