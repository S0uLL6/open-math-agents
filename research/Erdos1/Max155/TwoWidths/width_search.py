"""Reproduce the second-specific finite certificate and its single official proof source."""

import argparse
import csv
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from assemble import ID, text_of_sibling
from check_rows import check_file
from make_rows import Row, binary_join

NAMESPACE = 'OMA.SumDistinct9.TwoWidths'
HEADER = f'module\npublic import WidthCoverage\n@[expose] public section\nnamespace {NAMESPACE}\n'
OPTIONS = ('set_option maxRecDepth 10000 in', 'set_option maxHeartbeats 0 in')


def width_bounds():
    by_width = {b: [0] * 9 for b in range(143, 151)}
    with (HERE/'width_bounds.csv').open() as stream:
        for row in csv.DictReader(stream):
            b = int(row['width'])
            if b in by_width:
                by_width[b][int(row['residual_cardinality'])] = int(row['rank_bound'])
    if not all(all(bounds[1:]) for bounds in by_width.values()):
        raise ValueError('Incomplete rank data')
    return {b: tuple(bounds) for b, bounds in by_width.items()}


def module_body(path):
    text = path.read_text()
    return text[text.index('namespace ' + NAMESPACE):].strip()


def make_certificate(work, target, budget):
    rows = work/'width-rows'
    rows.mkdir(exist_ok=True, parents=True)
    work.mkdir(exist_ok=True, parents=True)
    source = text_of_sibling(HERE.parents[3])
    foundation = source[source.index('namespace OMA.SumDistinct9'):source.index('/-- Glue.')]
    pieces = [source.splitlines()[0], '''/- The rank envelope and signed-difference bit search build on the merged
second-151 proof by bdolan02, crediting alanglinais7, VashaTS and Lexovian.
We specialize the outermost rank width to the actual second entry and certify
the resulting 64 rank lower bounds. The scalar checks cover every admissible
remaining prefix. The extremal result for nine elements is due to earlier
work; see Borwein and Mossinghoff, Newman polynomials with prescribed
vanishing and integer sets with distinct subset sums, Table 5. -/''',
              foundation + 'end OMA.SumDistinct9']
    for module in ['WidthRankDraft', 'StageData', 'StageChecksDraft', 'WidthCoverage']:
        pieces.append(module_body(HERE/(module+'.lean')))
    pieces.append(f'namespace {NAMESPACE}')
    widths = width_bounds()
    counts = []
    rows_total = chunks = visits = 0
    max_effective = 0
    for b, bounds in widths.items():
        row_counts = []
        for c in range(bounds[7], b):
            label = f'B{b}C{c}'
            base = Row(b, c, budget, minimum=bounds).generate()
            path = rows/(label+'.lean')
            path.write_text(base)
            row_counts.append(check_file(path, bounds))
            # The scalar checker uses the values of all eight lower ranks for b.
            specialized = re.sub(r'(: (?:T[3-6]|Cut)) ', rf'\1 {b} ', base)
            local = HEADER + 'set_option maxHeartbeats 0\nset_option maxRecDepth 10000\n' + specialized
            (work/('Width'+label+'.lean')).write_text(local + f'\nend {NAMESPACE}\n')
            for line in specialized.splitlines():
                if line.startswith('def c'):
                    pieces.extend(OPTIONS)
                pieces.append(line)
            rows_total += 1
        low = bounds[7]
        tree = binary_join([f'B{b}C{c}.row' for c in range(low,b)])
        pieces.append(f'theorem full{b} : Cut {b} 6 (lowerRank {b} 7) {b} (descend mask155 {b}) :=\n  {tree}')
        n, peak, work_done = sum(x[0] for x in row_counts), max(x[1] for x in row_counts), sum(x[2] for x in row_counts)
        if peak > budget:
            raise ValueError(f'Width {b}: terminal evaluation {peak} exceeds {budget}')
        chunks += n
        max_effective = max(max_effective, peak)
        visits += work_done
        counts.append((b,n,peak,work_done))
        print(f'width={b}  rows={b-low}  intervals={n}  maximum={peak}  residual visits={work_done}',flush=True)
    pieces.append('theorem allWidths (b : ℕ) (lo : 143 ≤ b) (hi : b ≤ 150) :\n'
                  '    Cut b 6 (lowerRank b 7) b (descend mask155 b) := by\n  interval_cases b\n'
                  + '\n'.join(f'  · exact full{b}' for b in widths))
    pieces.append(f'end {NAMESPACE}')
    parent = ID.rsplit('.',1)[0].replace('.','_')
    pieces.append(f'theorem OMA.solution : OMA.R_{parent}.H1 := by\n'
                  '  intro A hsub hmax hsecond card _ _ _\n'
                  f'  exact {NAMESPACE}.collisionOfWidths {NAMESPACE}.allWidths A hsub hmax hsecond card')
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text('\n'.join(pieces)+'\n')
    print(f'{rows_total} rows, {chunks} terminal checks, max {max_effective}, {visits} visits in terminal checks, {target.stat().st_size} bytes')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('work', type=Path, help='Transient directory for independent row files')
    parser.add_argument('target', type=Path, help='Single-file Lean source to produce')
    parser.add_argument('--budget', type=int, default=13000)
    args = parser.parse_args()
    make_certificate(args.work,args.target,args.budget)
