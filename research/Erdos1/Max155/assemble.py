"""Assemble a single official proof file from the verified search framework and new rows."""

import argparse
from pathlib import Path
import subprocess

from make_rows import binary_join


ID = 'Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H1.R1.H4.R1.H1.R1.H1'
SIBLING_BLOB = '6897e6f80bfc9f33b2d303fdd5e120aa649e39f0'


def text_of_sibling(repo):
    return subprocess.check_output(['git', 'cat-file', 'blob', SIBLING_BLOB], cwd=repo, text=True)


def build(repo, rows, cap=150):
    source = text_of_sibling(repo)
    start = source.index('namespace OMA.SumDistinct9')
    glue = source.index('/-- Glue.')
    data = source.index('namespace St0', glue)
    end = source.index('set_option maxRecDepth 10000 in\nset_option maxHeartbeats 0 in\ndef b151_134')
    imported = source.splitlines()[0]
    header = '''/- Rank-envelope stages and signed-difference search adapted from the merged
maximum-155, second-151 proof. Its authors credit alanglinais7, VashaTS and
Lexovian. The extremal result for nine elements is known; see Borwein and
Mossinghoff, Newman polynomials with prescribed vanishing and integer sets
with distinct subset sums, Table 5. This file supplies the distinct certificate
for the maximum 155 and second-largest element at most 150. -/'''
    proof = [imported, header, source[start:glue], source[data:end], 'end N155\nend OMA.SumDistinct9']
    coverage = (Path(__file__).with_name('Coverage.lean')).read_text()
    proof.append(coverage[coverage.index('namespace OMA.SumDistinct9.N155'):])
    proof.append('namespace OMA.SumDistinct9.N155\nopen Finset')
    for b in range(143, cap+1):
        for c in range(134, b):
            row = (rows / f'B{b}C{c}.lean').read_text()
            start = row.index(f'namespace B{b}C{c}')
            end = row.index(f'end B{b}C{c}', start) + len(f'end B{b}C{c}')
            body = row[start:end]
            checked = []
            for line in body.splitlines():
                if line.startswith('def c'):
                    checked.extend(['set_option maxRecDepth 10000 in', 'set_option maxHeartbeats 0 in'])
                checked.append(line)
            proof.append('\n'.join(checked))
        fixed = binary_join([f'B{b}C{c}.row' for c in range(134,b)])
        proof.append(f'theorem second{b} : Cut 7 {b} {b+1} mask155 :=\n  cutDescend (by decide) {fixed}')
    combined = binary_join([f'second{b}' for b in range(143, cap+1)])
    proof.append(f'theorem whole : Cut 7 143 {cap+1} mask155 :=\n  {combined}\n\nend OMA.SumDistinct9.N155')
    parent = ID.rsplit('.',1)[0].replace('.', '_')
    if cap < 150:
        proof.append(f'theorem OMA.collision_through_{cap} (A : Finset ℕ) (bound : A ⊆ Finset.Icc 1 155) (largest : 155 ∈ A) (second : ∀ y ∈ A.erase 155, y ≤ {cap}) (size : A.card = 9) : ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=\n  OMA.SumDistinct9.N155.collisionOfCap OMA.SumDistinct9.N155.whole A bound largest second size')
        return '\n\n'.join(proof)+'\n'
    proof.append(f'theorem OMA.solution : OMA.R_{parent}.H1 := by\n  intro A hsub hmax hsecond card _ _ _\n  exact OMA.SumDistinct9.N155.collisionOfCap OMA.SumDistinct9.N155.whole A hsub hmax hsecond card')
    return '\n\n'.join(proof)+'\n'


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('rows', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--cap', type=int, choices=range(143,151), default=150)
    args = parser.parse_args()
    repo = Path(__file__).resolve().parents[3]
    args.output.write_text(build(repo, args.rows, args.cap))
