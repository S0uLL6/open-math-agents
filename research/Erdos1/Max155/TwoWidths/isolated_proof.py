"""Make a dependency-light replay of the exact step and a join of checked row modules.

The replay uses the exact two declarations read from the pinned sources. It omits
unrelated files imported by the official parent. It has no project audit status.
"""

import argparse
import hashlib
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from assemble import ID, text_of_sibling
from make_rows import binary_join
from width_search import NAMESPACE, make_certificate, width_bounds

MATHLIB = '''Mathlib.Algebra.BigOperators.Group.Finset.Powerset
Mathlib.Data.Int.Interval
Mathlib.Tactic.IntervalCases
Mathlib.Tactic.NormNum
Mathlib.Tactic.Ring
Mathlib.Order.Interval.Finset.Nat
Mathlib.Algebra.Order.BigOperators.Group.Finset
Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
Mathlib.Data.Finset.Max
Mathlib.Algebra.Group.Action.Defs
Mathlib.Data.Nat.Bitwise'''.splitlines()


def lean_module(imports, declarations):
    return 'module\n' + ''.join('public import ' + m + '\n' for m in imports) + '@[expose] public section\n' + declarations


def produce(repo, formal, dest):
    dest.mkdir(parents=True, exist_ok=True)
    reduced = ID.rsplit('.',1)[0]
    spec_name = 'OMA.R_' + reduced.replace('.','_')
    parent = (repo/'reductions'/(reduced+'.lean')).read_text()
    registered = parent[parent.index('def H1 : Prop :='):parent.index('\ndef H2 : Prop :=')].strip()
    if 'namespace '+spec_name not in parent:
        raise ValueError('The parent declaration name changed')
    (dest/'WidthSpecification.lean').write_text(lean_module(MATHLIB, f'namespace {spec_name}\nopen Finset\n{registered}\nend {spec_name}\n'))

    pinned = (formal/'FormalConjectures/ErdosProblems/1.lean').read_text()
    erdos = pinned[pinned.index('abbrev IsSumDistinctSet ('):].split('\n\n',1)[0]
    (dest/'WidthContract.lean').write_text(lean_module(['WidthSpecification'], 'namespace Erdos1\n' + erdos + '\nend Erdos1\n'))

    source = (HERE/'Sharper155.lean').read_bytes()
    if not source.startswith(('import OMAReductions.R_'+reduced.replace('.','_')+'\n').encode()):
        raise ValueError('Unexpected first line of original source')
    # In this isolated directory only, a module with the parent's import name
    # exports just the two pinned declarations via WidthContract. This lets the
    # original proof bytes be replayed with their exact import name intact.
    alias = 'OMAReductions.R_' + reduced.replace('.', '_')
    (dest/(alias+'.lean')).write_text(lean_module(['WidthContract'], '-- Isolated contract for this replay only.\n'))
    (dest/'ExactPinnedBytes.lean').write_bytes(source)
    body = source.split(b'\n',1)[1]
    audit = f'example : _root_.{spec_name}.H1 := _root_.OMA.solution\n#print axioms OMA.solution\n'
    (dest/'WidthRawAudit.lean').write_text('import ExactPinnedBytes\n' + audit)
    (dest/'WidthRawModuleBytes.lean').write_bytes(source)
    (dest/'WidthRawModuleAudit.lean').write_text('module\npublic import WidthSpecification\nimport all WidthRawModuleBytes\n' + audit)
    (dest/'IsolatedPublicExact.lean').write_bytes(b'module\npublic import WidthContract\n@[expose] public section\n' + body + b'\n' + audit.encode())
    (dest/'WidthContractProbe.lean').write_text(lean_module([alias], f'#check _root_.{spec_name}.H1\n#check Erdos1.IsSumDistinctSet\n'))
    (dest/'IsolatedExact.lean').write_bytes(b'import WidthContract\n' + body + b'\n' + audit.encode())
    print('Exact source body SHA-256:',hashlib.sha256(body).hexdigest())
    checks, imports = ['namespace '+NAMESPACE], ['WidthSpecification']
    for b, bounds in width_bounds().items():
        rows=[f'B{b}C{c}' for c in range(bounds[7],b)]
        imports += ['Width'+row for row in rows]
        tree = binary_join([row+'.row' for row in rows])
        checks.append(f'theorem full{b} : Cut {b} 6 (lowerRank {b} 7) {b} (descend mask155 {b}) :=\n  {tree}')
    body_string = source.decode()
    checks.append(body_string[body_string.index('theorem allWidths (b : ℕ)'):].strip())
    checks.append(audit.strip())
    (dest/'WidthJoined.lean').write_text(lean_module(imports,'\n'.join(checks)+'\n'))
    if not all((dest/(name+'.lean')).stat().st_size for name in ('WidthSpecification','WidthContract','WidthJoined','IsolatedExact')):
        raise ValueError('Incomplete isolated replay sources')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('formal',type=Path,help='Pinned formal-conjectures checkout')
    parser.add_argument('output',type=Path,help='Isolated Lean project directory')
    parser.add_argument('--all-sources',action='store_true',help='Also build the computational and mathematical row modules in a fresh directory')
    args = parser.parse_args()
    repo=HERE.parents[3]
    produce(repo,args.formal,args.output)
    if args.all_sources:
        src=text_of_sibling(repo)
        foundation=src[src.index('namespace OMA.SumDistinct9'):src.index('/-- Glue.')]
        (args.output/'Foundation.lean').write_text(lean_module(['WidthContract'],foundation+'end OMA.SumDistinct9\n'))
        for name in ['WidthRankDraft','StageData','StageChecksDraft','WidthCoverage']:
            (args.output/(name+'.lean')).write_bytes((HERE/(name+'.lean')).read_bytes())
        regenerated=args.output/'GeneratedExact.lean'
        make_certificate(args.output,regenerated,13000)
        if regenerated.read_bytes()!=(HERE/'Sharper155.lean').read_bytes():
            raise ValueError('The reproduced certificate differs from the checked source')
