"""Replay the finite prime-pair certificate or logarithmic sieve with pinned Lean and Mathlib."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('formal_conjectures', type=Path)
parser.add_argument('build', type=Path)
parser.add_argument('--cpu', type=int)
parser.add_argument('--sieve-only', action='store_true')
args = parser.parse_args()
fc = args.formal_conjectures.resolve()
build = args.build.resolve()
source = Path(__file__).resolve().parent
cpu = min(os.sched_getaffinity(0)) if args.cpu is None else args.cpu
os.sched_setaffinity(0, {cpu})
limit = 4 * 2**30
resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
build.mkdir(parents=True, exist_ok=True)
env = os.environ | {
    'LEAN_NUM_THREADS': '1', 'OMP_NUM_THREADS': '1',
    'MIMALLOC_ARENA_RESERVE': '16384', 'MIMALLOC_ARENA_EAGER_COMMIT': '0',
    'MIMALLOC_RESERVE_OS_MEMORY': '0',
}
for repo, expected in [
    (fc, '9097e2f90e66d2f6244209cb1c07f7120d17ec53'),
    (fc / '.lake/packages/mathlib', '0df444a360eaa60ab8c11dca51a86af692955474'),
]:
    revision = subprocess.check_output(['git', '-C', repo, 'rev-parse', 'HEAD'], text=True).strip()
    if revision != expected:
        raise SystemExit(f'Unexpected revision in {repo}: {revision}')
lean = shutil.which('lean')
if lean is None or 'version 4.33.1' not in subprocess.check_output([lean, '--version'], text=True):
    raise SystemExit('Expected Lean v4.33.1 on PATH')
packages = json.loads((fc / 'lake-manifest.json').read_text())['packages']
roots = [fc / '.lake/packages' / p['name'] / '.lake/build/lib/lean' for p in packages]
roots = [root for root in roots if root.is_dir()]
env['LEAN_PATH'] = os.pathsep.join(str(root) for root in [build, *roots])
artifacts = {}
for root in roots:
    for olean in root.rglob('*.olean'):
        parts = olean.relative_to(root).with_suffix('').parts
        if not all(part.isidentifier() for part in parts):
            continue
        server = Path(str(olean) + '.server')
        ir = olean.with_suffix('.ir')
        candidates = [Path(str(ir) + '.sig'), ir]
        artifacts['.'.join(parts)] = [
            [str(olean), *([str(server)] if server.is_file() else [])],
            [str(path) for path in candidates if path.is_file()],
        ]
if args.sieve_only:
    names = ('PrimePairs', 'ReciprocalPairs', 'InteriorObstruction', 'TemplateObstruction', 'DivisorPairs',
             'TangentBlocks', 'WeightedPairs', 'UniformSieve', 'InclusionSieve',
             'SymmetricSieve', 'FourthSieve', 'LogarithmicSieve', 'PrimeCountingSieve')
    modules = [source.parent / f'{name}.lean' for name in names]
else:
    modules = [source.parent / 'PrimePairs.lean', source.parent / 'PairTable.lean',
               source / 'PairLucas.lean', *sorted(source.glob('PairBlock*.lean')),
               source / 'FiniteRange.lean']
    parent = subprocess.check_output([
        'git', '-C', source, 'cat-file', 'blob', '9eb3ce7cd65661af4d7c6f1f2d50e980b8657a58'
    ], text=True)
    signature = re.search(r'^def H2 : Prop :=.*?(?=\n\n)', parent, re.M | re.S)[0]
    if hashlib.sha256(signature.encode()).hexdigest() != '360ca7f3c5d4d51b78fcd91428a6bbd6ca36ef8d57bab61dcebefedb6d6d016c':
        raise SystemExit('Unexpected registered H2 signature')
    wrapper = (source / 'RegisteredFinite.lean').read_text().split('namespace Erdos470PrimePairs.Finite', 1)[1]
    registered = build / 'RegisteredFinite.lean'
    registered.write_text(
        'module\npublic import FiniteRange\npublic section\n'
        'namespace OMA.R_Erdos470_erdos_470_parts_i_R1\n'
        + signature + '\nend OMA.R_Erdos470_erdos_470_parts_i_R1\n\n'
        + 'namespace Erdos470PrimePairs.Finite' + wrapper
    )
    modules.append(registered)
setup = {
    'dynlibs': [], 'plugins': [], 'isModule': True, 'importArts': artifacts,
    'options': {'autoImplicit': False, 'relaxedAutoImplicit': False},
}
setup_file = build / 'setup.json'
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
expected_audits = {
    'PairLucas': {'Erdos470PrimePairs.Finite.certified_prime', 'Erdos470PrimePairs.Finite.certified_pair',
                  'Erdos470PrimePairs.Finite.certified_prime_with_fuel'},
    'FiniteRange': {'Erdos470PrimePairs.Finite.finite_odd_range'},
    'RegisteredFinite': {'Erdos470PrimePairs.Finite.registered_iff_after_finite_range'},
    'TemplateObstruction': {'Erdos470PrimePairs.no_finite_rounded_shifts',
                            'Erdos470PrimePairs.no_finite_tangent_choices'},
    'FourthSieve': {'Erdos470PrimePairs.Sieve.tangent_residue_count',
                    'Erdos470PrimePairs.Sieve.tangent_residue_count_exact',
                    'Erdos470PrimePairs.Sieve.tangent_sieve_witness',
                    'Erdos470PrimePairs.Sieve.registered_slope_nine_sieve',
                    'Erdos470PrimePairs.Sieve.twenty_one_slope_nine_separates_four'},
    'LogarithmicSieve': {'Erdos470PrimePairs.Sieve.logarithmic_rough_pair',
                         'Erdos470PrimePairs.Sieve.prime_budget_rough_pair',
                         'Erdos470PrimePairs.Sieve.prime_budget_rough_offset_count'},
    'PrimeCountingSieve': {'Erdos470PrimePairs.Sieve.log_log_rough_pair',
                           'Erdos470PrimePairs.Sieve.log_log_rough_offset_count'},
}
print(f'CPU {cpu}, one Lean worker, hard limit {limit} bytes', flush=True)
for index, module in enumerate(modules, 1):
    name = module.stem
    proof = build / module.name
    if proof != module:
        proof.write_bytes(module.read_bytes())
    setup['name'] = name
    setup_file.write_text(json.dumps(setup))
    result = subprocess.run(
        [lean, '-j1', '-DElab.async=false', '-s4096', '-M4096',
         f'--setup={setup_file}', '-o', f'{name}.olean', proof.name],
        cwd=build, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if result.returncode or 'sorryAx' in result.stdout or 'Lean.trustCompiler' in result.stdout:
        raise SystemExit(result.stdout)
    audits = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", result.stdout)
    if {target for target, _ in audits} != expected_audits.get(name, set()) or any(
        not set(re.split(r'\s*,\s*', axioms.strip())) <= allowed for _, axioms in audits
    ):
        raise SystemExit(f'Unexpected axiom output in {name}: {result.stdout}')
    setup['importArts'][name] = [[str(build / f'{name}.olean')], []]
    if result.stdout:
        print(result.stdout.strip(), flush=True)
    print(f'{index}/{len(modules)} {name}', flush=True)
