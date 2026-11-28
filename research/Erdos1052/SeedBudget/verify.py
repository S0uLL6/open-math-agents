"""Check the five research modules together using a prepared formal-conjectures checkout.

Run `python verify.py /path/to/formal-conjectures` on Linux with pinned Lake on PATH.
"""
import argparse
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('formal_conjectures', type=Path)
args = parser.parse_args()
fc = args.formal_conjectures.resolve()
source = Path(__file__).resolve().parent
modules = ['SeedCharge', 'SeedResidue', 'CyclotomicLayers', 'SeedWeight', 'OddBoundFromBalance']
imports = []
bodies = []
for name in modules:
    lines = (source / f'{name}.lean').read_text().splitlines()
    for line in lines:
        if line.startswith('public import Mathlib.') and line not in imports:
            imports.append(line)
    start = lines.index('namespace Erdos1052SeedBudget')
    bodies.append(f'-- {name}.lean\n' + '\n'.join(lines[start:]))

lake = shutil.which('lake')
if not lake:
    raise SystemExit('Lake is required on PATH')
env = dict(os.environ, LEAN_NUM_THREADS='1', OMP_NUM_THREADS='1', MALLOC_ARENA_MAX='1',
           MIMALLOC_ARENA_RESERVE='16384', MIMALLOC_ARENA_EAGER_COMMIT='0', MIMALLOC_RESERVE_OS_MEMORY='0')
if (fc / 'lean-toolchain').read_text().strip() != 'leanprover/lean4:v4.33.1':
    raise SystemExit('Expected pinned Lean 4.33.1')
packages = json.loads((fc / 'lake-manifest.json').read_text())['packages']
mathlib = next(p for p in packages if p['name'] == 'mathlib')
if mathlib['rev'] != '0df444a360eaa60ab8c11dca51a86af692955474':
    raise SystemExit('Unexpected Mathlib revision')
os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})

def read_command(*cmd):
    return subprocess.check_output(cmd, cwd=fc, env=env, text=True).strip()

prefix = Path(read_command(lake, 'env', 'lean', '--print-prefix'))
env['LEAN_PATH'] = read_command(lake, 'env', 'printenv', 'LEAN_PATH')
limit = 4 * 1024 ** 3

def cap_memory():
    resource.setrlimit(resource.RLIMIT_AS, (limit, limit))

with tempfile.TemporaryDirectory() as directory:
    temp = Path(directory)
    proof = temp / 'OddSeedAudit.lean'
    target = 'Erdos1052SeedBudget.at_most_three'
    proof.write_text('module\n\n' + '\n'.join(imports) + '\n\npublic section\n\n'
                     + '\n\n'.join(bodies) + f'\n\n#print axioms {target}\n')
    setup = temp / 'setup.json'
    with setup.open('w') as output:
        subprocess.run([lake, '--no-build', 'setup-file', str(proof)], cwd=fc, env=env,
                       stdout=output, check=True)
    run = subprocess.run([str(prefix / 'bin' / 'lean'), '-j1', '-s1024', '-M4096',
                          f'--setup={setup}', str(proof)], cwd=fc, env=env,
                         capture_output=True, text=True, preexec_fn=cap_memory)
    print(run.stdout, end='')
    print(run.stderr, end='')
    expected = f"'{target}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if run.returncode or expected not in run.stdout:
        raise SystemExit(run.returncode or 1)
    print('Checked with one Lean worker, one CPU and a 4 GiB address-space limit.')
