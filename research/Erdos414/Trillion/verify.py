"""Replay the trillion-rung certificate on Linux with the pinned Mathlib cache.

Run python verify.py /path/to/formal-conjectures with the pinned Lean executable on PATH.
Use --sparse to replay the deterministic thin-family reduction instead.
The optional --cpu selects a single CPU from the process affinity mask.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("formal_conjectures", type=Path)
parser.add_argument("--cpu", type=int)
parser.add_argument("--sparse", action="store_true")
args = parser.parse_args()
fc = args.formal_conjectures.resolve()
source = Path(__file__).resolve().parent
cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
os.sched_setaffinity(0, {cpu})
limit = 4 * 1024**3
resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
env = os.environ.copy()
env.update(LEAN_NUM_THREADS="1", OMP_NUM_THREADS="1", MIMALLOC_ARENA_RESERVE="16384",
           MIMALLOC_ARENA_EAGER_COMMIT="0", MIMALLOC_RESERVE_OS_MEMORY="0")

def run(*args, cwd=fc):
    return subprocess.check_output(args, cwd=cwd, env=env, text=True).strip()

if run("git", "rev-parse", "HEAD") != "9097e2f90e66d2f6244209cb1c07f7120d17ec53":
    raise SystemExit("Expected formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53")
if run("git", "rev-parse", "HEAD", cwd=fc/".lake/packages/mathlib") != "0df444a360eaa60ab8c11dca51a86af692955474":
    raise SystemExit("Expected Mathlib 0df444a360eaa60ab8c11dca51a86af692955474")
if (fc/"lean-toolchain").read_text().strip() != "leanprover/lean4:v4.33.1":
    raise SystemExit("Expected Lean v4.33.1")

# The registered problem file imports a large collection of unrelated statements.
# Extract its exact h definition, checking the full source digest before doing so.
official = (fc/"FormalConjectures/ErdosProblems/414.lean").read_bytes()
if hashlib.sha256(official).hexdigest() != "65d11f0dd197911882d73ecba86ef1b153c20ead9060d7dceb7bc64e1e1ad83d":
    raise SystemExit("The official 414 source has changed")
definition = next(line for line in official.decode().splitlines() if line.startswith("def h "))

lean = shutil.which("lean")
if lean is None or "version 4.33.1" not in run(lean,"--version"):
    raise SystemExit("Expected Lean v4.33.1 on PATH")
packages = json.loads((fc/"lake-manifest.json").read_text())["packages"]
roots = [fc/".lake/packages"/p["name"]/".lake/build/lib/lean" for p in packages]
roots.append(fc/".lake/build/lib/lean")
env["LEAN_PATH"] = os.pathsep.join(str(r) for r in roots if r.is_dir())

modules = [source.parent/f"{m}.lean" for m in ("OrbitWidth", "CubicDivisorBound")]
if args.sparse:
    modules += [source.parent/f"{m}.lean" for m in
                ("FiniteMeetings", "LocalFrontier", "DivisorSecondMoment", "MainBasin",
                 "AdjacentBasin", "SquareBarrier", "SparseSquares", "CompressedSquares", "PeriodicObstruction", "PowerResidues",
                 "DigitObstruction", "PrefixRecoding", "FiniteRecoding", "DyadicTrap",
                 "ReturnArithmetic", "ReturnSeeds", "ReturnDensity", "ReturnPrimeScale", "ReturnLastSource",
                 "OddSquareCuts", "PorousSquares", "RationalScales", "FourScaleReduction",
                 "OrderedScaleReduction", "ThirdScaleReduction", "MoreScaleReduction", "ShortSquareCuts")]
    modules = {p.stem:p.read_text() for p in modules}
    wrapper_name = "SparseRegistered"
    wrapper = f"""module
public import ReturnPrimeScale
public import ReturnLastSource
public import PorousSquares
public import FourScaleReduction
public import OrderedScaleReduction
public import ThirdScaleReduction
public import MoreScaleReduction
public import ShortSquareCuts
public section
open Function
namespace Erdos414
@[expose] {definition}

theorem registered_tail_iff_sparse_pairs :
    (∀ n : ℕ, 200<n → ∃ i j : ℕ, h^[i] n = h^[j] 1) ↔
      (∀ k : ℕ, ∀ r∈OrbitWidth.diagonalPairs k, ∃ i j : ℕ, h^[i] r = h^[j] (r+2)) :=
  OrbitWidth.registered_iff_diagonal_pairs

theorem registered_tail_iff_logarithmic_pairs :
    (∀ n : ℕ, 200<n → ∃ i j : ℕ, h^[i] n = h^[j] 1) ↔
      (∀ k : ℕ, ∀ r∈OrbitWidth.stagePairs k, ∃ i j : ℕ, h^[i] r = h^[j] (r+2)) :=
  OrbitWidth.registered_iff_logarithmic_pairs

theorem registered_tail_iff_periodic_off_logarithmic_tests :
    (∀ n : ℕ, 200<n → ∃ i j : ℕ, h^[i] n = h^[j] 1) ↔
      ∃ d : ℕ, 0<d ∧ ∃ (pattern : ℕ → Prop) (N : ℕ), ∀ x : ℕ, N≤x →
        (∀ j : ℕ, x∉OrbitWidth.stagePairs j) →
        ((∃ i j : ℕ, h^[i] x = h^[j] 1) ↔ pattern (x%d)) :=
  OrbitWidth.registered_iff_periodic_off_selected

theorem registered_tail_iff_periodic_off_arithmetic_bands :
    (∀ n : ℕ, 200<n → ∃ i j : ℕ, h^[i] n = h^[j] 1) ↔
      ∃ d : ℕ, 0<d ∧ ∃ (pattern : ℕ → Prop) (N : ℕ), ∀ x : ℕ, N≤x →
        (∀ j : ℕ, x∉OrbitWidth.diagonalPairs j) →
        ((∃ i j : ℕ, h^[i] x = h^[j] 1) ↔ pattern (x%d)) :=
  OrbitWidth.registered_iff_periodic_off_diagonal

theorem registered_tail_iff_sparse_binary_splits :
    (∀ n : ℕ, 200<n → ∃ i j : ℕ, h^[i] n = h^[j] 1) ↔
      ∃ (recode : Prop → Prop) (_ : Injective recode) (B N : ℕ), ∀ X : ℕ, N≤X →
        (OrbitWidth.badSplits (fun x => ∃ i j : ℕ, h^[i] x = h^[j] 1) recode True 2 B X).card^3≤X :=
  OrbitWidth.registered_iff_sparse_digit_splits 2 Nat.prime_two

theorem registered_tail_iff_sparse_adaptive_binary_blocks :
    (∀ n : ℕ, 200<n → ∃ i j : ℕ, h^[i] n = h^[j] 1) ↔
      ∃ B : ℕ, ∀ T : ℕ, ∃ X : ℕ, T≤X ∧ 4*(OrbitWidth.dyadicLevels X)^3*
        (OrbitWidth.failedPrefixBlocks (fun x => x=0 ∨ ∃ i j : ℕ, h^[i] x = h^[j] 1) 2 B X).card<X :=
  OrbitWidth.registered_iff_sparse_adaptive_blocks 2 Nat.prime_two

theorem registered_tail_iff_computable_binary_certificates :
    (∀ n : ℕ, 200<n → ∃ i j : ℕ, h^[i] n = h^[j] 1) ↔
      ∀ T : ℕ, ∃ X Y : ℕ, T≤X ∧ 2*2^X≤Y ∧ 4*(OrbitWidth.dyadicLevels X)^3*
        (OrbitWidth.failedFiniteBlocks 2 0 X Y).card<X :=
  OrbitWidth.registered_iff_finite_prefix_certificates 2 Nat.prime_two

theorem registered_tail_iff_computable_mixed_prime_certificates :
    (∀ n : ℕ, 200<n → ∃ i j : ℕ, h^[i] n = h^[j] 1) ↔
      ∀ T : ℕ, ∃ X Y : ℕ, T≤X ∧ 4*(OrbitWidth.dyadicLevels X)^3*
        (OrbitWidth.failedAcrossPrimes 0 X Y).card<X :=
  OrbitWidth.registered_iff_mixed_prime_certificates

theorem registered_tail_iff_even_basin_and_four_returns :
    (∀ n : ℕ, 200<n → ∃ i j : ℕ, h^[i] n = h^[j] 1) ↔
      (∀ a : ℕ, 0<a → a%2=0 → ∃ i j : ℕ, h^[i] a = h^[j] 1) ∧
        (∀ J : ℕ, ∃ k : ℕ, J≤k ∧ h^[k] 1%4=0) :=
  OrbitWidth.registered_iff_even_and_four_returns

theorem registered_tail_iff_four_basin_and_odd_escape :
    (∀ n : ℕ, 200<n → ∃ i j : ℕ, h^[i] n = h^[j] 1) ↔
      (∀ a : ℕ, 0<a → a%4=0 → ∃ i j : ℕ, h^[i] a = h^[j] 1) ∧
        (∀ a : ℕ, 0<a → a%2=1 → ∃ k : ℕ, h^[k] a%2=0) :=
  OrbitWidth.registered_iff_four_and_odd_escape

theorem actual_four_returns_iff_paired_tests :
    (∀ J : ℕ, ∃ k : ℕ, J≤k ∧ h^[k] 1%4=0) ↔
      ∀ j : ℕ, OrbitWidth.ReturnSource (h^[j] 1) →
        ∃ k s : ℕ, s%2=1 ∧ h^[k] (OrbitWidth.pairedSeed (h^[j] 1))=2*s^2 :=
  OrbitWidth.main_returns_iff_paired_square_tests

theorem registered_tail_iff_even_and_zero_density_tests :
    (∀ n : ℕ, 200<n → ∃ i j : ℕ, h^[i] n = h^[j] 1) ↔
      (∀ a : ℕ, 0<a → a%2=0 → ∃ i j : ℕ, h^[i] a = h^[j] 1) ∧
      (∀ X : ℕ, ∀ z∈OrbitWidth.pairedSeedsBelow X, ∃ k s : ℕ, s%2=1 ∧ h^[k] z=2*s^2) :=
  OrbitWidth.registered_iff_even_and_sparse_seeds

theorem actual_four_returns_iff_last_doubled_test :
    (∀ J : ℕ, ∃ k : ℕ, J≤k ∧ h^[k] 1%4=0) ↔
      ∀ j : ℕ, OrbitWidth.ReturnSource (h^[j] 1) →
        (∀ k : ℕ, j<k → ¬OrbitWidth.ReturnSource (h^[k] 1)) →
        ∃ t s : ℕ, s%2=1 ∧ h^[t] (OrbitWidth.pairedSeed (h^[j] 1))=2*s^2 :=
  OrbitWidth.main_returns_iff_last_source

theorem actual_four_returns_iff_quadratic_entrances :
    (∀ J : ℕ, ∃ k : ℕ, J≤k ∧ h^[k] 1%4=0) ↔
      (∃ J : ℕ, ∀ k : ℕ, J≤k → h^[k] 1%4=0) ∨
      (∀ J : ℕ, ∃ k : ℕ, J≤k ∧ ∃ s : ℕ, s%2=1 ∧
        (h^[k] 1=2*s^2 ∨ (h^[k] 1=s^2 ∧ s.primeFactorsList.length%2=1))) :=
  OrbitWidth.four_recurrence_iff_entrances 1

theorem registered_tail_iff_even_and_cofinite_return_tests :
    (∀ n : ℕ, 200<n → ∃ i j : ℕ, h^[i] n = h^[j] 1) ↔
      (∀ a : ℕ, 0<a → a%2=0 → ∃ i j : ℕ, h^[i] a = h^[j] 1) ∧
        ∃ B : ℕ, ∀ X : ℕ, ∀ z∈OrbitWidth.pairedSeedsBelow X, B≤z →
          ∃ i s : ℕ, s%2=1 ∧ h^[i] z=2*s^2 :=
  OrbitWidth.registered_iff_cofinite_arithmetic_tests

theorem registered_tail_iff_four_basin_and_odd_square_cuts :
    (∀ n : ℕ, 200<n → ∃ i j : ℕ, h^[i] n=h^[j] 1) ↔
      (∀ a : ℕ, 0<a → a%4=0 → ∃ i j : ℕ, h^[i] a=h^[j] 1) ∧ OrbitWidth.OddCutCertificates :=
  OrbitWidth.registered_iff_four_and_square_cuts

theorem recurrent_four_on_every_positive_orbit_iff_odd_square_cuts :
    (∀ a : ℕ, 0<a → ∀ J : ℕ, ∃ k : ℕ, J≤k ∧ h^[k] a%4=0) ↔ OrbitWidth.OddCutCertificates :=
  OrbitWidth.recurrent_four_iff_odd_escape.trans OrbitWidth.odd_escape_iff_square_cuts

theorem registered_tail_iff_square_cuts_and_reduced_four_basin :
    (∀ n : ℕ, 200<n → ∃ i j : ℕ, h^[i] n=h^[j] 1) ↔
      OrbitWidth.OddCutCertificates ∧ (∀ a : ℕ, 0<a → a%4=0 →
        ¬(a%144=24 ∨ a%144=120) → ∃ i j : ℕ, h^[i] a=h^[j] 1) :=
  OrbitWidth.registered_iff_cuts_and_four_complement

theorem registered_tail_iff_square_cuts_and_ordered_scale_complement :
    (∀ n : ℕ, 200<n → ∃ i j : ℕ, h^[i] n=h^[j] 1) ↔
      OrbitWidth.OddCutCertificates ∧ (∀ a : ℕ, 0<a → a%4=0 →
        ¬(a%144=24 ∨ a%144=120) → (¬∃ u : ℕ, a=4500*u ∧ (4500:ℕ).Coprime u) →
        ∃ i j : ℕ, h^[i] a=h^[j] 1) :=
  OrbitWidth.registered_iff_ordered_scale_complement

theorem registered_tail_iff_square_cuts_and_three_scale_complement :
    (∀ n : ℕ, 200<n → ∃ i j : ℕ, h^[i] n=h^[j] 1) ↔
      OrbitWidth.OddCutCertificates ∧ (∀ a : ℕ, 0<a → a%4=0 →
        ¬(a%144=24 ∨ a%144=120) → (¬∃ u : ℕ, a=4500*u ∧ (4500:ℕ).Coprime u) →
        (¬∃ u : ℕ, a=9000*u ∧ (9000:ℕ).Coprime u ∧ 3∣u.divisors.card) →
        ∃ i j : ℕ, h^[i] a=h^[j] 1) :=
  OrbitWidth.registered_iff_three_scale_complement

theorem registered_tail_iff_square_cuts_and_five_scale_complement :
    (∀ n : ℕ, 200<n → ∃ i j : ℕ, h^[i] n=h^[j] 1) ↔
      OrbitWidth.OddCutCertificates ∧ (∀ a : ℕ, 0<a → a%4=0 →
        ¬OrbitWidth.ThreeScaleClass a → ¬OrbitWidth.FortyEightSixtyClass a →
        ¬OrbitWidth.FortyThousandEightHundredTwentyFourClass a → ∃ i j : ℕ, h^[i] a=h^[j] 1) :=
  OrbitWidth.registered_iff_five_scale_complement

theorem registered_tail_iff_prescribed_cuts_and_five_scale_complement {{k : ℕ}} (hk : 0<k) :
    (∀ n : ℕ, 200<n → ∃ i j : ℕ, h^[i] n=h^[j] 1) ↔
      OrbitWidth.PrescribedShortCuts k ∧ (∀ a : ℕ, 0<a → a%4=0 →
        ¬OrbitWidth.ThreeScaleClass a → ¬OrbitWidth.FortyEightSixtyClass a →
        ¬OrbitWidth.FortyThousandEightHundredTwentyFourClass a → ∃ i j : ℕ, h^[i] a=h^[j] 1) :=
  OrbitWidth.registered_iff_prescribed_cuts_and_five_scale_complement hk

theorem trapped_nine_gives_two_disjoint_even_orbits (u : ℕ)
    (tail : ∀ k : ℕ, let n := h^[k] (9*u); n%2=1 ∧ 9∣n ∧ ¬27∣n) :
    ¬∃ i j : ℕ, h^[i] (18*u)=h^[j] (24*u) :=
  OrbitWidth.nine_trap_disjoint_companions u tail

#print axioms registered_tail_iff_prescribed_cuts_and_five_scale_complement
#print axioms registered_tail_iff_square_cuts_and_five_scale_complement
#print axioms registered_tail_iff_square_cuts_and_three_scale_complement
#print axioms registered_tail_iff_square_cuts_and_ordered_scale_complement
#print axioms registered_tail_iff_square_cuts_and_reduced_four_basin
#print axioms trapped_nine_gives_two_disjoint_even_orbits
#print axioms registered_tail_iff_four_basin_and_odd_square_cuts
#print axioms recurrent_four_on_every_positive_orbit_iff_odd_square_cuts
#print axioms registered_tail_iff_even_and_cofinite_return_tests
#print axioms actual_four_returns_iff_last_doubled_test
#print axioms actual_four_returns_iff_quadratic_entrances
#print axioms actual_four_returns_iff_paired_tests
#print axioms registered_tail_iff_even_and_zero_density_tests
#print axioms registered_tail_iff_four_basin_and_odd_escape
#print axioms registered_tail_iff_even_basin_and_four_returns
#print axioms registered_tail_iff_computable_mixed_prime_certificates
#print axioms registered_tail_iff_computable_binary_certificates
#print axioms registered_tail_iff_sparse_adaptive_binary_blocks
#print axioms registered_tail_iff_sparse_binary_splits
#print axioms registered_tail_iff_periodic_off_arithmetic_bands
#print axioms registered_tail_iff_periodic_off_logarithmic_tests
#print axioms registered_tail_iff_logarithmic_pairs
#print axioms registered_tail_iff_sparse_pairs
end Erdos414
"""
else:
    wrapper_name = "TrillionRegistered"
    modules.append(source.parent/"CoarseTau.lean")
    modules += [source/f"{m}.lean" for m in ("TrillionWindow", "TrillionCore", "TrillionFactors")]
    for prefix in ("TrillionBlock", "TrillionPrimes", "TrillionCounts", "TrillionRoutes"):
        modules += sorted(source.glob(f"{prefix}[0-9]*.lean"))
    modules.append(source/"TrillionAll.lean")
    modules = {p.stem:p.read_text() for p in modules}
    wrapper = f"""module
public import TrillionAll
public section
open Function
namespace Erdos414
@[expose] {definition}

theorem all_positive_through_trillion_meet_one (a : ℕ) (ha : 0<a) (bound : a≤1000850180445) :
    ∃ i j : ℕ, h^[i] a = 1000850181702 ∧ h^[j] 1 = 1000850181702 :=
  OrbitWidth.Trillion.trillion_meets_one a ha bound

#print axioms all_positive_through_trillion_meet_one
end Erdos414
"""
modules[wrapper_name] = wrapper
audit_counts = {"TrillionAll": 2, "TrillionRegistered": 1, "SparseSquares": 7, "CompressedSquares": 5, "PeriodicObstruction": 8, "PowerResidues": 5, "DigitObstruction": 4, "PrefixRecoding": 7, "FiniteRecoding": 11, "DyadicTrap": 7, "ReturnArithmetic": 5, "ReturnSeeds": 6, "ReturnDensity": 5, "ReturnPrimeScale": 5, "ReturnLastSource": 9, "OddSquareCuts": 8, "PorousSquares": 2, "RationalScales": 7, "FourScaleReduction": 6, "OrderedScaleReduction": 7, "ThirdScaleReduction": 4, "MoreScaleReduction": 4, "ShortSquareCuts": 7, "SparseRegistered": 23}
required_axioms = {"propext", "Classical.choice", "Quot.sound"}
# This finite residue equivalence uses only these two standard axioms.
individual_axioms = {"Erdos414.OrbitWidth.twenty_four_class_iff": {"propext", "Quot.sound"}}
with tempfile.TemporaryDirectory() as directory:
    tmp = Path(directory)
    env["LEAN_PATH"] = str(tmp) + os.pathsep + env["LEAN_PATH"]
    # Explicit public/server artifacts keep Lean from mapping private Mathlib files
    # when just the public declarations and tactic bytecode are needed.
    artifacts = {}
    for root in roots:
        if not root.is_dir():
            continue
        for artifact in root.rglob("*.olean"):
            parts = artifact.relative_to(root).with_suffix("").parts
            if not all(part.isidentifier() for part in parts):
                continue
            module = ".".join(parts)
            paths = [str(artifact)]
            server = Path(str(artifact)+".server")
            if server.is_file():
                paths.append(str(server))
            ir = artifact.with_suffix(".ir")
            code = [str(p) for p in (Path(str(ir)+".sig"),ir) if p.is_file()]
            artifacts[module] = [paths,code]
    setup = {"dynlibs": [], "plugins": [], "isModule": True, "importArts": artifacts,
             "options": {"autoImplicit": False, "relaxedAutoImplicit": False}}
    metadata = tmp/"setup.json"
    for index,(name,body) in enumerate(modules.items(),1):
        proof = tmp/f"{name}.lean"
        proof.write_text(body)
        setup["name"] = name
        metadata.write_text(json.dumps(setup))
        result = subprocess.run([lean,"-j1","-s4096","-M4096","-R",tmp,
                                 f"--setup={metadata}", "-o",f"{name}.olean",proof.name],
                                cwd=tmp, env=env, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        if result.returncode:
            raise SystemExit(f"{name} failed\n{result.stdout}")
        if "sorryAx" in result.stdout or "Lean.trustCompiler" in result.stdout:
            raise SystemExit(result.stdout)
        if name in audit_counts:
            audits = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", result.stdout)
            expected = audit_counts[name]
            if len(audits)!=expected or any(set(re.split(r",\s*", axioms.strip()))!=individual_axioms.get(decl, required_axioms)
                                            for decl, axioms in audits):
                raise SystemExit(f"Unexpected axiom audit in {name}\n{result.stdout}")
            print(result.stdout.strip(), flush=True)
        setup["importArts"][name] = [[str(tmp/f"{name}.olean")], []]
        print(f"{index}/{len(modules)} {name}", flush=True)
