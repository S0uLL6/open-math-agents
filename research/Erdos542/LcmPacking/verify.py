"""Replay the checked range against the pinned formal-conjectures Mathlib cache."""

import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import tempfile

source = Path(__file__).resolve().parent
fc = Path(sys.argv[1]).resolve()
if (fc / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.33.1":
    raise SystemExit("Expected Lean 4.33.1")
packages = json.loads((fc / "lake-manifest.json").read_text())["packages"]
mathlib = next(package for package in packages if package["name"] == "mathlib")
if mathlib["rev"] != "0df444a360eaa60ab8c11dca51a86af692955474":
    raise SystemExit("Unexpected Mathlib revision")

env = dict(os.environ, LEAN_NUM_THREADS="1", OMP_NUM_THREADS="1", MALLOC_ARENA_MAX="1",
           MIMALLOC_ARENA_RESERVE="16384", MIMALLOC_ARENA_EAGER_COMMIT="0", MIMALLOC_RESERVE_OS_MEMORY="0")
os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
limit = 4 * 1024 ** 3


def cap_memory():
    resource.setrlimit(resource.RLIMIT_AS, (limit, limit))


def lake(*args):
    return subprocess.check_output(["lake", *args], cwd=fc, env=env, text=True).strip()


files = [source / "Packing.lean", source / "Blocks.lean", source / "Loss.lean",
         *sorted(source.glob("Table[0-9]*.lean")), source / "FiniteWindow.lean", source / "FiniteExtension.lean", source / "FiniteExtension1024.lean",
         source / "FiveLevels.lean",
         source / "TenLevels.lean", source / "OddTail.lean", source / "QuotientProfile.lean",
         source / "OddBand.lean", source / "SaturatedBand.lean", source / "DistinctLevels.lean", source / "JointLevels.lean",
         source / "ParityStrip.lean", source / "OddQuotients.lean", source / "HalfLevel.lean",
         source / "BandScores.lean", source / "PairedLevels.lean", source / "SevenOdd.lean", source / "OddMajority.lean",
         source / "PrimeSieve.lean", *sorted(source.glob("PrimeBlock[0-9]*.lean")),
         source / "PrimeTotals.lean", source / "PrimeExample.lean", source / "VacantStrip.lean",
         source / "OptimalTail.lean", source / "ThirdLayer.lean", source / "CoreCriterion.lean",
         source / "OddThirdStrip.lean", source / "AdjustedPrice.lean", source / "OddExtension.lean",
         source / "MixedExtension.lean", source / "FourthLayer.lean", source / "FourthCore.lean",
         source / "SixthLayer.lean", source / "SixthOptimum.lean", source / "SixthCore.lean",
         source / "SixthComponents.lean", source / "SixthTreeScore.lean", source / "SixthPruning.lean",
         source / "EvenSwap.lean", source / "DoubleBlockers.lean", source / "SwapGrid.lean"]
stdlib_imports = sorted({name for file in files
                         for name in re.findall(r"^public import (Mathlib\.[\w.]+)$", file.read_text(), re.M)})
lean = Path(lake("env", "lean", "--print-prefix")) / "bin" / "lean"
libpath = lake("env", "printenv", "LEAN_PATH").split(os.pathsep)

def declaration(contents, name):
    match = re.search(rf"^def {name}\b.*?(?=\n\n)", contents, re.M | re.S)
    if match is None:
        raise SystemExit(f"Missing registered definition {name}")
    return match.group()


def check_statement_file(output):
    root = source.parents[2]
    relative = "reductions/Erdos542.erdos_542.variants.only_two.R1.H3.R1.lean"
    reduction = (root / relative).read_text() if (root / relative).is_file() else subprocess.check_output(
        ["git", "show", f"HEAD:{relative}"], cwd=root, text=True)
    external = (fc / "FormalConjectures/ErdosProblems/542.lean").read_text()
    namespace = re.search(r"^namespace (OMA\.\w+)$", reduction, re.M).group(1)
    named = output / "Registered542Signature.lean"
    definitions = "\n\n".join(declaration(external, name) for name in ("IsLcmFree", "uncovered"))
    h2 = declaration(reduction, "H2")
    assert h2.count("12 ≤ n") == 1
    large_h2 = h2.replace("def H2 ", "def H2Large ", 1).replace("12 ≤ n", "1000000 ≤ n", 1)
    named.write_text(
        "module\npublic import CoreCriterion\npublic import SixthCore\npublic import SixthPruning\npublic import EvenSwap\npublic import DoubleBlockers\npublic import SwapGrid\n\npublic section\nnamespace Erdos542\n" +
        definitions + "\nend Erdos542\n\nnamespace " + namespace + "\n" + h2 + "\n\n" + large_h2 +
        "\nend " + namespace + "\n\ntheorem registered_signature_iff : " + namespace +
        ".H2 ↔ Erdos542Packing.CoreCriterion.coreBound := Erdos542Packing.CoreCriterion.registered_iff_core\n" +
        "#print axioms registered_signature_iff\n"
        "theorem registered_large_signature_iff : " + namespace +
        ".H2Large ↔ Erdos542Packing.FourthCore.largeCoreBound := " +
        "Erdos542Packing.FourthCore.large_registered_iff_core\n" +
        "#print axioms registered_large_signature_iff\n"
        "theorem registered_sixth_signature_iff : " + namespace +
        ".H2Large ↔ Erdos542Packing.SixthCore.largeCoreBound := " +
        "Erdos542Packing.SixthCore.large_registered_iff_core\n" +
        "#print axioms registered_sixth_signature_iff\n"
        "theorem registered_positive_core_iff : " + namespace +
        ".H2Large ↔ Erdos542Packing.SixthPruning.positiveCoreBound := " +
        "Erdos542Packing.SixthPruning.large_registered_iff_positive_core\n" +
        "#print axioms registered_positive_core_iff\n"
        "theorem registered_blocked_core_iff : " + namespace +
        ".H2Large ↔ Erdos542Packing.EvenSwap.blockedCoreBound := " +
        "Erdos542Packing.EvenSwap.large_registered_iff_blocked_core\n" +
        "#print axioms registered_blocked_core_iff\n"
        "theorem registered_double_blocked_core_iff : " + namespace +
        ".H2Large ↔ Erdos542Packing.DoubleBlockers.doubleBlockedCoreBound := "
        "Erdos542Packing.DoubleBlockers.large_registered_iff_double_blocked_core\n"
        "#print axioms registered_double_blocked_core_iff\n"
        "theorem registered_paid_core_iff : " + namespace +
        ".H2Large ↔ Erdos542Packing.SwapGrid.paidCoreBound := "
        "Erdos542Packing.SwapGrid.large_registered_iff_paid_core\n"
        "#print axioms registered_paid_core_iff\n")
    return named


with tempfile.TemporaryDirectory(prefix="erdos542-") as tmp:
    output = Path(tmp)
    stub = output / "Imports.lean"
    stub.write_text("module\n" + "".join(f"public import {name}\n" for name in stdlib_imports))
    setup = json.loads(lake("--no-build", "setup-file", str(stub)))
    env["LEAN_PATH"] = os.pathsep.join([str(output), *(str((fc / path).resolve()) for path in libpath)])
    for path in [*files, check_statement_file(output)]:
        name = path.stem
        local = output / path.name
        if path != local:
            shutil.copyfile(path, local)
        setup["name"] = name
        metadata = output / f"{name}.json"
        metadata.write_text(json.dumps(setup))
        proc = subprocess.run([str(lean), "-j1", "-s4096", "-M4096", "-R", str(output),
                               f"--setup={metadata}", "-o", str(output / f"{name}.olean"), str(local)],
                              cwd=output, env=env, preexec_fn=cap_memory, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if proc.returncode:
            raise SystemExit(f"{name} failed ({proc.returncode})\n{proc.stdout}")
        setup["importArts"][name] = [[str(output / f"{name}.olean")], []]
        expected_audits = {
            "VacantStrip": {f"Erdos542Packing.VacantStrip.{thm}" for thm in
                            ("doubled_balance", "vacancy_balance", "upper_completion")},
            "OptimalTail": {f"Erdos542Packing.OptimalTail.{thm}" for thm in
                            ("admissible", "filled_strip", "attains")},
            "ThirdLayer": {f"Erdos542Packing.ThirdLayer.{thm}" for thm in ("enlarge_valid", "attains", "upper")},
            "CoreCriterion": {"Erdos542Packing.CoreCriterion.registered_iff_core"},
            "OddThirdStrip": {f"Erdos542Packing.OddThirdStrip.{thm}" for thm in ("shared_capacity", "mass_upper")},
            "AdjustedPrice": {"Erdos542Packing.AdjustedPrice.adjusted_price"},
            "OddExtension": {f"Erdos542Packing.OddExtension.{thm}" for thm in
                             ("shared_bound", "high_core", "prime_extensions")},
            "MixedExtension": {"Erdos542Packing.MixedExtension.mixed_core"},
            "FourthLayer": {f"Erdos542Packing.FourthLayer.{thm}" for thm in
                            ("cross_conflict", "fourth_gain", "fifth_paid", "enlarge_valid", "attains", "upper")},
            "FourthCore": {"Erdos542Packing.FourthCore.large_registered_iff_core"},
            "SixthLayer": {f"Erdos542Packing.SixthLayer.{thm}" for thm in
                           ("sixth_gain", "within_six", "conflict_three_six", "conflict_four_six", "same_rough_of_conflict", "two_neighbors_win")},
            "SixthOptimum": {f"Erdos542Packing.SixthOptimum.{thm}" for thm in
                             ("candidate_levels", "attains", "upper", "upper_of_positive_deep")},
            "SixthCore": {"Erdos542Packing.SixthCore.large_registered_iff_core"},
            "SixthComponents": {f"Erdos542Packing.SixthComponents.{thm}" for thm in
                                ("three_degree_at_most_one", "low_bridge_unique", "adj_rank_ne",
                                 "higher_neighbor_unique", "acyclic", "path_length_le_eight",
                                 "reachable_component_card_le", "degree_at_most_two_below_four",
                                 "degree_at_most_three", "reachable_component_card_le_thirteen")},
            "SixthTreeScore": {f"Erdos542Packing.SixthTreeScore.{thm}" for thm in
                               ("component_slice_card", "component_slice_weights_card",
                                "best_by_components", "score_by_components")},
            "SixthPruning": {f"Erdos542Packing.SixthPruning.{thm}" for thm in
                             ("even_core_gain", "completion_deep_mass", "large_core_iff_positive",
                              "large_registered_iff_positive_core", "score_le_after_deleting",
                              "even_core_total", "score_le_odd_core", "large_of_odd_core_margin")},
            "EvenSwap": {f"Erdos542Packing.EvenSwap.{thm}" for thm in
                         ("replacement_gain", "blocker_lcms", "positive_blocker", "blocker_unique",
                          "blocker_of_maximizer", "blocker_factorization",
                          "large_registered_iff_blocked_core", "fourfold_strip_total",
                          "score_le_odd_core_without_blockers")},
            "Registered542Signature": {"registered_signature_iff", "registered_large_signature_iff",
                                       "registered_sixth_signature_iff", "registered_positive_core_iff",
                                       "registered_blocked_core_iff"},
            "HalfLevel": {f"Erdos542Packing.HalfLevel.{thm}" for thm in
                          ("even_deficit", "odd_budget")},
            "BandScores": {f"Erdos542Packing.BandScores.{thm}" for thm in
                           ("core_bounds", "high_bound")},
            "PairedLevels": {f"Erdos542Packing.PairedLevels.{thm}" for thm in
                             ("window_collisions", "pair_conflict", "paired_loss", "coupled_core")},
            "SevenOdd": {"Erdos542Packing.SevenOdd.seven_odd_quotients"},
            "PrimeTotals": {"Erdos542Packing.PrimeSieve.checked_score"},
            "PrimeExample": {f"Erdos542Packing.PrimeExample.{thm}" for thm in
                             ("prime_admissible", "many_high_levels", "prime_totals", "high_prime_mass")},
            "OddMajority": {f"Erdos542Packing.OddMajority.{thm}" for thm in
                            ("far_price", "active_odd_half", "high_odd_mass")},
            "ParityStrip": {f"Erdos542Packing.ParityStrip.{thm}" for thm in
                            ("doubled_strip", "even_excess", "parity_mass")},
            "OddQuotients": {f"Erdos542Packing.OddQuotients.{thm}" for thm in
                             ("active_odd_mass", "active_odd_card", "parity_budget", "odd_support_bound", "four_odd_quotients")},
            "JointLevels": {f"Erdos542Packing.JointLevels.{thm}" for thm in
                            ("strip_capacity", "joint_capacity", "joint_reciprocal", "three_joint_levels")},
            "DistinctLevels": {f"Erdos542Packing.DistinctLevels.{thm}" for thm in
                               ("reciprocal_by_levels", "distinct_quotient_obstruction")},
            "QuotientProfile": {f"Erdos542Packing.QuotientProfile.{thm}" for thm in
                                ("quotient_balance", "quotient_charge", "odd_quotients", "odd_quotient_loss",
                                 "even_quotient_obstruction", "even_quotient_proportion", "counterexample_quotient_growth")},
            "OddBand": {f"Erdos542Packing.OddBand.{thm}" for thm in
                        ("band_card", "band_admissible", "band_mass")},
            "SaturatedBand": {f"Erdos542Packing.SaturatedBand.{thm}" for thm in
                              ("saturated_obstructions", "saturated_below_one")},
            "OddTail": {f"Erdos542Packing.OddTail.{thm}" for thm in
                        ("even_rows", "reciprocal_tail", "odd_tail_obstruction", "odd_tail_card")},
            "Table0511": {"Erdos542Packing.window_511_522"},
            "TenLevels": {"Erdos542Packing.TenLevels.eleventh_reciprocal",
                          "Erdos542Packing.TenLevels.eleventh_loss",
                          "Erdos542Packing.TenLevels.eleventh_obstruction"},
            "FiveLevels": {"Erdos542Packing.sixth_reciprocal", "Erdos542Packing.sixth_loss",
                           "Erdos542Packing.sixth_obstruction"},
            "FiniteWindow": {"Erdos542Packing.reciprocal_12_256", "Erdos542Packing.loss_12_256"},
            "FiniteExtension": {"Erdos542Packing.reciprocal_12_522", "Erdos542Packing.loss_12_522"},
            "FiniteExtension1024": {"Erdos542Packing.reciprocal_12_1024", "Erdos542Packing.loss_12_1024"},
        }
        if name in expected_audits:
            reports = re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", proc.stdout)
            expected = expected_audits[name]
            if {thm for thm, axioms in reports} != expected:
                raise SystemExit(f"Missing audit output\n{proc.stdout}")
            if any(set(re.split(r",\s*", axioms.strip())) - {"propext", "Classical.choice", "Quot.sound"}
                   for thm, axioms in reports):
                raise SystemExit(f"Unexpected axiom\n{proc.stdout}")
            print(proc.stdout.strip())
        print(f"checked {name}", flush=True)
