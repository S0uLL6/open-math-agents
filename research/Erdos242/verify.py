"""Replay the research modules with pinned Lean and Mathlib. Linux usage:
python verify.py /path/to/formal-conjectures
"""

import argparse
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import tempfile

from ancestor import ancestor_source


MODULES = (
    "DivisorSieve", "LeadingDenominator", "LeastDenominatorCriterion",
    "SecondDenominator", "SecondCriterion", "ModuloSeven", "Residual",
    "ThirdCriterion", "GeneralCriterion", "FourthClasses", "FourthWeight", "FixedOffset", "AllPrimes",
    "AncestorPower", "AllDenominators", "SieveDensity", "LeastDensity",
    "PrimeResidueCover", "PrimeTupleRealization", "JointFactors", "JointLocalSieve",
    "JointCounts", "PairedSieve", "JointEscape", "CompositeProfiles", "CompositeSieve",
    "JointExample", "EulerTruncation", "TruncatedSieveMass", "LargeSieveDenominator", "MovingOffset",
    "AllOffsets", "OffsetBound", "DualOffsets", "DiagonalGap", "ResidualEdge", "MinimalDivisor", "GeneratorFactors",
    "ProductStabilizer", "QuotientStabilizer", "SubgroupFactors", "ThirtyFour",
    "PrimeDualPowers", "InfiniteDualPowers", "SmallGeneratorHits", "SmallHitWeights", "LargeDualDivisor", "ShiftedDualDivisors",
    "InitialWindowBarrier", "OppositeCofactors", "OppositeLocalSieve", "ShiftedLocalSieve", "ShiftedDimension", "OppositeExample",
    "DualWindowBarrier", "ScaledShiftedDivisors", "ScaledShiftedSieve", "ScaledShiftedDimension", "ScaleSix",
)
FC_REVISION = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_REVISION = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal_conjectures", type=Path)
    fc = parser.parse_args().formal_conjectures.resolve()
    source = Path(__file__).resolve().parent
    elan = shutil.which("elan") or str(Path.home() / ".elan/bin/elan")
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    limit = 4 * 1024**3
    resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
    env = dict(os.environ, LEAN_NUM_THREADS="1", OMP_NUM_THREADS="1", MALLOC_ARENA_MAX="1",
               MIMALLOC_ARENA_RESERVE="16384", MIMALLOC_ARENA_EAGER_COMMIT="0",
               MIMALLOC_RESERVE_OS_MEMORY="0")

    def read(*cmd, cwd=fc):
        return subprocess.check_output(cmd, cwd=cwd, env=env, text=True).strip()

    if read("git", "rev-parse", "HEAD") != FC_REVISION:
        raise SystemExit("Unexpected formal-conjectures revision")
    if read("git", "rev-parse", "HEAD", cwd=fc / ".lake/packages/mathlib") != MATHLIB_REVISION:
        raise SystemExit("Unexpected Mathlib revision")
    if (fc / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.33.1":
        raise SystemExit("Unexpected Lean toolchain")
    lean = Path(read(elan, "which", "lean"))
    if "version 4.33.1" not in read(str(lean), "--version"):
        raise SystemExit("Unexpected Lean executable")
    manifest = json.loads((fc / "lake-manifest.json").read_text())
    packages = fc / manifest["packagesDir"]
    roots = [packages / p["name"] / ".lake/build/lib/lean" for p in manifest["packages"]]
    roots.append(fc / ".lake/build/lib/lean")
    modules = {name: ancestor_source(source) if name == "AncestorPower"
               else (source / f"{name}.lean").read_text() for name in MODULES}
    # Module-mode elaboration uses public cached interfaces and compiled tactics.
    # Limit loading to imports requested by Lean; private umbrella imports are unnecessary.
    imports = {}
    for root in roots:
        for artifact in root.rglob("*.olean"):
            parts = artifact.relative_to(root).with_suffix("").parts
            if not all(part.isidentifier() for part in parts):
                continue
            module = ".".join(parts)
            public = [artifact, artifact.with_suffix(".olean.server")]
            code = [artifact.with_suffix(".ir.sig"), artifact.with_suffix(".ir")]
            imports[module] = [[str(p) for p in group if p.is_file()] for group in [public, code]]
    setup = {"isModule": True, "options": {"autoImplicit": False}, "dynlibs": [],
             "plugins": [], "importArts": imports}
    count = 0
    with tempfile.TemporaryDirectory() as directory:
        temp = Path(directory)
        env["LEAN_PATH"] = os.pathsep.join(map(str, [temp, *roots, lean.parents[1] / "lib/lean"]))
        for name, text in modules.items():
            proof = temp / f"{name}.lean"
            proof.write_text(text)
            setup["name"] = name
            metadata = temp / f"{name}.json"
            metadata.write_text(json.dumps(setup))
            artifact = temp / f"{name}.olean"
            run = subprocess.run([str(lean), "-j1", "-s4096", "-M4096",
                                  "-R", str(temp), f"--setup={metadata}", "-o", str(artifact),
                                  str(proof)], cwd=temp, env=env, capture_output=True, text=True)
            print(run.stdout, run.stderr, sep="", end="", flush=True)
            run.check_returncode()
            for theorem in re.findall(r"^#print axioms (\w+)$", text, re.MULTILINE):
                target = re.escape(f"Erdos242Egyptian.{theorem}")
                match = re.search(rf"'{target}' depends on axioms: \[([^\]]*)\]", run.stdout)
                clean = match and {axiom.strip() for axiom in match[1].split(",")} <= ALLOWED_AXIOMS
                if not clean and not re.search(rf"'{target}' does not depend on any axioms", run.stdout):
                    raise SystemExit(f"Missing or unexpected axiom report for {theorem}")
                count += 1
            setup["importArts"][name] = [[str(artifact)], []]
    print(f"Checked {len(modules)} modules and {count} axiom reports on one CPU under 4 GiB.")


if __name__ == "__main__":
    main()
