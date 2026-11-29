"""Extract the published Balog–Wooley dependency into a standalone Lean module."""

from pathlib import Path
import argparse
import subprocess


SOURCE_BLOB = "0be28fbed7b20edb506ac3d40f210be367b33d80"
SOURCE_PATH = "reductions/Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H3.R3.lean"
START = "namespace OMA.PrimorialScreen\n"
END = "\nend OMA.PrimorialScreen\n"
PREAMBLE = """module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.NatAbs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

public section

"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build_dir", type=Path)
    args = parser.parse_args()
    repository = Path(__file__).resolve().parent
    source = subprocess.check_output(
        ["git", "cat-file", "blob", SOURCE_BLOB], cwd=repository, text=True
    )
    start = source.index(START)
    end = source.index(END, start) + len(END)
    provenance = f"-- Original namespace copied from {SOURCE_PATH}, Git blob {SOURCE_BLOB}.\n"
    args.build_dir.mkdir(parents=True, exist_ok=True)
    (args.build_dir / "PrimaryWindowInput.lean").write_text(
        PREAMBLE + provenance + source[start:end]
    )


if __name__ == "__main__":
    main()
