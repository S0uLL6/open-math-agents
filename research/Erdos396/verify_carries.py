"""Replay the Erdos 396 research and check its axiom reports on Linux."""

import argparse
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys


TOOLCHAIN = "leanprover/lean4:v4.33.1"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
MEMORY_BYTES = 4 * 1024**3
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SOURCE_DIR = Path(__file__).resolve().parent


def cached_artifacts(roots):
    modules = {}
    for root in roots:
        for olean in root.rglob("*.olean"):
            parts = olean.relative_to(root).with_suffix("").parts
            if not all(re.fullmatch(r"[^\W\d]\w*'*", name) for name in parts):
                continue
            server = olean.with_suffix(".olean.server")
            objects = [str(olean)] + ([str(server)] if server.is_file() else [])
            ir = [olean.with_suffix(".ir.sig"), olean.with_suffix(".ir")]
            modules.setdefault(".".join(parts), [objects, [str(f) for f in ir if f.is_file()]])
    return modules


def compile_order(sources):
    ordered = []
    seen = set()

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        imports = re.findall(r"^\s*(?:public\s+)?import\s+(\w+)", sources[name].read_text(), re.M)
        for dep in imports:
            if dep in sources:
                visit(dep)
        ordered.append(name)

    for name in sorted(sources.keys() - {"ResearchAudit"}):
        visit(name)
    visit("ResearchAudit")
    return ordered


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal_conjectures", type=Path, help="Pinned checkout with cached Mathlib")
    parser.add_argument("build_dir", type=Path, help="Separate directory for research build outputs")
    parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    parser.add_argument("--lean", type=Path, help="Pinned Lean executable")
    args = parser.parse_args()
    project = args.formal_conjectures.resolve()
    build = args.build_dir.resolve()
    manifest = json.loads((project / "lake-manifest.json").read_text())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    if (project / "lean-toolchain").read_text().strip() != TOOLCHAIN or mathlib["rev"] != MATHLIB:
        parser.error("The Lean or Mathlib pin differs from the registered workspace.")
    cached_mathlib = project / ".lake/packages/mathlib"
    if (cached_mathlib / ".git").exists():
        actual = subprocess.check_output(["git", "-C", cached_mathlib, "rev-parse", "HEAD"], text=True)
        if actual.strip() != MATHLIB:
            parser.error("The cached Mathlib checkout differs from the pinned revision.")
    pinned = Path.home() / ".elan/toolchains" / TOOLCHAIN.replace("/", "--").replace(":", "---") / "bin/lean"
    lean = args.lean or (pinned if pinned.is_file() else Path(shutil.which("lean") or "lean"))
    lean = lean.resolve()
    version = subprocess.check_output([lean, "--version"], text=True)
    if "version 4.33.1," not in version:
        parser.error(f"Unexpected Lean binary: {version.strip()}")
    if build == SOURCE_DIR or build == project:
        parser.error("Use a separate build directory for research artifacts.")
    os.sched_setaffinity(0, {args.cpu})
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY_BYTES, MEMORY_BYTES))
    build.mkdir(parents=True, exist_ok=True)
    subprocess.run([sys.executable, SOURCE_DIR / "replay_primary_input.py", build], check=True)
    sources = {f.stem: f for f in SOURCE_DIR.glob("*.lean")}
    sources["PrimaryWindowInput"] = build / "PrimaryWindowInput.lean"
    order = compile_order(sources)
    roots = sorted(project.glob(".lake/packages/*/.lake/build/lib/lean"))
    roots.append(project / ".lake/build/lib/lean")
    modules = cached_artifacts(roots)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [build, *roots, lean.parents[1] / "lib/lean"])),
               LEAN_NUM_THREADS="1", OMP_NUM_THREADS="1", MIMALLOC_ARENA_RESERVE="16384",
               MIMALLOC_ARENA_EAGER_COMMIT="0", MIMALLOC_RESERVE_OS_MEMORY="0")
    setup = {"dynlibs": [], "plugins": [], "isModule": True, "importArts": modules,
             "options": {"autoImplicit": False, "relaxedAutoImplicit": False}}
    setup_path = build / "carry-replay-setup.json"
    for index, name in enumerate(order, 1):
        setup["name"] = name
        setup_path.write_text(json.dumps(setup, separators=(",", ":")))
        olean = build / f"{name}.olean"
        source = sources[name]
        log = build / f"verify-{name}.log"
        cmd = [lean, "-j1", "-s4096", "-M4096", "-R", source.parent,
               f"--setup={setup_path}", "-o", olean, source]
        with log.open("w") as stream:
            result = subprocess.run(cmd, cwd=build, env=env, stdout=stream, stderr=subprocess.STDOUT)
        if result.returncode:
            print(log.read_text(), file=sys.stderr)
            return result.returncode
        modules[name] = [[str(olean)], []]
        print(f"{index}/{len(order)} {name}", flush=True)
    expected = set(re.findall(r"^#print axioms (\S+)", sources["ResearchAudit"].read_text(), re.M))
    report = (build / "verify-ResearchAudit.log").read_text()
    printed = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report)
    found = {name for name, _ in printed}
    if found != expected or any(set(a.strip() for a in group.split(",")) - ALLOWED_AXIOMS for _, group in printed):
        raise RuntimeError("Unexpected declarations or axioms in the research audit")
    print(f"{len(found)} axiom checks passed, one CPU, hard {MEMORY_BYTES} bytes")
    return 0


if __name__ == "__main__":
    sys.exit(main())
