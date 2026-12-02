"""Rebuild the Lean proof that the no-three-in-line maximum of the 8×8×4 slab is 60."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

from encode_profiles import PROFILES, emit


HERE = Path(__file__).resolve().parent
ANCHORED = {"15151516", "15151615", "16141516"}


def find_executable(path, fallback):
    found = shutil.which(str(path or fallback))
    if found is None:
        raise SystemExit(f"Cannot locate {path or fallback}. Pass its executable path explicitly.")
    return Path(found).absolute()


def lean_module(lean, build, module):
    env = dict(os.environ, LEAN_PATH=str(build))
    r = subprocess.run(
        [lean, "-j1", "-o", build / f"{module}.olean", build / f"{module}.lean"],
        cwd=build,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    if r.returncode or "sorryAx" in r.stdout or "uses 'sorry'" in r.stdout:
        raise RuntimeError(f"Lean rejected {module}.\n{r.stdout}\n{r.stderr}")
    return r.stdout


def direct_case(lean, solver, build, h):
    n = "".join(map(str, h))
    cnf = emit(build, h)
    cert = build / f"{n}.lrat"
    process = subprocess.run(
        [solver, "-q", "-n", "--lrat", cnf, cert], capture_output=True, text=True
    )
    if process.returncode != 20 or "s UNSATISFIABLE" not in process.stdout:
        raise RuntimeError(
            f"CaDiCaL did not return UNSAT for {h}.\n{process.stdout}\n{process.stderr}"
        )
    for prefix, template in (("P", "CaseLRAT"), ("G", "CaseGeometry")):
        source = (HERE / f"{template}.lean.in").read_text(encoding="utf-8")
        source = source.replace("@ID@", n).replace("@PROFILE@", ",".join(map(str, h)))
        (build / f"{prefix}{n}.lean").write_text(source, encoding="utf-8")
        output = lean_module(lean, build, prefix + n)
    cert.unlink()
    print(output.rstrip(), flush=True)


def run(lean, solver, build, project, jobs):
    base = [(project / f"{m}.lean", m) for m in ("Slab60", "SlabUpper")]
    base += [(project / "SlabSAT63" / f"{m}.lean.in", m) for m in ("SATBridge", "SATRules")]
    base += [
        (HERE / f"{m}.lean", m)
        for m in ("Deficit", "SlabGeometry61", "SlabRules61", "SlabLRAT61", "SlabCertificate61")
    ]
    for source, module in base:
        shutil.copyfile(source, build / f"{module}.lean")
        lean_module(lean, build, module)
    direct = [h for h in PROFILES if "".join(map(str, h)) not in ANCHORED]
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(lambda h: direct_case(lean, solver, build, h), direct))
    from anchor_checks import verify_anchored

    verify_anchored(lean, solver, build, jobs)
    shutil.copyfile(HERE / "SlabExact60.lean", build / "SlabExact60.lean")
    result = lean_module(lean, build, "SlabExact60")
    if "'Grid.SlabUpper.slab_exact_60' depends on axioms:" not in result:
        raise RuntimeError(f"Missing final axiom report.\n{result}")
    print(result.rstrip(), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", help="path to the Lean 4.19.0 executable")
    parser.add_argument("--cadical", help="path to CaDiCaL with binary LRAT support")
    parser.add_argument("--jobs", default=2, type=int, help="number of parallel case verifications")
    parser.add_argument(
        "--project-root",
        type=Path,
        default=HERE.parent,
        help="directory containing Slab60.lean and SlabSAT63",
    )
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    launcher = find_executable(args.lean, "lean")
    prefix = subprocess.check_output([launcher, "--print-prefix"], text=True).strip()
    suffix = ".exe" if os.name == "nt" else ""
    lean = find_executable(Path(prefix) / "bin" / ("lean" + suffix), "lean")
    adjacent = lean.with_name("cadical" + suffix)
    solver = find_executable(args.cadical or (adjacent if adjacent.is_file() else None), "cadical")
    started = time.monotonic()
    print(subprocess.check_output([lean, "--version"], text=True).strip(), flush=True)
    with tempfile.TemporaryDirectory(prefix="slab60-") as path:
        run(lean, solver, Path(path).resolve(), args.project_root.resolve(), args.jobs)
    print(f"Verified the exact maximum 60 in {time.monotonic()-started:.1f} seconds.", flush=True)


if __name__ == "__main__":
    main()
