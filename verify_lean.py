"""Run every supplied Lean proof with Lean 4.19.0, recording file hashes and axioms."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="path to the Lean executable")
    parser.add_argument("--jobs", type=int, default=2, help="parallel checks for the exact slab bound")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    binary = shutil.which(args.lean)
    if not binary:
        parser.error(f"Cannot locate Lean at {args.lean}")
    prefix = subprocess.check_output([binary, "--print-prefix"], text=True).strip()
    lean = str(Path(prefix) / "bin" / ("lean.exe" if os.name == "nt" else "lean"))
    folder = Path(__file__).resolve().parent
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    print(version, flush=True)
    if "version 4.19.0," not in version:
        sys.exit("This release was tested with Lean 4.19.0.")
    exact = folder / "SlabSAT60"
    files = sorted(file for file in folder.rglob("*.lean") if exact not in file.parents)
    if not files:
        sys.exit("No proof files found.")
    with tempfile.TemporaryDirectory() as directory:
        check_files(files, folder, lean, Path(directory))
    subprocess.run([sys.executable, str(exact / "verify_61.py"), "--lean", lean,
                    "--jobs", str(args.jobs)], check=True)


def check_files(files, folder, lean, cache):
    modules = {file.stem: file for file in files}
    if len(modules) != len(files):
        sys.exit("Two proof files have the same module name.")
    checked = set()
    env = os.environ.copy()
    env["LEAN_PATH"] = str(cache)

    def check(file, stack):
        if file in checked:
            return
        if file in stack:
            sys.exit(f"Import cycle at {file.name}")
        source = file.read_text(encoding="utf-8")
        for clause in re.findall(r"^import ([\w. ]+)$", source, re.M):
            for module in clause.split():
                if module in modules:
                    check(modules[module], stack | {file})
        name = file.relative_to(folder).as_posix()
        print(f"\n{name}  sha256={hashlib.sha256(file.read_bytes()).hexdigest()}", flush=True)
        start = time.monotonic()
        run = subprocess.run([lean, "-j1", "-o", str(cache / (file.stem + ".olean")), file.name],
                             cwd=file.parent, env=env,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             encoding="utf-8", errors="replace")
        print(run.stdout.rstrip(), flush=True)
        if run.returncode or re.search(r"\b(sorryAx|sorry|admit)\b", run.stdout):
            sys.exit(f"Proof check failed for {name}")
        print(f"PASS  {time.monotonic()-start:.1f}s", flush=True)
        checked.add(file)

    for file in files:
        check(file, set())
    print(f"\nAll {len(checked)} proof files passed.", flush=True)
    sat = folder / "SlabSAT63"
    for source in sorted(sat.glob("*.lean.in")):
        print(f"{source.relative_to(folder).as_posix()}  sha256={hashlib.sha256(source.read_bytes()).hexdigest()}", flush=True)
    subprocess.run([sys.executable, str(sat / "verify.py"), "--lean", lean, "--olean-dir", str(cache)],
                   check=True)


if __name__ == "__main__":
    main()
