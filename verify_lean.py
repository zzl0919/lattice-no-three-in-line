"""Run every supplied Lean proof with Lean 4.19.0, recording file hashes and axioms."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="path to the Lean executable")
    args = parser.parse_args()
    folder = Path(__file__).resolve().parent
    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    print(version, flush=True)
    if "version 4.19.0," not in version:
        sys.exit("This release was tested with Lean 4.19.0.")
    files = sorted(folder.rglob("*.lean"))
    if not files:
        sys.exit("No proof files found.")
    with tempfile.TemporaryDirectory() as directory:
        check_files(files, folder, args.lean, Path(directory))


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
