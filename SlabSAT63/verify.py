"""Regenerate and formally verify the Euclidean 8 by 8 by 4 upper bound of 63."""
import argparse
import itertools
import math
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent

def encode(directory):
    """Write the DIMACS input and a typed geometric description of each clause."""
    points = list(itertools.product(range(3), range(8), range(8)))
    def variable(p):
        z, y, x = p
        return 1 + x + 8*y + 64*z
    clauses = []
    rules = []
    for a, b in itertools.combinations(points, 2):
        difference = tuple(x-y for x,y in zip(a,b))
        steps = math.gcd(*difference)
        for i in range(1,steps):
            c = tuple(y+i*v//steps for y,v in zip(b,difference))
            ids = tuple(variable(p) for p in (a,b,c))
            clauses.append(tuple(-k for k in ids))
            rules.append("n " + " ".join(str(k-1) for k in ids))
    for z in range(3):
        for r in range(8):
            for side in (0,1):
                indices = [variable((z,j,r) if side else (z,r,j)) for j in range(8)]
                for omitted in reversed(range(8)):
                    clauses.append(tuple(k for j,k in enumerate(indices) if j!=omitted))
                    rules.append(f"p {side} {z} {r} {omitted}")
    if len(clauses)!=6040:
        raise RuntimeError("unexpected clause count")
    cnf = f"p cnf 192 {len(clauses)}\n" + "".join(
        " ".join(map(str,c))+" 0\n" for c in clauses)
    (directory/"full3.cnf").write_text(cnf, encoding="ascii")
    (directory/"full3.rules").write_text("\n".join(rules), encoding="ascii")

def executable(value,name):
    if value:
        candidate = shutil.which(value) or str(Path(value).resolve())
    else:
        candidate = shutil.which(name)
    if not candidate or not Path(candidate).is_file():
        raise SystemExit(f"Cannot locate {name}; pass its executable explicitly.")
    return Path(candidate).resolve()

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", help="Lean 4.19 executable")
    ap.add_argument("--cadical", help="CaDiCaL with binary LRAT output")
    ap.add_argument("--olean-dir",type=Path,
                    help="reuse already compiled Slab60.olean and SlabUpper.olean")
    args=ap.parse_args()
    lean=executable(args.lean,"lean")
    sibling=lean.with_name("cadical"+lean.suffix)
    cadical=executable(args.cadical or (str(sibling) if sibling.is_file() else None),"cadical")
    start=time.monotonic()
    with tempfile.TemporaryDirectory(prefix="slab63-") as name:
        directory=Path(name)
        environment=os.environ.copy()
        import_dirs=[str(directory)]
        prebuilt=args.olean_dir.resolve() if args.olean_dir else None
        if prebuilt:
            if not all((prebuilt/(s+".olean")).is_file() for s in ("Slab60","SlabUpper")):
                raise SystemExit("--olean-dir must contain Slab60.olean and SlabUpper.olean")
            import_dirs.append(str(prebuilt))
        if environment.get("LEAN_PATH"):
            import_dirs.append(environment["LEAN_PATH"])
        environment["LEAN_PATH"]=os.pathsep.join(import_dirs)
        def compile_module(module):
            subprocess.run([str(lean),"-j1","-o",module+".olean",module+".lean"],
                           cwd=directory,env=environment,check=True)
        if not prebuilt:
            for module in ("Slab60","SlabUpper"):
                shutil.copyfile(HERE.parent/(module+".lean"),directory/(module+".lean"))
                compile_module(module)
        for module in ("SATBridge","SATRules","SATProof"):
            shutil.copyfile(HERE/(module+".lean.in"),directory/(module+".lean"))
        for module in ("SATBridge","SATRules"):
            compile_module(module)
        encode(directory)
        print("Generating an LRAT proof for 6,040 clauses with CaDiCaL.",flush=True)
        r=subprocess.run([str(cadical),"-q","-n","--lrat","full3.cnf","full3.lrat"],
                         cwd=directory,capture_output=True,text=True)
        if r.returncode!=20 or "s UNSATISFIABLE" not in r.stdout:
            raise RuntimeError(f"solver did not return UNSAT: {r.stdout} {r.stderr}")
        print("Checking the geometric clauses and LRAT proof with Lean.",flush=True)
        result=subprocess.run([str(lean),"-j1",str(directory/"SATProof.lean")],cwd=directory,
                              env=environment,capture_output=True,text=True,encoding="utf-8")
        print(result.stdout,end="")
        if result.returncode:
            raise RuntimeError(result.stderr or "Lean rejected the SAT certificate")
        if ("Grid.SlabUpper.slab_upper_63" not in result.stdout or
                "Lean.ofReduceBool" not in result.stdout or "sorryAx" in result.stdout):
            raise RuntimeError("final theorem did not produce its expected axiom audit")
    print(f"Verified the unconditional bound 63 in {time.monotonic()-start:.1f}s.",flush=True)

if __name__=="__main__":
    main()
