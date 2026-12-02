"""Rebuild all catalogues and exhaust both alternatives for the specified target."""
import argparse
import os
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

from full_planes import planar_catalogs, prove

HERE=Path(__file__).resolve().parent

def dihedral_minimum(mask):
    points=[(p%8,p//8) for p in range(64) if mask & (1<<p)]
    swap=[(y,x) for x,y in points]
    return min(sum(1<<((7-x if fx else x) + 8*(7-y if fy else y)) for x,y in pts)
               for pts in (points,swap) for fx in (False,True) for fy in (False,True))

def compiler(explicit):
    choices=[explicit, os.environ.get("CC"), shutil.which("gcc"), shutil.which("clang")]
    choices.extend(parent/"leanenv"/"lean-4.19.0-windows"/"bin"/"clang.exe"
                   for parent in HERE.parents)
    for name in choices:
        if name and (shutil.which(str(name)) or Path(name).is_file()):
            return str(name)
    raise RuntimeError("Pass --cc with a GCC or Clang executable.")

def covers(heights, order):
    shape=sorted(int(z) for z in order)
    a=shape[0]
    shape=[z-a for z in shape]
    for delta in range(1,8):
        for translate in range(8):
            for sign in (1,-1):
                if all(translate+sign*delta*z in heights for z in shape):
                    return True
    return False

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--target",type=int,choices=[117,118,119],default=119,
                    help="exclude this many points, proving the bound target minus one")
    ap.add_argument("--jobs",type=int,default=4)
    ap.add_argument("--cc")
    args=ap.parse_args()
    if not __debug__ or args.jobs<1:
        ap.error("Assertions must be enabled and the job count must be positive.")
    if sys.byteorder!="little":
        ap.error("This checker writes little-endian catalogues for a little-endian host.")
    jobs=min(args.jobs,10015)
    catalogs=planar_catalogs()
    if (len(catalogs[15]),len(catalogs[16]))!=(79968,380):
        raise RuntimeError("unexpected catalogue sizes")
    if len(set(catalogs[15]))!=79968:
        raise RuntimeError("duplicate 15-point diagram")
    reps=sorted({dihedral_minimum(board) for board in catalogs[15]})
    if len(reps)!=10015:
        raise RuntimeError("unexpected orbit count")

    # Without a 16-point plane in one direction, k planes of size 15 give
    # at most 15*k+14*(8-k) = 112+k points in that direction's eight planes.
    k=args.target-112
    ap_orders=["12034567","23140567","34251607","24061537","35172406","36012457"]
    def mirror_normalized(triple):
        return min(tuple(sorted(triple)),tuple(sorted(7-z for z in triple)))
    all_triples={mirror_normalized(t) for t in combinations(range(8),3) if 2*t[1]==t[0]+t[2]}
    accepted={mirror_normalized(tuple(map(int,s[:3]))) for s in ap_orders}
    if accepted!=all_triples:
        raise RuntimeError("missing cube placement of a three-term progression")
    patterns={117:["012"],118:["1203","1204","102567","306417"],119:["1203"]}[args.target]
    all_cases=list(combinations(range(8),k))
    remaining=all_cases.copy()
    with tempfile.TemporaryDirectory() as temp:
        path=Path(temp)
        exe=path/("parallel_planes.exe" if os.name=="nt" else "parallel_planes")
        cmd=[compiler(args.cc),"-O3","-march=native",str(HERE/"parallel_planes.c"),"-o",str(exe)]
        subprocess.run(cmd,check=True)
        for filename,records in (("catalog.bin",catalogs[15]),("representatives.bin",reps)):
            (path/filename).write_bytes(b"".join(struct.pack("<Q",word) for word in records))
        for order in patterns:
            covered=[h for h in remaining if covers(h,order)]
            if not covered:
                continue
            print(f"Parallel height order {order} addresses {len(covered)} height sets.",flush=True)
            ap_mode=args.target==117
            search_order=",".join(ap_orders) if ap_mode else order
            def worker(i):
                lo=10015*i//jobs
                hi=10015*(i+1)//jobs
                result=subprocess.run([str(exe),str(path/"catalog.bin"),
                                       str(path/"representatives.bin"),search_order,str(lo),str(hi)] + ([str(args.target)] if ap_mode else []),
                                      capture_output=True,text=True)
                if result.returncode:
                    raise RuntimeError(result.stdout+result.stderr)
                # Require the normal completion marker as well as a zero exit status.
                if not result.stdout.startswith(f"excluded {search_order} over orbits [{lo},{hi}); counts "):
                    raise RuntimeError("search returned without its completion marker")
                return list(map(int,result.stdout.split(" counts ")[1].split()))
            with ThreadPoolExecutor(jobs) as pool:
                partials=list(pool.map(worker,range(jobs)))
            totals=[sum(col) for col in zip(*partials)]
            labels="visited/remaining for each depth 3..5" if ap_mode else f"counts at depths 2..{len(order)}"
            print(f"All 10,015 orbits covered, {labels}: {totals}",flush=True)
            remaining=[h for h in remaining if h not in covered]
    if remaining:
        raise RuntimeError(f"unresolved sets of {k} high planes: {remaining}")
    print(f"All {len(all_cases)} choices of {k} high planes covered.",flush=True)
    prove(args.target,catalogs)
    print(f"Both alternatives excluded. A399138(8) <= {args.target-1}.",flush=True)

if __name__=="__main__":
    main()
