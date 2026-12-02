"""Compute the exact largest extension of all 60-point slabs in an 8³ cube.

cc -O3 -std=c11 -DEXPORT_SLAB_MASKS verify_cube118.c -o verify_cube118
python verify_exterior.py ./verify_cube118 8
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations, product
from pathlib import Path
import subprocess


def collinear(a, b, c):
    dx, dy, dz = (t-s for s, t in zip(a, b))
    ex, ey, ez = (t-s for s, t in zip(a, c))
    return dx*ey == dy*ex and dx*ez == dz*ex and dy*ez == dz*ey


def exact_extension(planes):
    inside = [(p%8, p//8, z) for z, mask in enumerate(planes)
              for p in range(64) if mask & (1 << p)]
    if len(inside) != 60 or any(collinear(*t) for t in combinations(inside, 3)):
        raise ValueError("Invalid interior configuration")
    pairs = list(combinations(inside, 2))
    outside = [p for p in product(range(8), range(8), range(4, 8))
               if not any(collinear(a, b, p) for a, b in pairs)]
    # Record each forbidden pair or triple at its largest outside index.
    conflicts = [[] for p in outside]
    for i, j in combinations(range(len(outside)), 2):
        if any(collinear(a, outside[i], outside[j]) for a in inside):
            conflicts[j].append(1 << i)
    for i, j, k in combinations(range(len(outside)), 3):
        if collinear(outside[i], outside[j], outside[k]):
            conflicts[k].append((1 << i) | (1 << j))
    best = 0

    def visit(i, chosen):
        nonlocal best
        if chosen.bit_count() + len(outside) - i <= best.bit_count():
            return
        if i == len(outside):
            best = chosen
            return
        if all(chosen & forbidden != forbidden for forbidden in conflicts[i]):
            visit(i+1, chosen | (1 << i))
        visit(i+1, chosen)

    visit(0, 0)
    answer = [p for i, p in enumerate(outside) if best & (1 << i)]
    if any(collinear(*t) for t in combinations(inside + answer, 3)):
        raise ValueError("Extension failed direct triple check")
    return answer


def collect(executable, shard, jobs):
    output = subprocess.check_output([str(executable), str(shard), str(jobs)], text=True)
    if f"Verified all 19 profiles in part {shard} of {jobs}." not in output.splitlines():
        raise ValueError("Incomplete profile search")
    counts = {}
    slabs = []
    for line in output.splitlines():
        if line.startswith("profile "):
            terms = line.split()
            counts[tuple(map(int, terms[1:5]))] = int(terms[8])
        if line.startswith("SLAB "):
            planes = tuple(map(int, line.split()[1:]))
            if len(planes) != 4 or any(not 0 <= m < (1 << 64) for m in planes):
                raise ValueError("Invalid layer masks")
            slabs.append(planes)
    expected_profiles = {min(t, t[::-1]) for t in product(range(12, 17), repeat=4) if sum(t) == 60}
    actual = Counter(tuple(m.bit_count() for m in p) for p in slabs)
    if set(counts) != expected_profiles or any(actual[p] != n for p, n in counts.items()):
        raise ValueError("The exported slabs disagree with the 19 profile counts. Compile with -DEXPORT_SLAB_MASKS.")
    return slabs


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("executable", type=Path)
    cli.add_argument("jobs", type=int, nargs="?", default=4)
    args = cli.parse_args()
    if not 1 <= args.jobs <= 10015:
        cli.error("jobs must be from 1 to 10015")
    executable = args.executable.resolve()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        parts = list(pool.map(lambda i: collect(executable, i, args.jobs), range(args.jobs)))
    slabs = sorted(s for part in parts for s in part)
    if not slabs or len(slabs) != len(set(slabs)):
        raise ValueError("Missing slabs or duplicate labelled slabs")
    print(f"{len(slabs)} labelled slab representatives. Both orientations of each are checked.", flush=True)
    maxima = Counter()
    best = []
    for i, slab in enumerate(slabs, start=1):
        for reflected, planes in enumerate((slab, slab[::-1])):
            extension = exact_extension(planes)
            maxima[len(extension)] += 1
            print(f"{i:2d} reflected={reflected} maximum={len(extension)}", flush=True)
            if len(extension) > len(best):
                best_planes, best = planes, extension
    print("Distribution of all orientation maxima:", sorted(maxima.items()))
    print("Maximum opposite-half extension:", len(best))
    if best:
        print("Attained with inner layer masks:", best_planes)
        print("Outer points:", best)


if __name__ == "__main__":
    main()
