"""Independent integer checks of the five public configurations. Python 3.10+."""
from ast import literal_eval
from itertools import combinations, permutations, product
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent


def fail(message):
    raise ValueError(message)


def lean_points(filename, size):
    source = (HERE / filename).read_text(encoding="utf-8")
    entries = re.findall(r"private def s(\d+) := \(⟨(\d+),(\d+),(\d+)⟩ : Point\) :: s(\d+)", source)
    points = {}
    for i, x, y, z, j in entries:
        if int(j) != int(i) + 1 or int(i) in points:
            fail(f"Broken point list in {filename}")
        points[int(i)] = (int(x), int(y), int(z))
    if set(points) != set(range(size)) or f"private def s{size} : List Point := []" not in source:
        fail(f"Incomplete point list in {filename}")
    return [points[i] for i in range(size)]


def check(label, points, bounds, size):
    if len(points) != size or len(set(points)) != size:
        fail(f"Wrong count in {label}")
    if any(not all(0 <= a < b for a, b in zip(p, bounds)) for p in points):
        fail(f"Coordinate out of bounds in {label}")
    triples = 0
    for a, b, c in combinations(points, 3):
        x, y, z = (b[i] - a[i] for i in range(3))
        u, v, w = (c[i] - a[i] for i in range(3))
        if x*v == y*u and x*w == z*u and y*w == z*v:
            fail(f"Collinear in {label}: {a}, {b}, {c}")
        triples += 1
    print(f"{label}: {size} distinct points in bounds; checked {triples} triples.")


def main():
    check("8x8x4", lean_points("Slab60.lean", 60), (8, 8, 4), 60)
    extension = lean_points("薄层延拓/Extension78.lean", 78)
    lines = (HERE / "薄层延拓/18点精确延拓复算输出.txt").read_text(encoding="utf-8-sig").splitlines()
    masks = literal_eval(next(v.split(": ", 1)[1] for v in lines if v.startswith("Attained with inner layer masks:")))
    outer = literal_eval(next(v.split(": ", 1)[1] for v in lines if v.startswith("Outer points:")))
    inner = {(i % 8, i // 8, z) for z, m in enumerate(masks) for i in range(64) if m >> i & 1}
    if len(inner) != 60 or len(outer) != 18 or inner.union(map(tuple, outer)) != set(extension):
        fail("The conditioned 78-point witness disagrees with the extension verifier")
    check("8x8x8 (60+18)", extension, (8, 8, 8), 78)
    check("8x8x8 (Kudriashov)", lean_points("Cube8Lower94.lean", 94), (8, 8, 8), 94)
    seeds = [(0, 0, 3), (0, 1, 1), (0, 4, 5), (1, 2, 5), (1, 3, 3), (2, 2, 2)]
    symmetric = {tuple(11-v if f else v for v, f in zip(p, flip))
                 for s in seeds for p in permutations(s) for flip in product((False, True), repeat=3)}
    check("12x12x12 (full symmetry)", sorted(symmetric), (12, 12, 12), 176)
    coords = [tuple(map(int, row.split())) for row in
              (HERE / "边长12-194个点.txt").read_text(encoding="utf-8").splitlines()]
    if any(len(p) != 3 for p in coords) or set(coords) != set(lean_points("Cube12.lean", 194)):
        fail("The text coordinates disagree with the Lean witness")
    check("12x12x12", coords, (12, 12, 12), 194)
    selected = set(coords)
    stabilizer = []
    for k, perm in enumerate(permutations(range(3))):
        for mask in range(8):
            image = {tuple(11-p[i] if mask & (1 << j) else p[i] for j, i in enumerate(perm))
                     for p in selected}
            if image == selected:
                stabilizer.append(8*k + mask)
    if stabilizer != [0, 7, 9, 14, 16, 23, 25, 30, 34, 37, 42, 45]:
        fail("Unexpected stabilizer of the 194-point witness")
    print("Preserving cube symmetries of the 194 points:", stabilizer)


if __name__ == "__main__":
    main()
