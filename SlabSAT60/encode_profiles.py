"""Generate the geometric clauses for each of the ten canonical profiles."""

from itertools import combinations, product
from math import gcd
from pathlib import Path


PROFILES = tuple(h for h in product(range(13, 17), repeat=4) if sum(h) == 61 and h <= h[::-1])


def flag(z, side, row, kind):
    return 257 + 32 * z + 16 * side + 2 * row + kind


def cell(x, y, z):
    return 1 + x + 8 * y + 64 * z


def geometric_rules():
    points = list(product(range(4), range(8), range(8)))
    for p, q in combinations(points, 2):
        delta = tuple(v - w for v, w in zip(p, q))
        steps = gcd(*delta)
        for i in range(1, steps):
            u = tuple(w + i * d // steps for w, d in zip(q, delta))
            a, b, c = (cell(x, y, z) for z, y, x in (p, q, u))
            yield (-a, -b, -c), f"n {a-1} {b-1} {c-1}"


def profile_rules(h):
    yield from geometric_rules()
    for z, height in enumerate(h):
        for side in (0, 1):
            for row in range(8):
                cells = [cell(row, j, z) if side else cell(j, row, z) for j in range(8)]
                for omitted in reversed(range(8)):
                    clause = [v for j, v in enumerate(cells) if j != omitted]
                    if height != 16:
                        clause.append(flag(z, side, row, 0))
                    yield clause, f"p {side} {z} {row} {omitted}"
                if height != 16:
                    yield cells + [flag(z, side, row, 1)], f"q {side} {z} {row}"
            if height != 16:
                entries = list(range(0, 16, 2)) + list(range(1, 16, 2))
                for group in combinations(entries, 17 - height):
                    clause = [-flag(z, side, i // 2, i % 2) for i in group]
                    yield clause, "d " + " ".join(str(x) for x in (side, z, *group))


def emit(directory, h):
    name = "".join(map(str, h))
    rules = list(profile_rules(h))
    cnf = directory / f"{name}.cnf"
    with cnf.open("w", encoding="ascii", newline="\n") as f:
        bound = max(abs(x) for clause, _ in rules for x in clause)
        f.write(f"p cnf {bound} {len(rules)}\n")
        f.writelines(" ".join(map(str, clause)) + " 0\n" for clause, _ in rules)
    (directory / f"{name}.rules").write_text(
        "\n".join(rule for _, rule in rules), encoding="ascii", newline="\n"
    )
    return cnf


if __name__ == "__main__":
    import sys

    directory = Path(sys.argv[1])
    directory.mkdir(parents=True, exist_ok=True)
    for h in PROFILES:
        emit(directory, h)
