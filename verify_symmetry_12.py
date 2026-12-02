"""Check the maximum and the unique maximizer under all 48 cube isometries.

Python 3.10+ standard library. Enumerates geometric constraints from scratch.
"""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import gcd


def orbit_key(point):
    return tuple(sorted(min(x, 11 - x) for x in point))


def collinear_triples():
    """Visit each lattice line from its first point, following a primitive direction."""
    for direction in product(range(-5, 6), repeat=3):
        if gcd(*direction) != 1 or next(x for x in direction if x) < 0:
            continue
        starts = [range(max(0, -2*d), min(12, 12-2*d)) for d in direction]
        for point in product(*starts):
            if all(0 <= a-d < 12 for a, d in zip(point, direction)):
                continue
            line = []
            while all(0 <= x < 12 for x in point):
                line.append(point)
                point = tuple(a+d for a, d in zip(point, direction))
            yield from combinations(line, 3)


def main():
    keys = list(combinations_with_replacement(range(6), 3))
    ids = {p: keys.index(orbit_key(p)) for p in product(range(12), repeat=3)}
    weights = Counter(ids.values())
    bans = {tuple(sorted({ids[p] for p in t})) for t in collinear_triples()}
    neighbors = [0] * len(keys)
    for edge in bans:
        if len(edge) == 2:
            a, b = edge
            neighbors[a] |= 1 << b
            neighbors[b] |= 1 << a
    singletons = {edge[0] for edge in bans if len(edge) == 1}
    frequencies = Counter()
    winners = []
    maximum = -1

    def visit(available, chosen, count):
        nonlocal maximum, winners
        frequencies[count] += 1
        if count > maximum:
            maximum = count
            winners = []
        if count == maximum:
            winners.append(tuple(keys[i] for i in chosen))
        while available:
            bit = available & -available
            i = bit.bit_length() - 1
            available ^= bit
            if any((a, b, i) in bans for a, b in combinations(chosen, 2)):
                continue
            visit(available & ~neighbors[i], chosen + [i], count + weights[i])

    visit(sum(1 << i for i in range(56) if i not in singletons), [], 0)
    expected = ((0,0,3), (0,1,1), (0,4,5), (1,2,5), (1,3,3), (2,2,2))
    if maximum != 176 or winners != [expected] or sum(frequencies.values()) != 5903:
        raise ValueError((maximum, winners, frequencies))
    print("Feasible invariant point sets:", sum(frequencies.values()))
    print("Maximum:", maximum, "Number of maximizers:", len(winners))
    print("Orbit representatives:", winners[0])


if __name__ == "__main__":
    main()
