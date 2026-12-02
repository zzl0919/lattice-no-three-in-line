"""Exclude a target assuming a 16-point plane in each coordinate orientation.

Coordinates 0..7, indexed x+8*y+64*z. A bit set in a mask means that the
point is present. All collinearity calculations are over ordinary integers.
"""

import sys
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import gcd


def positions(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def planar_catalogs():
    """Enumerate every planar set of 15 or 16 points with no collinear triple."""
    xy = [(p % 8, p // 8) for p in range(64)]
    third = [[0] * 64 for _ in xy]
    for a, (xa, ya) in enumerate(xy):
        for b, (xb, yb) in enumerate(xy[:a]):
            bits = sum(1 << c for c, (xc, yc) in enumerate(xy)
                       if c != a and c != b and
                       (xb-xa)*(yc-ya) == (yb-ya)*(xc-xa))
            third[a][b] = third[b][a] = bits

    catalogs = {15: [], 16: []}

    def extend(row, selected_points, selected_mask, forbidden):
        if row == 8:
            catalogs[len(selected_points)].append(selected_mask)
            return
        free = [p for p in range(8*row, 8*row+8) if not (forbidden >> p & 1)]
        # At most one row may have one point. All other rows must have two.
        minimum = 1 if len(selected_points) == 2*row else 2
        for size in range(minimum, 3):
            for added in combinations(free, size):
                dead = 0
                if size == 2:
                    dead = third[added[0]][added[1]]
                    if dead & selected_mask:
                        continue
                for p in added:
                    for q in selected_points:
                        dead |= third[p][q]
                extend(row+1, selected_points+added,
                       selected_mask | sum(1 << p for p in added), forbidden | dead)

    extend(0, (), 0, 0)
    return catalogs


def cube_lines():
    """T[a][b] is the mask of all third grid points collinear with a,b."""
    xyz = [(p % 8, (p // 8) % 8, p // 64) for p in range(512)]
    third = [[0] * 512 for _ in xyz]
    for a, u in enumerate(xyz):
        for b, v in enumerate(xyz[:a]):
            delta = tuple(x-y for x, y in zip(u, v))
            divisor = gcd(*delta)
            dx, dy, dz = (i // divisor for i in delta)
            mask = 0
            for sign in (1, -1):
                x, y, z = u
                while 0 <= x < 8 and 0 <= y < 8 and 0 <= z < 8:
                    mask |= 1 << (x+8*y+64*z)
                    x, y, z = x+sign*dx, y+sign*dy, z+sign*dz
            third[a][b] = third[b][a] = mask & ~(1 << a) & ~(1 << b)
    return third


@lru_cache(None)
def plane_positions(axis, level):
    ps = []
    for i in range(64):
        xyz = [i % 8, i // 8]
        xyz.insert(axis, level)
        ps.append(xyz[0] + 8*xyz[1] + 64*xyz[2])
    return ps


def project(mask, axis, level):
    if axis == 2:
        return (mask >> (64*level)) & ((1 << 64)-1)
    return sum(((mask >> p) & 1) << i
               for i, p in enumerate(plane_positions(axis, level)))


@lru_cache(None)
def plane_mask(axis, level):
    return sum(1 << p for p in plane_positions(axis, level))


def prove(TARGET, catalogs=None):
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    if catalogs is None:
        catalogs = planar_catalogs()
    print('Planar slices:', {k: len(v) for k, v in catalogs.items()}, flush=True)
    assert len(catalogs[16]) == 380 and len(catalogs[15]) == 79968
    third = cube_lines()

    def joins(a, b):
        blocked = 0
        for u in a:
            for v in b:
                blocked |= third[u][v]
        return blocked

    @lru_cache(None)
    def lifted(axis, level, flat):
        ps = tuple(plane_positions(axis, level)[i] for i in positions(flat))
        mask = sum(1 << p for p in ps)
        return ps, mask, joins(ps, ps)

    @lru_cache(None)
    def indexed_catalog(size, crossmask):
        index = defaultdict(list)
        for flat in catalogs[size]:
            index[flat & crossmask].append(flat)
        return index

    def check_levels(levels):
        slices = [[lifted(d, levels[d], flat) for flat in catalogs[16]] for d in range(3)]
        bases = [plane_mask(d, levels[d]) for d in range(3)]
        # On either of the two coordinate-plane intersections the bits are fixed.
        cross_masks = [project(bases[(d+1)%3] | bases[(d+2)%3], d,
                               (levels[d]+1)%8) for d in range(3)]
        indexes = [[indexed_catalog(sz, m) for sz in (16, 15)] for m in cross_masks]
        b_by_intersection, c_by_intersection = defaultdict(list), defaultdict(list)
        for item in slices[0]:
            b_by_intersection[item[1] & bases[2]].append(item)
        for item in slices[1]:
            c_by_intersection[item[1] & (bases[0] | bases[2])].append(item)

        def slice_bound(axis, chosen, blocked, get_all):
            cap = 16
            branches = []
            for j in range(8):
                if j == levels[axis]:
                    continue
                must = project(chosen, axis, j)
                cannot = project(blocked, axis, j)
                key = must & cross_masks[axis]
                cap_here = 14
                for sz, table in zip((16, 15), indexes[axis]):
                    options = (s for s in table.get(key, ())
                               if s & must == must and s & cannot == 0)
                    if get_all:
                        options = list(options)
                        if options:
                            cap_here = sz
                            if must.bit_count() < sz:
                                branches.append((len(options), axis, j, options))
                            break
                    elif next(options, None) is not None:
                        cap_here = sz
                        break
                cap += cap_here
            return cap, branches

        def finish(chosen, blocked, depth):
            # If the sum exceeds the target by s, at least one of any s+1
            # slice bounds must be attained.
            offers = []
            for axis in (2, 0, 1):
                cap, groups = slice_bound(axis, chosen, blocked, True)
                if cap < TARGET:
                    return True
                slack = cap - TARGET
                if len(groups) > slack:
                    gs = sorted(groups, key=lambda g: g[0])[:slack+1]
                    offers.append((sum(g[0] for g in gs),gs))
            if not offers:
                return False
            branches[depth] += 1
            groups = min(offers, key=lambda g: g[0])[1]
            for _,axis,j,options in groups:
                for s in options:
                    ps, mask, internal = lifted(axis, j, s)
                    enlarged = chosen | mask
                    dead = blocked | internal | joins(tuple(positions(mask & ~chosen)),
                                                      tuple(positions(chosen)))
                    if not (enlarged & dead) and not finish(enlarged, dead, depth+1):
                        return False
            return True

        compatible = 0
        residual = 0
        for ap, a, ad in slices[2]:
            for bp, b, bd in b_by_intersection[a & bases[0]]:
                ab = a | b
                abd = ad | bd | joins(ap, bp)
                if ab & abd:
                    continue
                for cp, c, cd in c_by_intersection[ab & bases[1]]:
                    if c & abd or ab & cd:
                        continue
                    chosen = ab | c
                    blocked = abd | cd | joins(tuple(positions(ab & ~c)),
                                               tuple(positions(c & ~ab)))
                    assert not chosen & blocked
                    compatible += 1
                    if all(slice_bound(axis, chosen, blocked, False)[0] >= TARGET
                           for axis in (2, 0, 1)):
                        residual += 1
                        assert finish(chosen, blocked, 0), 'unresolved branch'
        print(levels, 'compatible', compatible, 'residual', residual, flush=True)
        return compatible, residual

    branches = Counter()
    counts = [check_levels(lev) for lev in combinations_with_replacement(range(4), 3)]
    print('Total compatible:', sum(n for n, _ in counts))
    print('Cases requiring a further slice:', sum(n for _, n in counts))
    print('Branch counts by depth:', dict(branches))
    print('All cases with a full plane in every orientation are closed for target', TARGET)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run this checker without the -O switch.')
    prove(int(sys.argv[1]) if len(sys.argv)>1 else 119)
