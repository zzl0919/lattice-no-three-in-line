from itertools import combinations, permutations, product
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from full_planes import cube_lines

third = cube_lines()
count = 0
with open(sys.argv[1], 'rb') as reference:
    for a in range(512):
        assert third[a][a] == 0
        for b in range(a):
            data = reference.read(64)
            assert len(data) == 64
            assert third[a][b] == third[b][a] == int.from_bytes(data,'little')
            count += 1
    assert not reference.read()
print(f'Python primitive-direction table equals direct integer cross products on all {count} cube pairs.')
reps = set()
for original in product(range(8),repeat=3):
    orbit = {tuple((7-original[k] if reflections[k] else original[k]) for k in perm)
             for reflections in product((False,True),repeat=3) for perm in permutations(range(3))}
    reps.add(min(orbit))
assert len(reps) == 20
print('All 512 anchor-plane triples belong to the 20 claimed symmetry classes.')
placements = ('120','231','342','240','351','360')
labeled = {tuple(sorted(map(int,p))) for p in placements}
for p in placements:
    m,b,a = map(int,p)
    assert 2*m == a+b and a<m<b
labeled |= {tuple(7-i for i in reversed(t)) for t in labeled}
assert labeled == {t for t in combinations(range(8),3) if 2*t[1] == t[0]+t[2]}
assert all(any(set(t) <= set(h) for t in labeled) for h in combinations(range(8),5))
print('All 56 five-height sets contain one of the 12 progressions, and the six representatives preserve middle/right/left order.')
