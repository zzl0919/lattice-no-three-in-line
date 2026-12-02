"""Run an independently compiled slabcheck executable over every size-61 profile."""
from concurrent.futures import ThreadPoolExecutor
from itertools import permutations, product
from pathlib import Path
import os
import subprocess
import sys

folder = Path(__file__).resolve().parent
if not __debug__:
    sys.exit("Run this audit with Python assertions enabled.")
executable = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else folder / ('slabcheck.exe' if os.name == 'nt' else 'slabcheck')
profiles = sorted({min(t, t[::-1]) for t in product(range(13, 17), repeat=4) if sum(t) == 61})
assert len(profiles) == 10

def run(profile):
    orders = [o for o in permutations(range(4)) if [profile[z] for z in o] == sorted(profile, reverse=True)]
    def key(order):
        a, b, c, _ = order
        return (2*c == a+b, -abs((2*c-a-b)/(b-a)), b, a)
    order = max(orders, key=key)
    args = [str(executable), ''.join(map(str, order)), *(str(profile[z]) for z in order)]
    actual = subprocess.check_output(args, text=True).strip()
    assert actual.endswith('extendible=0'), actual
    return f'{profile} {actual}'

with ThreadPoolExecutor(max_workers=4) as pool:
    for result in pool.map(run, profiles):
        print(result)
positive = subprocess.check_output([str(executable), '0321', '16', '16', '15', '13'], text=True).strip()
assert positive.endswith('extendible=1'), positive
print('Size-60 positive control', positive)
