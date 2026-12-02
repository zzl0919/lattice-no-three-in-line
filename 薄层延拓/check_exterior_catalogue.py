"""Match the Lean catalogue to the labelled four-mask rows from the C census.

Compile verify_cube118.c with -DEXPORT_SLAB_MASKS, then run
    verify_cube118 0 1 > census.txt
    python check_exterior_catalogue.py census.txt
For a split census, pass all of its saved shard output files together.
"""

from collections import Counter
import json
from pathlib import Path
import re
import sys


def main():
    if len(sys.argv) < 2:
        sys.exit("Pass either the complete C output or all shard output files.")
    source = Path(__file__).with_name("ExtCases.lean").read_text(encoding="utf-8")
    literal = source.split("def representatives : List (List Nat) := ", 1)[1]
    literal = literal.split("def orientedRepresentatives", 1)[0]
    expected = Counter(tuple(row) for row in json.loads(literal))
    actual = Counter()
    shards = []
    for name in sys.argv[1:]:
        data = Path(name).read_bytes()
        # Windows PowerShell 5.1 writes redirected console output as UTF-16.
        encoding = "utf-16" if data.startswith((b"\xff\xfe", b"\xfe\xff")) else "utf-8-sig"
        report = "\n".join(data.decode(encoding).splitlines())
        completed = re.findall(r"^Verified all 19 profiles in part (\d+) of (\d+)\.$", report,
                               flags=re.MULTILINE)
        if len(completed) != 1:
            sys.exit(f"No unique completion line in {name}")
        shards.append(tuple(map(int, completed[0])))
        for line in report.splitlines():
            if line.startswith("SLAB "):
                actual[tuple(map(int, line.split()[1:]))] += 1
    count = len(shards)
    if sorted(shards) != [(i, count) for i in range(count)]:
        sys.exit("The shard reports do not give a complete census.")
    if actual != expected:
        sys.exit(f"Only in Lean: {expected-actual}; only in C: {actual-expected}")
    print(f"All {sum(expected.values())} labelled four-mask rows match exactly.")


if __name__ == "__main__":
    main()
