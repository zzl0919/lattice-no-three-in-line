"""Generate the Lean modules that check each anchored LRAT proof."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import shutil
import subprocess
from encode_profiles import profile_rules


def transform(board, code):
    image = 0
    for i in range(64):
        if (board >> i) & 1:
            x, y = i % 8, i // 8
            if code & 4:
                x, y = y, x
            if code & 1:
                x = 7 - x
            if code & 2:
                y = 7 - y
            image |= 1 << (x + 8 * y)
    return image


def write_cnf(path, clauses):
    with path.open("w", encoding="ascii", newline="\n") as f:
        n = max(abs(v) for clause in clauses for v in clause)
        f.write(f"p cnf {n} {len(clauses)}\n")
        f.writelines(" ".join(map(str, c)) + " 0\n" for c in clauses)


def reps_for(boards):
    return sorted({min(transform(b, g) for g in range(8)) for b in boards})


def profile_text(h):
    return "(" + ",".join(map(str, h)) + ")"


def write_module(directory, name, src):
    (directory / (name + ".lean")).write_text(src.strip() + "\n", encoding="utf-8")


def prepare_profile(directory, h, boards):
    htext = profile_text(h)
    name = "".join(map(str, h))
    z = h.index(16)
    reps = reps_for(boards)
    variables = profile_rules(h)
    metadata = "\n".join(rule for _, rule in variables)
    (directory / f"{name}.rules").write_text(metadata, encoding="ascii")
    base = "AnchoredBase" + name
    write_module(
        directory,
        base,
        f"""
import SlabCertificate61
import SlabSymmetry61

namespace Grid.SlabUpper.Cert61
def rules{name} := readRules (include_str "{name}.rules")
def base{name} := rules{name}.map (Rule61.clause {htext})
theorem valid{name} : rules{name}.all (Rule61.valid {htext}) = true := by native_decide
end Grid.SlabUpper.Cert61
""",
    )
    modules = []
    for j, mask in enumerate(reps):
        label = f"{name}_{j:02d}"
        mod = "Anchor" + label
        write_module(
            directory,
            mod,
            f"""
import {base}
namespace Grid.SlabUpper.Cert61
private def cert := readSlabLRAT "{label}.lrat"

theorem branch{label} : Std.Sat.CNF.Unsat (base{name} ++ fixedAnchor {z} {mask}) :=
  checked_sound cert _ (by native_decide)
end Grid.SlabUpper.Cert61
""",
        )
        modules.append(mod)
    return base, modules


def prepare_cover(directory, h, boards):
    name = "".join(map(str, h))
    z = h.index(16)
    fullrules = profile_rules(h)
    pairs = [(c, r) for c, r in fullrules if all(64 * z < abs(i) <= 64 * (z + 1) for i in c)]
    blockers = [[(64 * z + i + 1) * (-1 if (b >> i) & 1 else 1) for i in range(64)] for b in boards]
    prefix = f"cover{z}"
    write_cnf(directory / (prefix + ".cnf"), [c for c, r in pairs] + blockers)
    (directory / (prefix + ".rules")).write_text("\n".join(r for c, r in pairs), encoding="ascii")
    return prefix


def aggregate(directory, h, reps):
    name = "".join(map(str, h))
    z = h.index(16)
    prefix = f"cover{z}"
    cover_mod = "AnchorCover" + name
    htext = profile_text(h)
    write_module(
        directory,
        cover_mod,
        f"""
import SlabCertificate61
import SlabOrbits61
namespace Grid.SlabUpper.Cert61
private def coverRules := readRules (include_str "{prefix}.rules")
private def cert := readSlabLRAT "{prefix}.lrat"
theorem covers{name} : CoversAnchors {htext} {z} catalog61 :=
  covers_anchors_of_unsat _ _ (by decide) _ coverRules (by native_decide)
    (checked_sound cert _ (by native_decide))
end Grid.SlabUpper.Cert61
""",
    )
    imports = "\n".join(f"import Anchor{name}_{j:02d}" for j in range(len(reps)))
    # Each disjunction arm substitutes the concrete mask before applying its own certificate.
    alternatives = " | ".join(["rfl"] * len(reps))
    cases = "\n".join(
        f"  · exact excludes_anchor_of_unsat _ _ (by decide) _ _ valid{name} branch{name}_{j:02d}"
        for j in range(len(reps))
    )
    write_module(
        directory,
        "G" + name,
        f"""
import {cover_mod}
{imports}
namespace Grid.SlabUpper.Cert61
theorem e{name} : ExcludedProfile {htext} := by
  apply excluded_by_orbit_anchors _ {z} catalog61 reps61 covers{name} orbit_coverage61
  intro m hm
  simp only [reps61, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with {alternatives}
{cases}

#print axioms e{name}
end Grid.SlabUpper.Cert61
""",
    )
    return cover_mod, "G" + name


def prove_unsat(solver, cnf):
    cert = cnf.with_suffix(".lrat")
    run = subprocess.run([solver, "-q", "-n", "--lrat", cnf, cert], capture_output=True)
    if run.returncode != 20 or b"s UNSATISFIABLE" not in run.stdout:
        raise RuntimeError(f"SAT solver failed for {cnf.name}: {run.stdout!r} {run.stderr!r}")
    return cert


def verify_anchored(lean, solver, build, jobs):
    from verify_61 import lean_module

    source = Path(__file__).resolve().parent
    shutil.copyfile(source / "boards16.txt", build / "boards16.txt")
    boards = [
        int(line) for line in (build / "boards16.txt").read_text(encoding="ascii").splitlines()
    ]
    reps = reps_for(boards)
    for mod in ("SlabSymmetry61", "SlabAnchor61", "SlabOrbits61"):
        shutil.copyfile(source / (mod + ".lean"), build / (mod + ".lean"))
        lean_module(lean, build, mod)
    for h in ((15, 15, 15, 16), (15, 15, 16, 15), (16, 14, 15, 16)):
        name = "".join(map(str, h))
        z = h.index(16)
        base, mods = prepare_profile(build, h, boards)
        lean_module(lean, build, base)
        prefix = prepare_cover(build, h, boards)
        cv, merged = aggregate(build, h, reps)
        cnf = build / (prefix + ".cnf")
        cert = prove_unsat(solver, cnf)
        lean_module(lean, build, cv)
        cert.unlink()
        pairs = [c for c, r in profile_rules(h)]

        def check_branch(item):
            j, mod = item
            mask = reps[j]
            units = [[(64 * z + i + 1) * (1 if (mask >> i) & 1 else -1)] for i in range(64)]
            instance = build / f"{name}_{j:02d}.cnf"
            write_cnf(instance, pairs + units)
            proof = prove_unsat(solver, instance)
            lean_module(lean, build, mod)
            proof.unlink()
            instance.unlink()

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for j, _ in enumerate(pool.map(check_branch, enumerate(mods)), 1):
                if j % 10 == 0 or j == len(mods):
                    print(f"{h}: Lean checked {j}/{len(mods)} anchored proofs.", flush=True)
        result = lean_module(lean, build, merged)
        print(result.rstrip(), flush=True)
