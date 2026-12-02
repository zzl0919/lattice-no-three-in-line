# Exact maximum in the 8 × 8 × 4 slab

The maximum is **60** for subsets of the integer points
`{0,…,7} × {0,…,7} × {0,…,3}` with no three distinct points on a common Euclidean line.
The theorem allows every orientation and imposes no symmetry on the configuration.
The final statement combines an explicit 60-point construction with a universal upper bound.
[Final Lean theorem](SlabExact60.lean) · [60-point construction](../Slab60.lean)

## Reproduce the proof

Use Python 3.10 or later, Lean 4.19.0 and the CaDiCaL executable distributed with that Lean release.
From the repository root, run

```sh
python SlabSAT60/verify_61.py
```

If Lean is installed outside the command search path, pass `--lean /path/to/lean`.
The script locates CaDiCaL in the active Lean toolchain, including installations managed by elan.
Use `--cadical /path/to/cadical` to select it explicitly.
Verification performs many SAT searches. Allow about 20 GB of free space for the temporary build.
Use `--jobs 1` to run the case checks sequentially and reduce parallel memory use.
The verifier builds its dependencies from source, generates the finite instances and certificates,
checks them in Lean, and prints the axiom report for `Grid.SlabUpper.slab_exact_60`.

## How 61 points are excluded

Every horizontal layer has eight rows and at most two selected points per row, hence at most 16 points.
Any configuration of more than 60 points contains a 61-point subconfiguration.
If its layer sizes are `(a,b,c,d)`, they add to 61, so their four deficits from 16 add to three.
Reversing the height coordinate identifies a profile with its reversal. This leaves ten possibilities.
[Reduction to ten profiles](../SlabUpper.lean)

| Layer sizes in order of height | Certificate used |
| --- | --- |
| (13,16,16,16) | One SAT refutation |
| (14,15,16,16) | One SAT refutation |
| (14,16,15,16) | One SAT refutation |
| (14,16,16,15) | One SAT refutation |
| (15,14,16,16) | One SAT refutation |
| (15,15,15,16) | 57 cases for a 16-point layer at height 3 |
| (15,15,16,15) | 57 cases for a 16-point layer at height 2 |
| (15,16,14,16) | One SAT refutation |
| (16,13,16,16) | One SAT refutation |
| (16,14,15,16) | 57 cases for a 16-point layer at height 0 |

There is one Boolean variable per grid point. Each forbidden triple contributes a clause
requiring at least one of its three variables to be false. A row or column of a 16-point
layer must contain two selected points. For a layer of size `h < 16`, each row contributes
one deficit marker if it has fewer than two points and a second marker if it is empty.
Exactly `16 − h` markers are active. The same identity holds for the columns.
Lean proves that every configuration with the specified layer sizes satisfies the resulting clauses.
Those implications and a checked refutation suffice to exclude the profile.
[Geometry](SlabGeometry61.lean) · [Deficit identity](Deficit.lean) · [Clause soundness](SlabRules61.lean)

For the three profiles split into 57 cases, a separate refutation checks that a full layer must
match one of the 380 listed planar boards. Lean checks that each listed board is an image of a
representative under a symmetry of the square, and that applying that symmetry to every layer
preserves the geometric hypotheses. Each representative then receives its own refutation.
[Board data](boards16.txt) · [Symmetries](SlabSymmetry61.lean) · [Coverage and exclusion](SlabAnchor61.lean)

## What Lean checks

CaDiCaL supplies LRAT certificates. The Lean standard library's LRAT checker verifies the inference
steps, and its soundness theorem turns a successful check into a proof that the clause set is
unsatisfiable. The script regenerates the certificates when run. The earlier C enumerations remain
independent cross-checks.

Finite Boolean checks use `native_decide`, so the axiom report includes `Lean.ofReduceBool`
and the computation trusts Lean's native evaluation. The witness uses Lean kernel reduction.
[LRAT verification](SlabLRAT61.lean) · [Geometric certificate interface](SlabCertificate61.lean)
