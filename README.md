# No three collinear lattice points in small three-dimensional boxes

Computational research note · 3 December 2026 · [中文全文](结果与证明.md)

Let M(a,b,c) be the largest cardinality of a subset of the integer box with coordinates from zero to a−1, b−1 and c−1 in which no three distinct points lie on a Euclidean line. Write M(n) for M(n,n,n). All geometric tests use integer coordinates.

| Domain | Result | Evidence |
| --- | --- | --- |
| 12³, invariant under all 48 coordinate permutations and reflections combined | Maximum **176**, with **exactly one** maximizing point set in the fixed coordinates | Lean proves the upper bound, attainment and uniqueness. Finite checks use native evaluation. A separate Python enumeration finds 5,903 legal invariant sets, including the empty set. |
| 12³, unrestricted | **M(12) ≥ 194** | Explicit coordinates, a Lean kernel proof and a direct check of all 1,198,144 unordered triples. The unrestricted maximum remains open in the sources reviewed. |
| 8 × 8 × 4, unrestricted | **M(8,8,4) = 60** | A Lean kernel proof of the construction. Two C searches independently exclude 61 across all ten layer profiles up to reversal. |
| 8³, unrestricted | **94 ≤ M(8) ≤ 116** | The lower witness is Kudriashov's published 94-point configuration. The upper bound uses a complete Python/C search. Lean checks supporting reductions. |

The 194-point example also implies that every unrestricted maximizer at side 12 loses at least one cube symmetry. The statement quantifies over all maximizing sets even though their common size is unknown.

Exactly 12 of the cube's 48 isometries preserve the given 194-point example. Lean checks every cell under each transformation and identifies the preserving transformations individually. A separate theorem identifies the coordinates in this calculation point for point with those in the no-three-collinear proof. [Stabilizer proof](Symmetry194.lean) · [Witness identity](WitnessIdentity.lean)

## How the bounds are proved

The 48-element group acts on the 12³ points with 56 orbits. A fully invariant set selects whole orbits. A concrete collinear triple certifies each of 769 incompatible orbit pairs. Among the 11,512 subsets surviving these pair constraints, only two exceed 176 points. Both contain the collinear points (0,10,10), (2,6,6) and (3,4,4). Additional triples eliminate 38 of the 39 remaining candidates of size 176. The sole survivor has orbit representatives (0,0,3), (0,1,1), (0,4,5), (1,2,5), (1,3,3), (2,2,2). The formal theorem checks the 48 concrete transformations and equality of membership at every cell. [Formal proof](FullCube12.lean) · [Independent enumeration](verify_symmetry_12.py)

In the four-layer box a plane contains at most 16 points, two per row. A 61-point set would therefore have only three vacant slots relative to four full planes. This leaves ten ordered profiles up to reversing the layers. Enumerate the dense planar diagrams, then forbid the intersections of lines through previously selected pairs with each next plane. Every profile fails. A 60-point example has layer counts 16, 13, 15, 16. [Slab proof](四层长方体.md) · [Formal reduction](SlabUpper.lean)

**Exact extension with a saturated half.** If one four-layer half of an 8³ cube holds 60 points, its opposite half holds at most **18**. This gives a sharp **conditional maximum of 78**. Enumerating the 19 possible profiles of the inner half yields 12 representatives. Testing both vertical orientations of each leaves ten cases with outer maximum 16, ten with maximum 17 and four with maximum 18. The 78-point witness uses exactly 60 inside and 18 outside. Lean verifies its geometry and those counts. The exhaustive classification of the half-boxes uses C. [Extension calculation](薄层延拓/薄层推出118.md) · [78-point witness in Lean](薄层延拓/Extension78.lean) · [Numerical output](薄层延拓/18点精确延拓复算输出.txt)

For each of the 24 oriented interiors, Lean also proves that **every** compatible legal set has at most 18 exterior points. The 12 labelled entries were matched bit for bit, with multiplicity, to the output of the C census; no equivalence under rotations was needed for this comparison. Coverage of all possible 60-point interiors by the C census is the remaining external step. [Formal exterior bound](薄层延拓/ExtCases.lean) · [Catalogue comparison](薄层延拓/check_exterior_catalogue.py)

For a 117-point set in the 8³ cube, either all three coordinate directions have a 16-point plane, or some direction has none. The first case gives 49,375 compatible arrangements of three perpendicular full planes after symmetry reduction. Capacity bounds followed by branching eliminate them. In the second case at least five planes have 15 points, since eight planes of size 14 give only 112. Five of the eight heights must contain a three-term arithmetic progression. The search enumerates 124,884,522 placements of three equally spaced dense planes, counting their six possible height patterns. It examines 462,009,837 fourth-plane placements and eliminates all of them. A set of more than 117 points could be restricted to exactly 117. [Algorithm and completeness argument](八阶上界/README.md) · [Reference output](八阶上界/复算输出.txt)

## Reproduce

Use Lean 4.19.0 with its standard library, Python 3.10+ and GCC or Clang. Run the following from the extracted directory. The Lean runner compiles local dependencies into a temporary directory, prints each source hash and displays the reported axioms. The target-117 checker requires a little-endian machine.

```sh
python verify_lean.py
python verify_witnesses.py
python verify_symmetry_12.py
cc -O3 -std=c11 verify_slab4.c -o slab
./slab
cc -O3 -std=c11 四层独立复查/slabcheck.c -o slab-audit
python 四层独立复查/run_slab_audit.py ./slab-audit
python 八阶上界/verify.py --target 117
cc -O3 -std=c11 -DEXPORT_SLAB_MASKS 薄层延拓/verify_cube118.c -o extensions
python 薄层延拓/verify_exterior.py ./extensions 4
```

To match the 12 interior masks used by Lean to the complete C census, run `./extensions 0 1 > census.txt` and then `python 薄层延拓/check_exterior_catalogue.py census.txt`. The comparison includes all four masks in each row and their multiplicities.

Use `python verify_lean.py --lean /absolute/path/to/lean` or pass `--cc /absolute/path/to/clang` to the target-117 verifier when needed. On Windows, give the compiled programs an `.exe` suffix in both commands. [194-point coordinates](边长12-194个点.txt) · [Verification log](验证记录.txt)

The Lean runner also regenerates an LRAT certificate with CaDiCaL (distributed with Lean 4.19.0) and checks it against the geometric constraints. This gives a standalone formal proof of the weaker slab bound **M(8,8,4) ≤ 63**. The geometric argument needs only the fact that 64 points force each of the first three consecutive planes to be full. The exact upper bound of 60 uses the ten-case enumeration. [Certificate generator](SlabSAT63/verify.py)

## Interpretation and prior work

Pór and Wood established quadratic-order growth in the side length. Their elementary ceiling 2n² gives 128 at side 8. Using the published lower bound of 94, the gap between those two bounds is 34. Replacing 128 with 116 leaves a gap of 22. Neither the general order of growth nor the existing 94-point lower bound changes. [Pór and Wood, Algorithmica (2007)](https://doi.org/10.1007/s00453-006-0158-9)

Kudriashov's September 2026 preprint gives cube witnesses up to side 11, including 94 at side 8 and 164 at side 11. His project also used full and near-full planes to bound side 7. Its published symmetry tables cover sides through 11. The existing 164-point example embeds in side 12. Comparing 194 with that embedding gives 30 additional points, across two different box sizes. The public sources reviewed on 3 December 2026 did not establish an earlier same-size record against which to measure the improvement at side 12. Priority for the numerical results in this note is open to correction. [Preprint and ancillary files](https://arxiv.org/abs/2609.25133) · [Archived witnesses](https://doi.org/10.5281/zenodo.22271375) · [Symmetry data](https://github.com/iwasborninbali/a399138-witnesses/tree/d8b4e9f6e1734c02d4abfd3c6b498ac7e1023bcd/strata) · [Prior full-plane work](https://github.com/iwasborninbali/oeis-A399138/blob/267d694c1d5f2e694b9d9242bfc76c3f6665445d/PRIOR-ART.md)

The research, text and verification software for this note were prepared with OpenAI Codex. The release is a public computational research note for independent scrutiny. It has not undergone external peer review. The trust boundary for native Lean evaluations includes the Lean compiler. The end-to-end 116 and slab-optimality claims also rely on the stated exhaustive algorithms and their implementations.
