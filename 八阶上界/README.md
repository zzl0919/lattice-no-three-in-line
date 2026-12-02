# An exhaustive upper-bound check for the 8 by 8 by 8 no-three-in-line problem

The point set is a subset of the integer lattice cube with coordinates 0 through 7. Three distinct points on any ordinary Euclidean straight line are forbidden. Python 3.10 or later, GCC or Clang, and a little-endian machine are sufficient to run the Python and C source files from any directory. Input catalogues are regenerated locally. No solver, network access, or precomputed data is required.

Run `python verify.py --target 119` to exclude 119 points and prove the upper bound 118. The mode `python verify.py --target 118` checks an upper bound of 117. The mode `python verify.py --target 117` checks an upper bound of 116 with the arithmetic-progression method below. In either mode the final line reports a bound only after all searches have completed. The options `--jobs 4` and `--cc /path/to/clang` control parallelism and the compiler.

## Planar catalogue

An 8 by 8 plane has at most two selected points per row. In a diagram of size 15 or 16, every row therefore contains two points except for at most one singleton. The Python enumerator processes the eight rows in order. At each step it selects every eligible singleton or pair and excludes the grid sites collinear with any selected pair. For a candidate pair in a new row it also checks the sites already chosen. Each legal diagram is reached once, in row order. This gives 79,968 diagrams of size 15 and 380 of size 16.

## When all three orientations have a 16-point plane

Reflect and permute the axes so the three chosen perpendicular planes have levels 0 <= i <= j <= k <= 3. The 20 possible level triples suffice. The Python program enumerates the three planar diagrams, requiring equality on their intersections. It rejects a triple of diagrams whenever their union contains three collinear points. A compatible union fixes the occupied and unoccupied sites in the three specified planes and excludes every other point collinear with a selected pair. There are 49,375 compatible diagram triples after the level reduction.

Bound each remaining parallel slice by 16 if its forced and forbidden sites admit some catalogue diagram of size 16. Otherwise use 15 if a 15-point catalogue diagram is possible, and 14 if neither size is possible. Sum the eight slice bounds in each orientation. A sum below the target closes that case. If the sum exceeds the target by s, at least one of any s+1 chosen slices must attain its upper bound. Branch over all corresponding catalogue diagrams for those slices and repeat. Each branch fixes sites and creates further forbidden points using the exact collinearity test. The program reports an unresolved branch as an error. The cross-check alone can be run as `python full_planes.py 119`.

## When some orientation has no 16-point plane

If this orientation contains k planes of size 15, all remaining planes have size at most 14. The cube has at most 112+k points. A target of 119 requires seven of the eight levels to have size 15. One of the disjoint blocks 0,1,2,3 and 4,5,6,7 then consists entirely of planes of size 15.

The C checker tests such a four-plane pattern by choosing every 15-point diagram in a first plane up to the eight square symmetries. This leaves 10,015 representatives. In the second plane it tries all 79,968 diagrams. To visit subsequent levels it intersects each line through two points at different already chosen heights with the new plane. An integral intersection inside the grid is forbidden. A collinear triple contained in one plane is already excluded by the catalogue. A line crossing the layers meets each layer in at most one point. These two cases cover all forbidden triples.

When filtering a new plane, the checker bounds its capacity by the sum over rows of the smaller of 2 and the number of available sites. It also checks columns. It indexes catalogue diagrams by their exact contents on two rows, then tests each surviving diagram against the whole excluded mask. The two pruning tests preserve every valid choice. A compatible final tuple causes an error with a witness. A completed search prints its processed orbit range and node counts.

For a target of 118, six of the eight levels have size 15. The program checks all 28 choices of six levels. It tests translated, reflected and dilated copies of the four-level shapes (0,1,2,3) and (0,1,2,4), then the two remaining six-level shapes (0,1,2,5,6,7) and (0,1,3,4,6,7). The order supplied to the C checker affects runtime only. Affine changes of the height coordinate preserve Euclidean collinearity. The final coverage check guards against omitting a six-level case.

## The arithmetic-progression check for a target of 117

At least five levels must have size 15 in any orientation with no 16-point plane. Each of the 56 five-element subsets of 0 through 7 contains three heights in arithmetic progression. The wrapper verifies this coverage and enumerates every three-term progression up to reflection of the height coordinate. Their six representatives in increasing order are (0,1,2), (1,2,3), (2,3,4), (0,2,4), (1,3,5), and (0,3,6).

The checker enumerates size-15 diagrams at the midpoint and at one endpoint, then finds every compatible diagram at the other endpoint. The lists of compatible triples are identical under any translation and nonzero scaling of the height coordinate. Each such tuple is tested in all six placements, retaining the actual coordinates of the rest of the cube.

For each unassigned height, intersect every line joining selected points in different assigned planes with that height. Remove the resulting integer sites and compute the row and column capacity of the available cells. Each unknown plane is bounded by the smaller capacity and 15. When the total of these upper bounds and the selected slices is below 117, the tuple is excluded. If the total reaches 117, at least two more levels of size 15 are required beyond the initial three. The program enumerates every admissible size-15 diagram at every remaining height whose bound is 15 and recomputes capacities. Enumerating overlapping cases is harmless. A branch reaching five assigned diagrams with capacity still at least 117 makes the checker stop with an unresolved witness. A successful run therefore excludes the target unconditionally when combined with the three-perpendicular-planes computation.

The optional `Progression.lean` file independently proves in Lean 4.19 that eight natural slice sizes at most 15 and totaling at least 117 force a 3-term progression of 15-point slices. Running `lean Progression.lean` checks this arithmetic bridge using only Std. Its axiom audit lists propext, Classical.choice and Quot.sound. The proof of the unrestricted upper bound also uses the exhaustive Python and C computations above.
