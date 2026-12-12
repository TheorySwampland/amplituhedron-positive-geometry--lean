# The four-wall obstruction to recursive positive geometry

For the combined result on **every** positive matrix of the counterexample size, see the sibling [projective package](../projection/README.md), the [final types and axiom lists](../projection/audit/Final.txt#L444-L521) and the [scope of the comparison](../../work/Result.md). This base package can be built independently.

The [principal theorem](Boundary/Atlas6.lean) rules out a necessary consequence of [Atlas problem 6](../../input/06-tree-amplituhedron-positive-geometry.md). At the admissible size $(k,n)=(4,10)$ no nonempty real Zariski open set works, even for the region axioms of [ABL §2.1 and Appendix A.1](https://arxiv.org/abs/1703.04541v2) propagated by P1. All statements below refer to the ordinary real interior in the entire real locus.

* [Boundary.ABL.tree](Boundary/Atlas6.lean) takes the row spaces of $CZ$ for **all** rank-four sources with nonnegative ordered maximal minors. Only the image depends on $Z$. The ambient complex Grassmannian and its real points stay in the original coordinates.
* [Boundary.ABL.Recursive](Boundary/A1.lean) uses the full real subspace topology, homogeneous sign conditions, an unoriented Euclidean atlas and every codimension-one irreducible component of the complex homogeneous closure of the actual boundary. It takes interior and then closure in the child's whole real locus. Dimension is global topological Krull dimension on complex projective points.
* [Boundary.ABL.open_family](audit/Atlas6.txt#L351-L359) gives a neighborhood in all 80 real entries of $Z$. Every matrix there is positive and violates this recursion. [counterexample](audit/Atlas6.txt#L360-L368) finds a witness in **each** nonempty real Zariski open. [no_generic_open](audit/Atlas6.txt#L369-L377) has no hypotheses. The proof does not assert failure for every positive matrix.
* The original quantifier ranges over all admissible sizes, so this one size suffices. [Boundary.ABL.transfer](audit/Atlas6.txt#L378-L382) explicitly states the implication needed for any future full predicate. The [affine theorem](Boundary/Main.lean) also supplies an all-size formulation of the chart test.

The proof forgets orientation and P2. Any positive geometry with the stated real-region and P1 requirements must pass the test before one can impose a canonical form. The [sibling project](../projection/CANONICAL.md) now includes a separate oriented coordinate formulation, with rational top forms, uniqueness and residues. [Comparator 6](../../input/README.md) has status `Blocked`. No comparison against an official Lean declaration was possible.

The separate [projection package](../projection/README.md) removes the need to extract finite signs from a putative positive geometry. It verifies that all four cuts are components independently and rules out just the atlas requirement on the fourth child. It uses a previously published Tau Ceti revision matching this toolchain and every entry of the original dependency graph.

## Proof and audit

The [English correspondence](CORRESPONDENCE.md), [Chinese account](../../work/Correspondence.md), [projective argument](../../work/Projective.md) and [verification record](../../work/Verification.md) map the evidence to the paper. The supplements below have separate imports.

* [TotalImage](Boundary/TotalImage.lean) shows that the real region is exactly the range of the map on all nonnegative source subspaces. [ProductRank](Boundary/ProductRank.lean) proves rank preservation for all sizes with $k\le m\le n$. See [the proof](../../work/Product.md) and [the type of the result](audit/TotalImage.txt#L122-L138).
* [Interior](Boundary/Interior.lean) lifts nearby target planes continuously through each strictly positive source frame. Gaussian smoothing includes the rest of the image in the closure of that interior. The [audit](audit/Interior.txt) also checks the existence of a sixteen-dimensional atlas on the target.
* [ProjectiveEmbedding](Boundary/ProjectiveEmbedding.lean) identifies the complex points with Mathlib's four-plane carrier and proves that their projective image is exactly the common zero set of explicit homogeneous quartics over the integers. The map to projective space is a closed embedding for the topology of homogeneous principal opens. See [Embedding](audit/Embedding.txt).
* [ActualTrace](Boundary/ActualTrace.lean) proves the eight- and twelve-dimensional open patches of the same fourth interior without assuming a successful recursion. The independent [component selection](Boundary/Selection.lean) uses finite sign descriptions of the first four parents, supplied by §2.1 and P1 in the contradiction. See [Trace](audit/Trace.txt).
* [NormalRecursion](Boundary/NormalRecursion.lean) gives an independent failure with the usual A.2 normality convention, using a [non-integrally closed local ring](../../work/Normal.md). See [Normal](audit/Normal.txt). The principal proof makes no normality assumption. Changing which real points survive regularization or passing to a normalization requires a separate analysis.
* [Relaxation](Boundary/Relaxation.lean) checks a change to the fourth real operation alone. Retaining points on twelve-dimensional manifold subsets of the relative interior before taking closure gives a nonempty proper subset of the usual child. See [the exact comparison](audit/Relaxation.txt#L35-L42). This does not decide a modified recursive problem.

## Restoration

On a separate machine with Git and elan, start in this directory with the tracked files. Keep the [manifest](lake-manifest.json). The exact dependencies, ports and licenses are listed in the [dependency record](DEPENDENCY.md). The project does not require an Atlas challenge, the owner's paths, local package overrides, the old research repository or previous build products.

```sh
export LEAN_NUM_THREADS=1
elan toolchain install "$(cat lean-toolchain)"
lake exe cache get
lake build Boundary.Atlas6
lake env lean audit/Atlas6.lean
```

Compare the printed statements and transitive axiom lists with the [raw output](audit/Atlas6.txt). All 36 queries reported only `propext`, `Classical.choice` and `Quot.sound`. The default root [Boundary.lean](Boundary.lean) also imports the older affine result. For the separate reports on another machine, build the library with `lake build Boundary`, then use `lake env lean audit/NAME.lean` for the desired file in [audit](audit/). The source under `../../draft/` is outside the library.

## Shared workstation

The ignored `.lake/package-overrides.json` selects the existing cache. Follow the [resource instruction](../../ENTRY.md) and use one [submission](../../work/check) for a short incremental check, for example `../../work/check lake env lean audit/Atlas6.lean`. The script already applies the queue lock, niceness and thread limit. Full rebuilds and large replays remain deferred here.
