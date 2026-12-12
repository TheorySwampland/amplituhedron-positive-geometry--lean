# Actual boundary components

This package extends the independent [A.1 and P1 obstruction](../lean/README.md). It tests the actual four-step chain without assuming that the parents satisfy the defining properties of positive geometry. The [verification log](../../work/Verification.md) records which declarations have actually passed.

The base argument uses the finite sign descriptions that any putative positive geometry must have. Here [Formula](Projection/Formula.lean) gives a polynomial formula in the sixteen chart entries and forty source entries. [Image](Projection/Image.lean) projects away the latter and [Closure](Projection/Closure.lean) propagates semialgebraicity under the real operations. [Lift](Projection/Lift.lean) lifts a selected component to a projective component from the inclusion in the parent real locus and the drop in dimension. The [path](Projection/Path.lean) records both the interior and exterior approaches to the third boundary in the ordinary real topology.

## Oriented statement for review

[Answer](Projection/Answer.lean) refutes a local coordinate formulation with induced orientations, canonical rational top forms and residues for every dimension of the recursion. The [statement and review notes](CANONICAL.md), [definition audit](audit/Form.txt) and [checked conclusions](audit/Answer.txt#L315-L375) separate this formulation from the independent necessary-condition proof. Both readings of the normality convention have been checked. The shared Comparator still has no formal statement for this problem.

## Projective recursion in all sizes

The [all-size proof](Projection/AllSizes.lean) gives two [closed negative statements](audit/AllSizes.txt#L426-L455) in ordinary real and complex projective spaces. The first retains the real region requirements and their recursion. The second tests just the atlas and its propagation and specifies the region as the range of a total map on the nonnegative Grassmannian. See [the definitions](../lean/Boundary/ProjectiveA1.lean), [the projected sets](../lean/Boundary/ProjectiveTree.lean), the [audit](audit/AllSizes.lean) and the [mathematical correspondence](../../work/ProjectiveA1.md).

## Checked statement

[ManifoldAtFour](Projection/Minimal.lean) asks only for a twelve-dimensional Euclidean atlas on the interior at the end of every four-step chain. Each [Step](Projection/Path.lean) takes one genuine irreducible component of the projective closure of the preceding real boundary, in dimensions 15, 14, 13 and 12. The child region is fixed by the A.1 operation. There is no requirement of finite signs, normality, orientation, or a rational form in this final test.

* [Image](audit/Image.txt#L149-L158) checks semialgebraicity of the whole chart image and its descendants, using the real projection theorem, with no assumed projection instance. It identifies all four local components on every positive matrix in the given size.
* [positive_flag](audit/Four.txt#L243-L244) lifts this conclusion to actual projective components and gives a twelve-dimensional patch on the last component for every positive matrix.
* [four_open_family](audit/Four.txt#L250-L262) gives both patches and the obstruction in a common open neighborhood of the sample. The [same point](audit/Four.txt#L72-L83) is in the third boundary, the closure of the third interior, the closure of its exterior in the real locus, and the fourth interior.
* [no_open_at_four](audit/Four.txt#L263-L279) excludes the required generic open set even for the single atlas requirement. The theorem has no assumptions. The extension to any fully formalized oriented predicate is stated as an implication with an explicit premise. The original Comparator remains blocked.

## The starting pair

[Region](Projection/Region.lean) proves all fields of the initial, unoriented real-region test for every positive matrix at this size. [Continuous](audit/Continuous.txt) verifies compactness and closedness using the quotient topology, [Ordered](audit/Ordered.txt) verifies the homogeneous signs, and [Region](audit/Region.txt) checks the assembled assertion and the full affine chain. The starting pair has the required topological properties even though propagation fails. See the [mathematical account](../../work/Region.md).

## The real assignments

[FullFlag](Projection/Flag.lean) assembles the entire chain, including finite real equations for each component, projective signs for each assigned region and a patch of the expected dimension in each interior. Every point of a child is simultaneously in the closures of the preceding interior and exterior. The [first audit](audit/Descendant.txt) checks the real and semialgebraic operations. The [second audit](audit/Flag.txt#L172-L282) checks the four actual assignments. Only the atlas remains to be tested among the fields of the unoriented region predicate. This argument does not posit successful manifold tests on the first three children. See the [derivation and scope](../../work/Flag.md).

## Dependency

This is a separate Lake package. It imports the base library by the relative path `../lean` and [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/e0e414ce57522ba17560057ad0d7f2edab91bf0c) at commit `e0e414ce57522ba17560057ad0d7f2edab91bf0c`. Its [manifest](lake-manifest.json) and the upstream [manifest](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/lake-manifest.json) agree on all nine original packages, including Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. See the [Tau Ceti license](../lean/license/TauCeti-LICENSE), [base dependencies and licenses](../lean/DEPENDENCY.md) and [source review](../../work/Projection.md).

[Upstream.tsv](audit/Upstream.tsv) records the imported Tau Ceti modules and the exact source and archive hashes checked on this machine. No private cache is needed for a fresh build.

## Restoration

On a separate machine, keep both sibling source directories and the two locked manifests. The base proof can be restored independently. In this directory, a clean checkout can compile dependencies from the locked sources. These commands may take substantial time when upstream artifacts are absent.

```sh
export LEAN_NUM_THREADS=1
elan toolchain install "$(cat lean-toolchain)"
lake exe cache get
lake build Projection.Minimal
lake env lean audit/Image.lean
lake env lean audit/Four.lean
lake build Projection.Joint Projection.Region
lake build Projection.Chain
lake build Projection.Flag
lake build Projection.AllSizes
lake build Projection.Answer
lake build Projection.SignedExample Projection.AnalyticPull
lake env lean audit/Joint.lean
lake env lean audit/Ordered.lean
lake env lean audit/Continuous.lean
lake env lean audit/Region.lean
lake env lean audit/Descendant.lean
lake env lean audit/Flag.lean
lake env lean audit/AllSizes.lean
lake env lean audit/Form.lean
lake env lean audit/Answer.lean
lake env lean audit/Reversal.lean
lake env lean audit/Point.lean
lake env lean audit/Analytic.lean
lake build Projection.Line.Interval
lake env lean audit/Line.lean
lake env lean audit/Interval.lean
```

The topology and local-ring extensions have separate entry points. On the shared workstation follow [the unit resource instructions](../../ENTRY.md). No whole package build or replay is required to read the saved reports.
