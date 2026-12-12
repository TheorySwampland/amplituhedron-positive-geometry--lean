# Actual boundary components

This package extends the independent [A.1 and P1 obstruction](../lean/README.md). It tests the actual four-step chain without assuming that the parents satisfy the defining properties of positive geometry. The [verification log](../../work/Verification.md) records which declarations have actually passed.

The base argument uses the finite sign descriptions that any putative positive geometry must have. Here [Formula](Projection/Formula.lean) gives a polynomial formula in the sixteen chart entries and forty source entries. [Image](Projection/Image.lean) projects away the latter and [Closure](Projection/Closure.lean) propagates semialgebraicity under the real operations. [Lift](Projection/Lift.lean) lifts a selected component to a projective component from the inclusion in the parent real locus and the drop in dimension. The [path](Projection/Path.lean) records both the interior and exterior approaches to the third boundary in the ordinary real topology.

## Checked statement

[ManifoldAtFour](Projection/Minimal.lean) asks only for a twelve-dimensional Euclidean atlas on the interior at the end of every four-step chain. Each [Step](Projection/Path.lean) takes one genuine irreducible component of the projective closure of the preceding real boundary, in dimensions 15, 14, 13 and 12. The child region is fixed by the A.1 operation. There is no requirement of finite signs, normality, orientation, or a rational form in this final test.

* [Image](audit/Image.txt#L149-L158) checks semialgebraicity of the whole chart image and its descendants, using the real projection theorem, with no assumed projection instance. It identifies all four local components on every positive matrix in the given size.
* [positive_flag](audit/Four.txt#L243-L244) lifts this conclusion to actual projective components and gives a twelve-dimensional patch on the last component for every positive matrix.
* [four_open_family](audit/Four.txt#L250-L262) gives both patches and the obstruction in a common open neighborhood of the sample. The [same point](audit/Four.txt#L72-L83) is in the third boundary, the closure of the third interior, the closure of its exterior in the real locus, and the fourth interior.
* [no_open_at_four](audit/Four.txt#L263-L279) excludes the required generic open set even for the single atlas requirement. The theorem has no assumptions. The extension to any fully formalized oriented predicate is stated as an implication with an explicit premise. The original Comparator remains blocked.

## Dependency

This is a separate Lake package. It imports the base library by the relative path `../lean` and [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/e0e414ce57522ba17560057ad0d7f2edab91bf0c) at commit `e0e414ce57522ba17560057ad0d7f2edab91bf0c`. Its [manifest](lake-manifest.json) and the upstream [manifest](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/lake-manifest.json) agree on all nine original packages, including Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. See the [Tau Ceti license](../lean/license/TauCeti-LICENSE), [base dependencies and licenses](../lean/DEPENDENCY.md) and [source review](../../work/Projection.md).

## Restoration

On a separate machine, keep both sibling source directories and the two locked manifests. The base proof can be restored independently. In this directory, a clean checkout can compile dependencies from the locked sources. These commands may take substantial time when upstream artifacts are absent.

```sh
export LEAN_NUM_THREADS=1
elan toolchain install "$(cat lean-toolchain)"
lake exe cache get
lake build Projection.Minimal
lake env lean audit/Image.lean
lake env lean audit/Four.lean
```

The topology and local-ring extensions have separate entry points. On the shared workstation follow [the unit resource instructions](../../ENTRY.md). No whole package build or replay is required to read the saved reports.
