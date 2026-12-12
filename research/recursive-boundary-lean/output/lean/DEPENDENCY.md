# Dependency record

This project uses the [Lean toolchain](lean-toolchain) and the exact Mathlib commit used by [the Atlas statement project](https://github.com/ACACIA0047/research-atlas-comparator/blob/e9f369ec3c7d63978e6af2a16a0481c44c794d27/lean/lakefile.toml). The [manifest](lake-manifest.json) fixes the transitive graph. It contains no dependency on any challenge module. Each path override on the build machine was checked against the corresponding Git revision. Overrides are local, ignored and unnecessary on another machine.

## Direct reuse

* [Lean 4.37.0-rc1](https://github.com/leanprover/lean4/tree/v4.37.0-rc1) uses [Apache 2.0](license/Lean-LICENSE). This project does not redistribute toolchain binaries.
* [Mathlib](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8) uses [Apache 2.0](license/Mathlib-LICENSE). The project imports the polynomial, prime spectrum, Krull dimension, topology, real analysis and matrix developments by module.
* [OpenAI math](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Probability/SpanningForest/CauchyBinet.lean) supplies [the determinant expansion](Boundary/CauchyBinet.lean). Its original Lean project uses 4.34.1. The port retains the original namespace, the finite principal-minor proof and the [license](license/OpenAI-LICENSE). It drops the downstream spanning-forest application.
* [Google DeepMind PaperLib](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819) supplies the [sphere obstruction](PaperLib/Topology/BorsukUlam/ORIGIN) and the source of the adapted scalar fraction rules in [Rational](Boundary/Rational.lean). The original toolchain is Lean 4.36.0. [Apache 2.0](PaperLib/LICENSE) applies. The old module sources and their dependencies are represented here by the needed declarations, with source hashes and changes recorded for the sphere proof. No external theory of positive geometries is assumed.
* [Tau Ceti’s Grassmannian comparison](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Topology/Grassmannian/Basic.lean#L204-L232) is adapted in [Grassmannian](Boundary/Grassmannian.lean), originally on 4.36.0. The [Apache-2.0 license](license/TauCeti-LICENSE) is included. This 47-line file specializes the point equivalence to four-planes in real eight-space. The real topology is proved separately from the quotient of frames. This additional comparison is checked in [Trace](audit/Trace.lean). [ComplexPlane](Boundary/ComplexPlane.lean) uses the same rank-at-stalk comparison over the complex numbers. [Embedding](audit/Embedding.lean) checks the latter conversion, including its effect on the underlying row spaces. Both comparisons are outside the main proof’s imports. The optional draft involving real quantifier elimination does not enter any of these checks.

## Source smoothing

[PaperLib’s exponential kernel](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Polynomial/ExpPolynomial/Basic.lean#L793-L869) and [Gaussian smoothing proof](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/TotalPositivity/Density.lean#L65-L134) supply the positivity and convergence in [Smoothing](Boundary/Smoothing.lean). See the [revision, adaptation and file hashes](PaperLib/Analysis/ExpPolynomial/ORIGIN). The [license](PaperLib/LICENSE) is Apache 2.0. The theorem on density of totally positive matrices in the totally nonnegative ones would require constraints on smaller minors. The argument here instead applies the strict Gaussian minor inequality on the right, then uses the maximal-minor Cauchy–Binet expansion. The [independent audit](audit/Interior.txt) includes the transported determinant theorem.

## Locked graph

| Package | Revision | License |
| --- | --- | --- |
| [mathlib](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8) | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` | Apache-2.0 |
| [plausible](https://github.com/leanprover-community/plausible/tree/0d8633efc105d6b15b59a8103614ae0291ee8827) | `0d8633efc105d6b15b59a8103614ae0291ee8827` | Apache-2.0 |
| [LeanSearchClient](https://github.com/leanprover-community/LeanSearchClient/tree/146200e1ecbf7397e361475b5c0905adc5fe0670) | `146200e1ecbf7397e361475b5c0905adc5fe0670` | Apache-2.0 |
| [importGraph](https://github.com/leanprover-community/import-graph/tree/cf947504529b8e2ee114e852133d13e4ac923e9b) | `cf947504529b8e2ee114e852133d13e4ac923e9b` | Apache-2.0 |
| [proofwidgets](https://github.com/leanprover-community/ProofWidgets4/tree/197b8bdfd8bbfea6dff6ac04170a710b231c3aaa) | `197b8bdfd8bbfea6dff6ac04170a710b231c3aaa` | Apache-2.0 |
| [aesop](https://github.com/leanprover-community/aesop/tree/637fdbb8689a3387a82568b07355231f892144d7) | `637fdbb8689a3387a82568b07355231f892144d7` | Apache-2.0 |
| [Qq](https://github.com/leanprover-community/quote4/tree/ad0c9f87cfe7b41b93446472004724a1646a22f4) | `ad0c9f87cfe7b41b93446472004724a1646a22f4` | Apache-2.0 |
| [batteries](https://github.com/leanprover-community/batteries/tree/87486d547af639cb39c01f0d2f8025aa47d7dde1) | `87486d547af639cb39c01f0d2f8025aa47d7dde1` | Apache-2.0 |
| [Cli](https://github.com/leanprover/lean4-cli/tree/c830de39b67d5d447d854a4e390fff9bb0a9c897) | `c830de39b67d5d447d854a4e390fff9bb0a9c897` | [MIT](license/Cli-LICENSE) |

The seven transitive Apache license files have SHA-256 `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4`, the same text as [this Apache license](license/OpenAI-LICENSE). The references to licenses here describe the named inputs alone. No distribution rights are assigned to the private research manuscripts.
