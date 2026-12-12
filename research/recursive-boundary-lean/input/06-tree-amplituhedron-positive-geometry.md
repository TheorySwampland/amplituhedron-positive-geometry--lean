# 6. Positive geometry of general tree m=4 amplituhedra

[Main comparison table](../hep-th-open-problems-significance-2026-09-28.md#problem-6) · [Review record](../records/a-grade-review-2026-09-29.md)

Current significance reviewed 2026-10-08; [full review](../records/full-current-significance-review-2026-10-08.md#problem-6).

Stable problem ID: 6. Reviewed 2026-09-29. **Well-posedness: Pass after clarification. Precision: A. Open status: Supported open.**

**Specified proposition.** For each pair of integers \(k\ge1\), \(n\ge k+4\), prove that there exists a nonempty real Zariski-open subset \(U_{n,k}\subset\operatorname{Mat}_{n\times(k+4)}\) such that, for every real \(Z\in U_{n,k}\) whose ordered maximal minors are positive, the pair \((X,\mathcal A_{n,k,4}(Z))\) is a positive geometry in the Arkani-Hamed–Bai–Lam sense (§2.1 and Appendix A). Here \(X=\operatorname{Gr}_{\mathbb C}(k,k+4)\), \(\mathcal A=\{\operatorname{rowspan}(CZ):\operatorname{rowspan}(C)\in\operatorname{Gr}_{\ge0}(k,n)\}\subset X(\mathbb R)\), and an orientation is chosen on its interior. In particular, the canonical rational \(4k\)-form is nonzero and unique for this orientation, has only simple poles on the irreducible components of the complex Zariski closure of the Euclidean boundary, and has the recursively prescribed boundary residues, with oriented zero-dimensional residues \(\pm1\).

**Precision A.** The source fixes the complex ambient variety, real semialgebraic region, oriented boundary pairs, singular-boundary conventions, and recursive canonical-form axioms. The displayed existence of \(U_{n,k}\) specifies the intended Zariski-generic quantifier; it does not claim the stronger statement for every positive matrix. Matrix multiplication denotes row spaces, so it is independent of the chosen representative of C.

**Scope: original conjecture / subproblem.** The tree-level version of the original conjecture.

**Existing baseline.** As of **2026-10-08**, tree BCFW tilings and the all-loop extension are available, while the recursive positive-geometry statement remains a distinct conjecture. Galashin's tiling theorem does not prove the canonical-form axioms for every recursive boundary pair. The August 2026 Lagrangian-amplituhedron paper explicitly separates established tilings from conjectural positivity of image tiles and form pushforwards. Positive genus in the natural ambient Grassmannian does not refute the original axioms. [Galashin, Theorem A and §12.4, Theorem 12.10](https://arxiv.org/pdf/2606.03439); [Krovi–Tessler, §§2.2.1 and 2.2.4](https://arxiv.org/html/2608.28561v1); [Koefler–Pavlov–Sinn, §1 and Definition 2.4](https://arxiv.org/html/2601.11142v2).

**Baseline refresh, 2026-11-15.** [Koefler–Pavlov–Sinn, arXiv:2610.27903v2](https://arxiv.org/abs/2610.27903v2), first submitted 20 October 2026 and revised 4 November, proves that the \(m=2\) amplituhedron is a positive geometry, using a Hodge-theoretic criterion that connects the Brown–Dupont framework with the Arkani-Hamed–Bai–Lam definition. The \(m=4\) proposition above is not covered and remains the target; the new criterion is part of the baseline. [Literature status audit](../records/literature-status-audit-2026-11-15.md#baseline-refreshes).

**Pure theoretical physics: Tier 3, upper.** Completes the geometric status of already accessible tree-level scattering data. With tilings already established, the remaining advance concerns the recursive boundary and residue structure; the specified proposition alone neither calculates new amplitudes nor controls loop integration.

**Mathematics: Tier 2, upper.** Establishes the full recursive canonical-form structure for a central semialgebraic family, beyond the known tilings. This is substantial geometric content even though its direct additional scattering information is limited.

**Cross-field contribution.** Connects scattering amplitudes with forms and boundary structures in positive geometry.

**Limits.** Excludes loops, nonplanar amplitudes, and general QFT. Failure of a stronger Hodge genus-zero property does not refute this conjecture.

**Plausible range and confidence.** Physics: Tier 3 upper–Tier 2 lower, medium. Mathematics: Tier 2 lower–upper, medium.

## Well-posedness and open-status check

**Original audit: PASS, with explicit conventions supplied. Grade after audit: A. Status checked: supported-open, 2026-09-29.**

The existing entry identifies a mathematical proposition through its named definition and source; it is not an unspecified proposal to “geometrize amplitudes.” The expanded formulation makes three shorthand conventions visible. The ambient Grassmannian is complex and defined over the reals, while the amplituhedron lies in its real locus. Multiplication by Z acts on row spaces, not on arbitrarily chosen matrix representatives. “Generic” means that, for each integer pair, the assertion holds outside a proper algebraic exceptional set; it does not quantify over every positive matrix.

The relevant orientation belongs to the real interior. Reversing it reverses the canonical form, so uniqueness is for a fixed orientation, not uniqueness of an unsigned form. Boundary means the complex Zariski closure of the Euclidean boundary, with real boundary regions and induced orientations treated recursively. Residues must obey the source’s conventions even where boundary varieties are singular. A rational expression with the expected top-level poles is not by itself the complete theorem. These clarifications are standard-definition expansions, not additional physical assumptions. [Arkani-Hamed–Bai–Lam, v2, 30 July 2017, §2.1 and Appendix A](https://arxiv.org/pdf/1703.04541).

The latest directly relevant status statement located is the revised **17 February 2026** paper of Koefler–Pavlov–Sinn. Its introduction explicitly leaves the general conjecture open. It establishes positive genus for suitable large families in the natural Grassmannian ambient space, but also supplies an example showing that genus zero is not necessary for the original positive-geometry definition. Consequently, its obstruction does not constitute a counterexample to this entry. The dossier should cite v2 rather than v1. [§1 and Definition 2.4](https://arxiv.org/html/2601.11142v2).

A fresh search also located Galashin’s **2 June 2026** preprint. Theorem A, with precise Theorem 12.10, gives all-loop BCFW tilings in momentum-twistor space and corresponding momentum-space statements. This updates the baseline beyond tree tilings. It does not state that all image tiles, all recursive boundary pairs, and their pushed-forward forms satisfy the original axioms. Thus it supplies important geometric information without closing the exact gap evaluated here. [Theorem A, §12.4](https://arxiv.org/pdf/2606.03439).

Searches through the audit date for general amplituhedron positive-geometry proofs and all-loop BCFW claims located no resolution of these remaining axioms. The conclusion is supported-open, not a certification that every possible unpublished proof is absent. The current significance assessment is recorded in the [2026-10-08 full review](../records/full-current-significance-review-2026-10-08.md#problem-6). The fixed theorem excludes claims of new tree-level scattering data, loop canonical-form control, or nonplanar generalization.
