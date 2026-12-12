# The four-wall obstruction in a chart

The [main theorem](Boundary/Main.lean) refutes a necessary consequence of A.1 and P1 for Atlas problem 6. The Lean build and the separate [type and axiom audit](audit/Result.txt) both exited successfully. The [status record](../../work/STATE.md) distinguishes the verified import graph from independent extensions.

* `Boundary.open_counterexample` gives an ordinary open neighborhood in the full space of ten by eight real matrices. Every matrix in it has positive ordered maximal minors and violates the tested recursion.
* `Boundary.counterexample_in_every_open` finds such a matrix in each nonempty real Zariski open set.
* `Boundary.generic_failure` refutes the test with the size and matrix quantifiers of the problem. It has no hypotheses. `Boundary.transfer` gives the precise implication that a future formalization of the complete statement must supply.
* The proof uses the relative interior of the whole real locus. It requires neither a normality convention nor an assumption about residues. The original Comparator is blocked and the complete canonical-form axioms have no formal statement in this project.

The [English correspondence](CORRESPONDENCE.md) and [Chinese account](../../work/Correspondence.md) explain what the chart test retains from the projective statement. The [input record](../../input/README.md) identifies the version of the problem, ABL and the paper drafts. The [dependency record](DEPENDENCY.md) covers revisions, the two imported developments and licenses. Files under `../../draft/` are outside Lake's source roots.

## Restoration

On a separate machine with Git and elan, start in this directory with a clean copy of the tracked files. Keep the manifest. Lake resolves the pinned Mathlib revision and inherited packages in it. The project does not need the owner's absolute paths, private repositories, local package overrides or previous build products. The following commands fetch Mathlib’s cache, check the affine proof and print its two audit reports.

```sh
export LEAN_NUM_THREADS=1
elan toolchain install "$(cat lean-toolchain)"
lake exe cache get
lake build Boundary.Main
lake env lean audit/Kernel.lean
lake env lean audit/Result.lean
```

Building `Boundary.Main` builds every import needed by [Kernel.lean](audit/Kernel.lean) and [Result.lean](audit/Result.lean). The audit files expose implicit arguments and print transitive axioms. Compare with [the first 136 declarations](audit/Kernel.txt) and [the 49 checks for the complete affine chain](audit/Result.txt). All reported dependencies are among `propext`, `Classical.choice` and `Quot.sound`. No Atlas challenge module is imported.

## Shared workstation

Here the ignored `.lake/package-overrides.json` selects the existing cache. Follow the current [resource instruction](../../ENTRY.md) and use a single [submission](../../work/check) for a short incremental check, for example `../../work/check lake build Boundary.Flag`. The script already applies the queue lock and thread limit. Check which dependencies remain before submitting. Full rebuilds and large replays are deferred on this workstation.

## Scope

The checked affine conclusion concerns the chart recursion in [Necessary](Boundary/Necessary.lean), with the original quantifiers over matrices, admissible sizes and nonempty real Zariski open sets. [Affine](Boundary/Affine.lean) defines the real interior relative to the entire real locus and selects the complex irreducible components only after taking the real boundary. See [Verification](../../work/Verification.md) for the exact status of the shared Comparator. This project supplies no formal definition of the canonical form and its residues, and does not use an extra normality hypothesis.
