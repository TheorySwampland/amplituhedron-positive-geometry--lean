# The four-wall obstruction in a chart

This is the Lean project for the necessary A.1 and P1 test in Atlas problem 6. The [status record](../../work/STATE.md) identifies the exact checked scope. A source file can be present before its build has succeeded. In particular, a proof of an ingredient does not certify the proposed [main theorem](Boundary/Main.lean).

The [English correspondence](CORRESPONDENCE.md) and [Chinese account](../../work/Correspondence.md) explain what the chart test retains from the projective statement. The [input record](../../input/README.md) identifies the version of the problem, ABL and the paper drafts. The [dependency record](DEPENDENCY.md) covers revisions, the two imported developments and licenses. Files under `../../draft/` are outside Lake's source roots.

## Restoration

On a separate machine with Git and elan, start in this directory with a clean copy of the tracked files. Keep the manifest. Lake resolves the pinned Mathlib revision and inherited packages in it. The project does not need the owner's absolute paths, private repositories, local package overrides or previous build products. For example, the following commands fetch Mathlib's cache and check two small modules.

```sh
export LEAN_NUM_THREADS=1
elan toolchain install "$(cat lean-toolchain)"
lake exe cache get
lake build Boundary.Generic Boundary.Sample
```

A build of one module also builds the imports it needs. To check the local ingredients independently, first build the modules imported by [Kernel.lean](audit/Kernel.lean), then run `lake env lean audit/Kernel.lean`. The import list is explicit. The audit prints the statements with implicit binders exposed and reports the transitive axioms of each theorem. The dependencies and the proof project contain no import of an Atlas challenge.

## Shared workstation

Here the ignored `.lake/package-overrides.json` selects the existing cache. Follow the current [resource instruction](../../ENTRY.md) and use a single [submission](../../work/check) for a short incremental check, for example `../../work/check lake build Boundary.Flag`. The script already applies the queue lock and thread limit. Check which dependencies remain before submitting. Full rebuilds and large replays are deferred on this workstation.

## Scope

The proposed conclusion concerns the chart recursion in [Necessary](Boundary/Necessary.lean), with the original quantifiers over matrices, admissible sizes and nonempty real Zariski open sets. [Affine](Boundary/Affine.lean) defines the real interior relative to the entire real locus and selects the complex irreducible components only after taking the real boundary. See [Verification](../../work/Verification.md) for the exact status of the shared Comparator. This project supplies no formal definition of the canonical form and its residues, and does not use an extra normality hypothesis.
