# Recorded Lean verification

The final integrated check **passed**, with process exit code zero. Its nine
selected declarations comprise four conditional bounded reductions, three terminal
graph implications, and two numerical-profile declarations.

Eight declarations use exactly `propext`, `Classical.choice`, and `Quot.sound`.
`eleven_anchor_profiles_length` uses no axioms. No selected declaration depends on
`sorryAx` or an additional axiom. Read each theorem's type beside its axiom output:
the explicit case-proof parameters of the bounded reductions remain assumptions.

## Main evidence

| File | Meaning |
|---|---|
| [report.json](report.json) | Passing final run: source/object hashes, toolchain and dependency pins, reused reports, log hashes, and all nine axiom results. |
| [axiom-audit.log](axiom-audit.log) | Actual `#check` and `#print axioms` output for all nine declarations. |
| [terminal-compile.log](terminal-compile.log) | Empty diagnostics log from the successful final terminal-module compilation. |

The final report has SHA-256
`5214628609f8a162f937b49763d46ea3b166dac77a0985735fb2db33fbe24611`.
The axiom log has SHA-256
`770c7c20e087370eb738b47cf63b5b3da4d3896f62e1590479b1b26f2bb14cdd`.

The delivered local Lean sources, runner and pin file were compared against this
report after it completed. All hashes matched.

## Build provenance

The required thirteen-module source closure was compiled during this checkpoint.
The final integrated run reused twelve already checked objects after matching
their full local source dependency closures, dependency pins and object hashes.
It freshly compiled `Order67ElevenTerminal` and reran all nine theorem-type and
axiom checks. Its elapsed time was 209.587 seconds; this does not include the
earlier toolchain download, dependency builds or separate checks.

The earlier passing reports are preserved byte for byte:

| File | Scope |
|---|---|
| [dependency-check.json](dependency-check.json) | Six unchanged upstream/local modules and four foundational bridge declarations. The completed prefix of an earlier failed target build was separately audited before being accepted for reuse. |
| [graph-dependencies.json](graph-dependencies.json) | Nine modules through `Order67PrivateGroups`, with the existing replacement theorem audited. |
| [bounded-check.json](bounded-check.json) | The corrected bounded module and its six-module dependency closure; all four conditional declarations audited. |
| [numeric-check.json](numeric-check.json) | Fresh compilation of both arithmetic modules through the packaged runner; both numerical declarations audited. |

Reports contain the original absolute paths of their working directories. The
copies here preserve their bytes, so the hashes in the final report and nested
provenance records can be checked against these files. Compiled objects, downloaded
toolchains and dependency caches are deliberately outside this small evidence
package. The earlier runner versions recorded in the provenance differ from the
final runner as implementation fixes were made; all nine selected declarations
were rechecked by the final delivered runner.

## Earlier non-passing attempts

[The initial graph run](history/initial-graph-run-failed.json) failed because the
new bounded statements required classical instances during statement elaboration.
The [compiler diagnostics](history/initial-bounded-elaboration-error.log) are
preserved. Adding statement-level `open Classical in` scopes fixed this without
changing the mathematical case assumptions. The corrected source was then
compiled and audited successfully.

[An interrupted run](history/interrupted-run.json) is recorded separately. It
produced no proof result. Neither this interruption nor the earlier failed target
build is labeled as a successful certification.

## Reproduce

The [runner instructions](../README.md) give a fresh Linux bootstrap command and
an existing-environment command. A normal fresh run compiles the selected source
closure. Reuse requires an explicit `--reuse-work-dir`, a passing prior report,
and matching dependency, source-closure and object hashes.

This checkpoint checks the stated mathematical implications. The complete
bounded order-67 theorem still needs its case proofs, and the eleven-anchor
graph-level floor still needs graph-to-encoding soundness and a certified finite
exclusion result. The independent Python replay is separate computational evidence.
