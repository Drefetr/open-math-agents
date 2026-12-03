# Pinned Lean certification checks

This runner compiles the three certification modules and their actual import closure, then
checks the axioms of nine selected declarations. It records the full theorem types with
`#check`, so explicit case hypotheses remain visible next to the axiom reports.

The bounded reduction is conditional. A successful run verifies its assembly and the supplied
terminal and arithmetic lemmas; it does not prove the manuscript's full case analysis or the
unrestricted Erdős conjecture.

## Run from a fresh Linux environment

Requirements: Python 3.11 or newer, Git, `tar`, `zstd`, about 13 GB of free disk space, and
ordinary network access to GitHub and Mathlib's official cache. From the repository root:

```bash
python3 certification/lean/check.py --bootstrap --work-dir /tmp/erdos151-certification
```

The bootstrap installs its runtime only inside the chosen work directory. It does not change
the global Lean toolchain or the research sources. The first run downloads the official Linux
x86-64 Lean archive, verifies its SHA-256, and checks out the exact dependency revisions.

For another platform, install Lean 4.33.1 from its official release and supply `--lean-bin`.
The Python runner also accepts an existing pinned Formal Conjectures checkout:

```bash
python3 certification/lean/check.py \
  --environment /path/to/formal-conjectures \
  --lean-bin /path/to/lean-4.33.1/bin \
  --oma-source /path/to/PinnedReduction67422.lean \
  --oma-checkout /path/to/open-math-agents-upstream \
  --work-dir /tmp/erdos151-certification
```

The supplied upstream Git repository must contain commit
`6bef7974d2009fbeb8930fb7a6b84153e09656aa`. Its current working branch is irrelevant: the runner
reads immutable objects at that commit. `--skip-cache` reuses already downloaded Mathlib
objects. The runner refuses wrong revisions, modified tracked dependency files, a changed
manifest, or an upstream reduction with the wrong hash.

## Pins and outputs

`pins.json` records:

| Dependency | Exact version |
|---|---|
| Lean | 4.33.1 |
| Formal Conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| OMA reductions | `6bef7974d2009fbeb8930fb7a6b84153e09656aa` |

Other Lake package revisions come from the pinned Formal Conjectures manifest. They are checked
individually and recorded in the report.

The `reviewed_repository_commit` is the starting point of this certification work, not a claim
that the current checkout is unchanged. The runner checks the current research sources and
records the SHA-256 of the exact frozen source snapshot used by each run.

The runner copies only the required Lean sources into a temporary compilation tree and builds
them in dependency order. Each run gets fresh source and object directories, so an unrecorded
object left by an earlier run cannot satisfy an import. It preserves the upstream reduction bodies and their credits. The
output directory contains `report.json`, the source snapshot, compiled objects, and individual
logs. The report includes source hashes, dependency pins, toolchain version, actual compiled
modules, theorem axiom lists, and log hashes. Exit status zero requires the complete requested
build and axiom audit to pass.

Only `propext`, `Classical.choice`, and `Quot.sound` are accepted in the selected declarations.
In particular, `sorryAx` and additional axioms fail the audit. This is a dependency audit, not
a search for reassuring source text. The upstream statement repository contains open problems;
the check asks whether each selected theorem actually depends on an unproved declaration.

To focus on the small arithmetic module:

```bash
python3 certification/lean/check.py --bootstrap \
  --work-dir /tmp/erdos151-profiles \
  --target Order67ElevenAnchorProfiles
```

An additional target can be checked with repeated `--target` and `--audit` arguments.
During development, repeated `--extra-source /path/to/Module.lean` arguments overlay staging
sources onto the source snapshot without changing the repository.

To avoid repeating an expensive unchanged proof, `--reuse-work-dir /path/to/previous-run`
accepts only a previous **passed** report with matching toolchain, dependency pins, source
hashes for the entire relevant local import closure, and matching compiled-object hashes.
Those objects are copied into the fresh output directory. Every selected theorem's full type
and axioms are checked again, and the new report distinguishes reused and newly compiled
modules. A fresh run without this option compiles the whole selected source closure.

## Failure and rerun behavior

The [recorded checkpoint](evidence/README.md) contains the passing integrated report,
all nine theorem types and axiom lists, and the provenance of the reused objects.

`report.json` is written on both success and failure. A missing toolchain, inaccessible
dependency, compilation error, missing axiom output, or unexpected axiom produces a nonzero
exit status and a failed report. No failed or interrupted run should be described as a checked
proof. Use a distinct work directory to retain several independent runs.

The Mathlib cache and source dependencies are substantial; retain the temporary runtime for
subsequent checks, but do not commit it. Commit only the runner, pin file, Lean sources, and
small selected evidence files. The project has no full graph-to-replay coverage theorem yet.
