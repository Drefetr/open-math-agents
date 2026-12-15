# Orchestrator handoff: finish the frozen 25-high release

## Objective

Complete the verification and packaging of the existing order-67 theorem through 25 high vertices. The source theorem is already present. Use the active research branch for further mathematics and the frozen release preparation branch for this task.

Release preparation branch: `preparation/erdos-151-twenty-five-high-release`.

Frozen proof-source revision: `3dc61d9816226858a089f09e72dac22b4740de10`.

Read [README.md](README.md), [VERIFICATION.md](VERIFICATION.md) and [manifest.json](manifest.json) before changing the release status.

## 1. Reuse matching completed work when available

Inspect the existing local source-build manifests and audit logs first. The research checkpoint says that the independent rebuild through 25 is tracked separately; it may have finished since this branch was prepared.

Accept an existing run only when its complete project-source and replay inputs match the frozen proof, its exact endpoint signatures and transitive audit pass, and its logs and object hashes validate. A run at the proof-introduction revision `4a5f79b72daa6acad5405883582e0c0daeaee0da` can be relevant because the intervening commits changed only documentation and evidence. Preserve the run's actual revision and demonstrate source equivalence; do not relabel a manifest or edit recorded hashes to make it appear to be a different build.

The 23-high archive alone cannot satisfy this gate. If a matching 25-high build is still running, collect it when complete rather than starting a duplicate build.

## 2. Complete the frozen verification

If no suitable build exists, use the existing Lean 4.33.1 and FormalConjectures installation and the commands in [VERIFICATION.md](VERIFICATION.md). The rebuild reads the selected Git revision and writes to a separate output directory, so it does not require switching the active research worktree.

Check:

- The full project dependency closure compiles successfully from the frozen sources, with the documented hash-checked continuation rules.
- Both public 25-high theorem types have only K₄-freeness and `highCount G ≤ 25` as graph assumptions.
- The transitive axiom audit allows only `propext`, `Classical.choice` and `Quot.sound`.
- The evidence validator accepts 34 public endpoint signatures and all 53 required replay logs.
- The archive's source pin, source hashes, dependency hashes, object hashes, logs and digest record are consistent.

The evidence collector's `--build` operation already runs all required arithmetic replays. Keep any additional independent replay separate and label it accurately.

Parallel workers may independently review the theorem types, evidence integrity and upstream export plan. Luna or Terra can be used where available and appropriate to those jobs; their conclusions supplement the Lean and hash checks. Keep one owner for collecting the final archive and updating release metadata.

## 3. Finish the release metadata

Add the actual `Order67G11TwentyFiveVerification.tar.gz` to the release preparation branch and record its SHA-256, manifest SHA-256, audit-log SHA-256, true source revision, imported-module count and declaration count.

Update [manifest.json](manifest.json), [README.md](README.md) and [VERIFICATION.md](VERIFICATION.md) from the actual successful record. Keep the historical 23-high audit explicitly attached to its own revision.

Confirm the release diff against the frozen source pin contains only the intended documentation and evidence changes. If a Lean fix is necessary, make it a new explicit source revision and verify that revision; do not silently carry forward the older audit.

## 4. Prepare a focused upstream research contribution

Follow [UPSTREAM.md](UPSTREAM.md), which records merged upstream research PRs that leave their broader problems open. The preferred sharing route for this milestone is a focused research package, proposed under `research/erdos151-order67/`, with a readable account, reusable lemmas, reproducible sources, evidence and the remaining mathematical obligations.

The exact claim is the existing order-67 theorem through 25 high vertices. Neither the full order-67 result nor a registered automatic-proof target is required before preparing this research contribution. Preserve the explicit pending status of any evidence not yet completed. A research-only PR is subject to ordinary upstream review and should not be labeled an automated `[batch]` proof submission.

If pursuing the separate automated proof-submission route, first identify an eligible exact target, a substantive valid reduction, or another appropriate upstream-approved formal target. The existing all-orders H2 target is not discharged by the cutoff theorem. Do not propose an already-proved helper as an open problem merely to obtain an ID.

Keep any contribution branch based on upstream history. Do not reopen the withdrawn drafts as placeholders, merge the entire research history into upstream, guess a target ID, or claim checker acceptance before it exists.

The present task authorizes this fork's release preparation. Opening an upstream PR or contacting maintainers is a separate publication step once the actual research package or formal payload is ready.

## Completion report

Return the frozen source revision, evidence archive path and digests, exact public theorem types, actual module/declaration/signature/replay counts, and the final release-branch commit. Report any remaining upstream eligibility or export issue separately from the mathematical result.

