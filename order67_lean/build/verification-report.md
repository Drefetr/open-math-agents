# Verification report: order-67 twenty-five-high endpoints (incomplete attempt)

## Outcome

**Fresh endpoint verification: NOT COMPLETED.  Broad audit: FAILED IN
SOURCE at `Order67G11FrontierReduction`.  No fresh pass for either endpoint is
claimed.**

| Check | Result |
|---|---|
| Tested source revision | `5e293561975f2316af44f4aab2c2822dc96a08ac` (`Integrate all five order-67 proofs and narrow the original and reduced intervals`) |
| Snapshot counts | `Order67G11TwentyFive`: **724** sources; `Order67G11Audit`: **966** sources (each includes the 4 reductions) |
| Fresh narrow `Order67G11TwentyFive` build | **INCOMPLETE**: 81 of 724 modules compiled with returncode 0, then the background harness terminated with `Shell.NotFoundError`; no fresh target object or endpoint output produced; not relaunched per user instruction |
| Fresh broad `Order67G11Audit` build | **FAILED IN SOURCE**: 582 modules compiled; `Order67G11FrontierReduction` returned 1 after 41.107 s at lines 89 and 93 (`omega`); `Order67G11Audit` not produced |
| Endpoint signatures | expected source text recorded below, but **not freshly printed/confirmed** in this attempt |
| Endpoint axiom reports | **no fresh axiom report produced**; historical prebuilt-object smoke only is separated below |
| Arithmetic replays | **0 fresh replays run**; broad audit never reached `Order67G11Evidence.py`; narrow target is not an approved audit target for that collector |
| Evidence archive | no new archive collected; historical archive hash verified and its four reductions extracted |

The two source endpoint declarations (to be freshly confirmed by a later
completed build) are:

```lean
Erdos151.Order67.safe_fourteen_of_at_most_twenty_five_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 25) :
    ∃ T, 14 ≤ T.card ∧ Safe G T

Erdos151.Order67.transversal_of_at_most_twenty_five_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 25) :
    G.cliqueTransversalNumber ≤ 53
```

These declarations, if freshly compiled as expected, take only K₄-freeness
and `highCount G ≤ 25`; neither should require colourability, a graph
catalogue, an extra degree bound or a numerical premise.  Endpoint-specific
axiom reports and the broader declaration audit are distinct checks; neither
was obtained fresh here.

## Preserved failures and partial state

### Broad audit (`Order67G11Audit`)

* Failed module: `Order67G11FrontierReduction`, returncode 1, module time
  41.107 s, log SHA-256
  `176c42954d2d5e7346508e5f81d1b18ecd27474da88f773e80731d4f41a17fe3`.
* Completed modules before abort: **582**; completed module time sum
  28,622.341 s; partial output 808,573,105 bytes; partial manifest SHA-256
  `a7506945297ee8e6382276e8cb253179d7ac7170ffcc93462bbdd8934ba56a75`.
* Preserved external artifacts: `<WORK_ROOT>/broad-audit-failure/failure.json`,
  `<WORK_ROOT>/broad-audit-failure/Order67G11FrontierReduction.log`, and the
  partial tree `<WORK_ROOT>/build-audit`; committed summary
  `broad-audit-failure.json`.
* Exact error:
  ```text
  Order67G11FrontierReduction.lean:89:8: error: omega could not prove the goal
  Order67G11FrontierReduction.lean:93:8: error: omega could not prove the goal
  ```
* Root cause: commit `a804bcf3bd` removed `constructor <;>` before the two
  `simp` calls in `one_requirement` (`Order67G11FrontierReduction.lean` lines
  88 and 92), while the goal remains the four-field structure
  `TwentyFive.Satisfied`.  `simp` no longer unfolds the structure and `omega`
  sees only outer inequalities, producing counterexamples.  The analogous
  proofs in `Order67G11TwentyFiveReduction.lean` retain `constructor <;>`.
* Scope-limited repair suggestion (not applied; tracked proof sources are
  outside the assigned `order67_lean/build/` directory): restore
  `constructor <;>` before lines 88 and 92 in an authorized change, then
  rebuild `Order67G11Audit` in a fresh output directory and run the unchanged
  `Order67G11Evidence.py --build ... --archive ...` followed by `--replay`.
* The failure is deterministic Lean elaboration on the frozen source, not an
  environment or parallel-scheduling failure: all imported dependencies of
  the failed module had returncode 0.

### Narrow endpoint build (`Order67G11TwentyFive`)

* Target sources: 724 (including 4 reductions); fresh external `build-25/`.
* Completed modules: **81 / 724**, all returncode 0, completed module time sum
  1,122.0 s; no failed module returncode; partial output 62,553,754 bytes;
  partial manifest SHA-256
  `ec57f1b2617dfaecec8f676ed7311efc8cd057bb58d585a284d53ac328ce82d6`; build
  log SHA-256
  `794198fda7c53d9a263bed70b30dc389e1ba5db253d8d7474327751382224a22`.
* Started `2026-12-20T11:18:40+13:00`; last manifest write
  `2026-12-20T11:22:51+13:00`; log ended at
  `building Order67G11TwentyFiveColour2 (86/724)` with no `END` marker.
* Termination cause: harness background-shell error `Shell.NotFoundError`;
  no Lean error appeared and no Lean/Python process remained.
* Per the user's explicit instruction ("No, do not launch another run"), the
  build was **not** resumed or relaunched.  Committed summary
  `narrow-partial.json`.  A later authorized run must either continue this
  same-input manifest with `ParallelRebuild.py --resume` (hash-checked
  continuation) or start a new empty output directory.
* Because `Order67G11TwentyFive` was never compiled, no fresh consumer,
  endpoint #check or endpoint axiom check was run; `build-25/obj` is
  incomplete and must not be presented as a verified import base.

### Preliminary command-shape check (not fresh verification)

Before the fresh builds, `IndependentCheck.lean` and
`IndependentCheckDiagnostics.lean` were compiled only as a syntax/command test
against the pre-existing historical `.local/g11-final25/obj`.  That test
printed the expected declarations and `[propext, Classical.choice,
Quot.sound]`, and the official-problem import smoke test passed in 130.5 s
with expected upstream `sorryAx`.  These are **not** verification of the
selected revision's fresh source objects and are not counted as endpoint
passes.

## Scope and boundaries

This attempt establishes pinned dependencies, reduction extraction, clean
snapshot counts (724/966), the smoke test, and the preserved source failure of
the broad audit.  It does not establish a fresh endpoint pass or a fresh
broad declaration audit.  Results above 25 highs (26-high heavy-vertex bounds,
29-high local/width/independence bounds, concurrent frontier work and the six
agents' reduced `H = 35..40` studies) are separate restricted results and were
not modified.  No claim is made about the all-orders conjecture, graphs with
at least 26 highs, or the reduced `H = 35..40` cases.

## Pinned inputs and resolution

- Platform: Windows 10 Pro 10.0.19045 (64-bit), Intel Core i7-4790K
  (4 cores/8 threads), 32 GiB RAM.
- Toolchain: Lean `4.33.1` (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`,
  `x86_64-w64-windows-gnu`), Lake `5.0.0-src+819816b`, Python `3.13.4`,
  Git `2.20.1.windows.1`.
- Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; all nine
  lake-manifest package revisions matched (including Mathlib
  `0df444a360eaa60ab8c11dca51a86af692955474`).  Full pins and hashes are in
  `dependency_manifest.json`.
- `FormalConjectures/ErdosProblems/151.olean` SHA-256
  `c2ce99c92ae380b2f1a848418babd3bdbadb938ef3f019afd43f0fe047031d2c` and
  `Mathlib.olean` SHA-256
  `35ab1ec9b0fad25ed6f1f267d045812c90505d81472bcaafb6b93d0e05938ff7` exist
  at the paths expected by the driver; exactly one `LEAN_PATH` candidate
  contains each, and the smoke test resolved the official module from that
  path.
- Archive `Order67G11TwentyFourVerification.tar.gz` SHA-256
  `7e1bed369bb64b6ff6f81d9460dd2f38dce62817f47c8e7fd8fbb9351781119c`
  verified; four regular `OMAReductions/*.lean` members extracted to a fresh
  external directory with matching `evidence.json` and manifest hashes:
  - `R_Erdos151_erdos_151_variants_cliqueFree_four_R2.lean`:
    `eaa07ecea72ea80b46f9983a1b5027228d52781f8ddfc253de6641365332a395`
  - `R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2.lean`:
    `e7a5717656301cd8f8cf245a03a89173794bfe8ff9549bab41cadab0902e33ce`
  - `R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1.lean`:
    `7917b396dc5bdfa94c23a1196c2d66fc68da0f90359b175e07992bc682465c1e`
  - `R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3.lean`:
    `b4853a4e040a3e037c8794399a52f2a4fe96d1e0c3d252b6a685b2071bc800bd`
- Fresh empty output directories and no cached project objects were used for
  both build attempts.

## Disk, memory and runtime facts

- Existing `.oma` library/toolchain: about 10.6 GiB.
- Partial narrow output: 62,553,754 bytes (~59.7 MiB); partial broad-audit
  output: 808,573,105 bytes (~771.1 MiB).
- Host free disk before build: 17.5 GB on C:, 564 GB on D:; outputs were on
  D:.  A completed fresh narrow build needs additional space beyond the
  partial figure.
- Peak memory was not separately instrumented; the largest observed
  single-module Lean process private memory during the broad audit was about
  9.8 GiB on the 32 GiB host.
- Narrow elapsed time to harness abort: about 4 minutes 11 seconds for 81
  modules (1,122.0 s summed module time).  Broad audit elapsed until source
  failure: about 2 hours for 582 modules (28,622.341 s summed module time).

## Historical / current comparison

- Requested Round 17 commit `1a9cb153674c52b2dcffd1f548fa3be8e15a7915` is
  absent locally and remotely (`fatal: remote error: upload-pack: not our
  ref`); `Order67-40High.bundle` is absent at the tested tip.  No comparison
  against that commit/bundle was possible.
- Pinned historical archive at revision
  `f74588564e61fbe4ecdfd76a6ebc85f7c5fa7ce6`: 576 modules, 22,389 constants,
  32 endpoint signatures, 45 replay logs.  Current tip snapshots: 724 sources
  for `Order67G11TwentyFive` and 966 for `Order67G11Audit` (4 reductions each).
  `Order67G11Rebuild.py` is unchanged since the historical revision;
  `Order67G11Evidence.py` and targets changed to include later endpoints.
- Final re-fetch before publication: the remote branch moved concurrently
  from tested `5e29356197` to `d9995555a61d1c5cf8ebc093d3e559b0aa1556c7`
  (subject `Point the H38 research index to the final exclusion and replay`).
  Its diff adds 270 files only under `order67_unified_interval/by_high/H34`
  through `H38`; no `Order67G11*` source/script or imported input changed.
  The delivered documentation commit was rebased onto that new tip without
  overwriting the concurrent work; the tested source revision remains
  `5e29356197`.
- Between local `a804bcf3bd` and fetched remote tip `5e29356197`, 2,484 files
  changed (1,606,643 insertions), adding concurrent work directories
  (`order67_unified_interval`, `order67_exclude44`, `order67_lower33`,
  `order67_lower`, etc.) and new root `Order67G11Lower*.lean`; none are in the
  `Order67G11TwentyFive` or `Order67G11Audit` closure and they were untouched.
- Packaging obstacle in the pre-existing environment: `formal-conjectures` is
  detached at the pinned commit with a locally modified `lakefile.toml` (extra
  `OMAReductions` lean_lib) and 45 untracked `OMAReductions/*.lean` files,
  versus four source members in the pinned archive.  The harness extracts the
  archive's four validated sources into a fresh external reductions directory.
  Existing `.local` build caches (for example a 754-module build at
  `4a5f79b72d`) were not reused.

## Reproduction and clean-checkout status

Prepared command (not completed in this attempt; see `README.md`):

```powershell
powershell -NoProfile -ExecutionPolicy Bypass -File order67_lean/build/BuildOrder67.ps1 `
  -EnvRoot "<OMA_ENV_ROOT>" -WorkRoot "<EXTERNAL_WORK_ROOT>"
```

`BuildOrder67.ps1` preflight (pins, extraction, snapshot counts 724/966) was
tested successfully in a scratch WorkRoot.  The full documented command was
**not** completed, and a second clean checkout was **not** run, because no
further run was authorized after the harness abort and the user's stop
instruction.  The minimal consumer/diagnostics files are present and keep
diagnostics out of submission files; they require a completed fresh
`build-25/obj` before they can be compiled as fresh verification.

## Remaining blockers and recommended next work

1. Complete a fresh `Order67G11TwentyFive` build in an authorized run,
   preferably hash-checked `--resume` of the same-input `build-25` partial
   manifest or a new empty external directory; run `VerifyNarrowBuild.py`,
   then compile `IndependentCheck.lean` and `IndependentCheckDiagnostics.lean`
   against the completed `build-25/obj` and record exact endpoint axioms.
2. Repair the two-line `constructor <;>` omission in
   `Order67G11FrontierReduction.lean` only in an authorized proof-source
   change, then rebuild `Order67G11Audit` fresh and run the unchanged
   `Order67G11Evidence.py --build` / `--replay` to obtain the broad audit and
   arithmetic replay results.
3. After both checks pass, re-fetch/reconcile concurrent commits before
   publishing; keep the unrestricted cutoff limited to at most 25 highs and
   leave the reduced `H = 35..40` work and open ≥26-high cases clearly open.
