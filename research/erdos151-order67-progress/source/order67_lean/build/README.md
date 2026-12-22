# Erdős 151 order-67: reproducible Lean environment and verification status

This directory contains the pinned harness and preserved results for the
**original K₄-free graph on `Fin 67` with at most 25 high vertices** and its
two endpoint declarations:

```lean
Erdos151.Order67.safe_fourteen_of_at_most_twenty_five_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 25) :
    ∃ T, 14 ≤ T.card ∧ Safe G T

Erdos151.Order67.transversal_of_at_most_twenty_five_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 25) :
    G.cliqueTransversalNumber ≤ 53
```

Both declarations take only K₄-freeness and `highCount G ≤ 25`; no
colourability hypothesis, catalogue premise, extra degree bound or numerical
certificate premise is required.  Results above 25 highs remain restricted and
separately labelled; the six agents working on reduced `H = 35..40` were left
untouched.  This does not certify the all-orders conjecture or those open
cases.

## Current verification status (2026-12-20)

**Neither fresh endpoint verification nor the broad audit completed.**

* **Narrow fresh `Order67G11TwentyFive` build (incomplete):** started in a
  fresh external `build-25/` with 724 snapshot sources (including the four
  reductions).  **81 modules** completed with returncode 0 and all 81 log
  hashes matched, then the background harness terminated with
  `Shell.NotFoundError` at 11:22:51 local while the log showed
  `building Order67G11TwentyFiveColour2 (86/724)`.  There was no build `END`
  marker and no failed Lean module returncode.  **No fresh
  `Order67G11TwentyFive` object, endpoint type check or axiom report was
  produced.**  The partial build was not resumed or relaunched because the
  user instructed: *"No, do not launch another run."*  See
  `narrow-partial.json` (completed 81/724; manifest SHA-256
  `ec57f1b2617dfaecec8f676ed7311efc8cd057bb58d585a284d53ac328ce82d6`;
  partial output 62,553,754 bytes).
* **Broad fresh `Order67G11Audit` build (failed in source):** started in a
  fresh external `build-audit/` with 966 snapshot sources.  It stopped
  deterministically after **582 completed modules** with a Lean elaboration
  failure in `Order67G11FrontierReduction.lean` lines 89 and 93
  (`omega could not prove the goal`; failed-module returncode 1; log SHA-256
  `176c42954d2d5e7346508e5f81d1b18ecd27474da88f773e80731d4f41a17fe3`).
  `Order67G11Audit` was never produced, so the unchanged
  `Order67G11Evidence.py` collector/replay was not run.  The full log and
  partial manifest are preserved outside the repository under
  `<WORK_ROOT>/broad-audit-failure/` and `<WORK_ROOT>/build-audit`; see
  `broad-audit-failure.json`.  No tracked proof source was modified.

No fresh pass/fail for the two endpoints, fresh axiom result, or arithmetic
replay result is claimed.  The harness scripts below are prepared for a later
authorized run, not certified by a completed run.

## Pinned inputs and resolution

| Item | Pinned value |
|---|---|
| Repository / branch | `https://github.com/Drefetr/open-math-agents.git` / `research/order67-ten-high` |
| Tested source revision | `5e293561975f2316af44f4aab2c2822dc96a08ac` |
| Platform | Windows 10 Pro 10.0.19045, x86-64, Intel i7-4790K (4 cores/8 threads), 32 GiB RAM |
| Lean | 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, `x86_64-w64-windows-gnu` |
| Lake | `5.0.0-src+819816b` |
| Python / Git | Python 3.13.4 / Git 2.20.1.windows.1 |
| Formal Conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib pin | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Official problem olean | `FormalConjectures/ErdosProblems/151.olean`, SHA-256 `c2ce99c92ae380b2f1a848418babd3bdbadb938ef3f019afd43f0fe047031d2c` |
| Mathlib olean | `Mathlib.olean`, SHA-256 `35ab1ec9b0fad25ed6f1f267d045812c90505d81472bcaafb6b93d0e05938ff7` |

All nine Lake package revisions in the pinned
`formal-conjectures/lake-manifest.json` matched their checked-out commits; the
full pin list is in `dependency_manifest.json`.  The official-problem import
smoke test passed earlier (`SmokeOfficialProblem.lean`, exit 0, 130.5 s cold;
expected upstream `sorryAx` on the open conjecture statement).

The requested Round 17 commit
`1a9cb153674c52b2dcffd1f548fa3be8e15a7915` is absent locally and on the
remote (`upload-pack: not our ref`), and `Order67-40High.bundle` is absent at
the tested tip.  The verified historical baseline is the pinned archive
`Order67G11TwentyFourVerification.tar.gz` (SHA-256
`7e1bed369bb64b6ff6f81d9460dd2f38dce62817f47c8e7fd8fbb9351781119c`,
source revision `f74588564e61fbe4ecdfd76a6ebc85f7c5fa7ce6`).  Only its four
validated regular `OMAReductions/*.lean` members were extracted into the
external work root; the driver receives the parent directory as
`--reductions`.

A pre-existing compatible `.oma` environment was reused (Lean/Lake binaries,
pinned Formal Conjectures checkout and prebuilt Mathlib package oleans); no
global toolchain was changed and no dependency was downloaded.  The existing
Formal Conjectures checkout had an extra untracked `OMAReductions/` directory
(45 files) and an added `[[lean_lib]]` stanza in `lakefile.toml`; the harness
therefore uses only the fresh extracted four-file reductions tree.  Existing
`.local` build caches were not reused.

## Prepared reproduction command (Windows / PowerShell)

For a later authorized run (not executed to completion in this attempt):

```powershell
powershell -NoProfile -ExecutionPolicy Bypass -File order67_lean/build/BuildOrder67.ps1 `
  -EnvRoot "C:\path\to\open-math-agents\.oma" `
  -WorkRoot "D:\path\to\external-order67-work"
```

* `-EnvRoot` contains `toolchain/bin/lean.exe` and `formal-conjectures/`;
  `-Lean` and `-Formal` override those paths.
* `-WorkRoot` must be an empty external directory (or contain an already
  verified `build-25` manifest for hash-checked `--resume`).  Generated
  objects/logs stay outside the repository.
* `-Archive` defaults to `Order67G11TwentyFourVerification.tar.gz` in the
  repository root; `-Revision` defaults to the pinned tested revision.
* `-Target` defaults to `Order67G11TwentyFive` (verified-path intent in
  `build-25`); `-Target Order67G11Audit` attempts the broad audit in
  `build-audit` and invokes the unchanged evidence collector only if the
  build succeeds.
* `-Jobs 5` controls concurrent independent Lean invocations (each still uses
  the driver's exact `-j1 -s65536` options).  `-Sequential` uses the
  unmodified upstream `Order67G11Rebuild.py`.
* `-PreflightOnly` stops after archive extraction, pin checks, snapshot plan
  counts and the smoke test; `-SkipSmoke` skips only the smoke compilation.

The script checks pins and unique `LEAN_PATH` resolution for
`FormalConjectures/ErdosProblems/151.olean` and `Mathlib.olean`, validates
and extracts the archive, recomputes both snapshot counts (724 and 966), runs
the smoke test, builds the selected target, then for the narrow target runs
`VerifyNarrowBuild.py` (source/import/key/object/log hashes plus endpoint
signatures and axiom lines) and compiles `IndependentCheck.lean` /
`IndependentCheckDiagnostics.lean` against the fresh objects.  For a
successful `Order67G11Audit` build it instead runs the unchanged
`Order67G11Evidence.py --build` and `--replay`.

Measured disk facts: the existing `.oma` library/toolchain is about 10.6 GiB;
partial `build-25` output is 62,553,754 bytes; partial `build-audit` output is
808,573,105 bytes.  The host had 17.5 GB free on C: and 564 GB free on D:;
builds were placed on D:.  A full fresh narrow build will require additional
space beyond the partial figure.

### Exact parallel wrapper change

`ParallelRebuild.py` changes scheduling only: it imports the upstream
`Order67G11Rebuild.py` snapshot and uses the same revision, `LEAN_PATH`, Lean
options `-j1 -s65536`, per-module log names/content, dependency-key formula
and manifest schema, running up to `--jobs` independent Lean processes.
`Order67G11Rebuild.py`, `Order67G11Evidence.py`, proof sources and
mathematical statements are untouched.

## Files in this directory

| File | Purpose |
|---|---|
| `BuildOrder67.ps1` | Prepared single bootstrap/build/verification command |
| `ParallelRebuild.py` | Manifest-compatible parallel scheduler wrapper |
| `VerifyNarrowBuild.py` | Scoped source/key/hash/log/signature/axiom checker for a completed `build-25` |
| `ExtractReductions.py` | Validated archive member hash/extraction checker |
| `dependency_manifest.json` | Machine-readable pins, hashes and verification status |
| `SmokeOfficialProblem.lean` | Official Formal Conjectures 151 import smoke test |
| `IndependentCheck.lean` | Minimal consumer with two explicit example proofs |
| `IndependentCheckDiagnostics.lean` | Separate `#check` / `#print axioms` diagnostics |
| `narrow-partial.json` | Honest record of the aborted 81/724 narrow build |
| `broad-audit-failure.json` | Preserved broad-audit failure summary and repair suggestion |
| `verification-report.md` | Compact verification report and historical comparison |

## Independent next-module instructions (once a fresh build completes)

After an authorized build finishes `build-25` with 724/724 modules, compile a
new module against the fresh objects without putting generated objects in the
repository:

```powershell
$obj    = "<WORK_ROOT>\build-25\obj"
$formal = "<ENV_ROOT>\formal-conjectures"
$libs   = @("$formal\.lake\build\lib\lean")
$libs  += Get-ChildItem "$formal\.lake\packages" -Directory |
  ForEach-Object { Join-Path $_.FullName ".lake\build\lib\lean" } |
  Where-Object { Test-Path $_ }
$env:LEAN_PATH = (@($obj) + $libs) -join ';'

# Example: NewModule.lean lives in an external scratch directory
lean -j1 -s65536 --root="<SCRATCH_DIR>" -o "<SCRATCH_DIR>\NewModule.olean" `
  "<SCRATCH_DIR>\NewModule.lean"
```

A new module can `import Order67G11TwentyFive` (or `Order67G11`) and
`open Erdos151.Order67`; it should import compiled modules only through this
`LEAN_PATH`.  The minimal consumer is `IndependentCheck.lean`; diagnostics are
kept separately in `IndependentCheckDiagnostics.lean` and external logs, not
in submission files.  To recheck a completed narrow build:

```powershell
python -B order67_lean/build/VerifyNarrowBuild.py --build "<WORK_ROOT>\build-25" `
  --reductions "<WORK_ROOT>\reductions-round17"
```
