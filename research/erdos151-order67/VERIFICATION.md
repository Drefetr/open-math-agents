# Reproducing the verified 23-high result

## Recorded verification

The proof-source revision is `e7251c3a68dfce6eb84428fdfaf42b75650022d2`, whose Git tree is `0ad0f1314e338f21773974ee1f908ef294f80c7a` in `Drefetr/open-math-agents`.

The included archive, [Order67G11TwentyThreeVerification.tar.gz](evidence/Order67G11TwentyThreeVerification.tar.gz), records a completed project-source build and transitive axiom audit at that revision. The project output directory started empty; a continued build reused an object only after checking its source, dependency, object and log hashes. Lean and the installed FormalConjectures/Lake library objects were prebuilt inputs.

| Record | Value |
| --- | --- |
| Compiled project modules, including the audit driver | 481 |
| Imported modules audited | 480 |
| Declarations audited, including private declarations | 15,894 |
| Exact endpoint signatures validated | 30 |
| Successful arithmetic replay logs | 39 |
| Permitted transitive axioms | `propext`, `Classical.choice`, `Quot.sound` |

Both final 23-high endpoint types and their axiom reports appear in the archived Lean output. The 30 signatures also cover earlier cutoffs and supporting stage interfaces; this package's two public result claims are the 23-high endpoints in [README.md](README.md).

| File | SHA-256 |
| --- | --- |
| Verification archive | `50832535e3d6b3a239c84496c67b245cd4bbae1192b1bd04f50ca43b63bf3b3c` |
| Archived `manifest.json` | `e2811c69685e455ff072545c1184c645f18128036b74110bebb329cbc4fcfdb0` |
| Archived `logs/Order67G11Audit.log` | `cc108dab8c7cb920ab4929f8d271b75b474886f070e6be5b3503d861da789002` |

The release assembly checked the archive's 525 recorded evidence hashes, all 481 compiler-log hashes and dependency keys, all 30 exact signatures and axiom reports, and the complete 39-log replay inventory. This describes an inspection of the completed verification record; assembling this submission did not run a new Lean build or repeat the arithmetic replays.

## Source selection

[manifest.json](manifest.json) enumerates every included source and evidence file, with byte size, Git blob identity and SHA-256. All mathematical source files retain their exact audited bytes.

- 453 modules form the complete project import closure of `Order67G11TwentyThree`, including four generated upstream reduction inputs.
- 28 further already-audited modules are included solely to reproduce the original full audit driver. They do not add public result claims.
- 39 replay programs, 25 certificate/data files and the original two verification tools reproduce the recorded arithmetic and build procedure.

The original evidence record also hashes four files that are not part of the 23-high replay suite: `Order67G11RankSources.py`, `Order67G11ZeroAtlas.py`, `Order67G11ZeroPrices.py` and `Order67G11ZeroPrices.json`. They are omitted from this package. The immutable original Git revision remains the provenance source used by the original evidence checker; its historical input inventory is preserved without copying or advertising those files.

## Check the packaged bytes

Run the following commands from this directory, `research/erdos151-order67/`. Python 3 and Git suffice for archive inspection and the arithmetic replays.

First compare every packaged source and evidence file with the release inventory:

```text
python -c "import hashlib,json,pathlib; r=pathlib.Path('.'); m=json.loads((r/'manifest.json').read_text()); bad=[x['path'] for x in m['files'] if not (r/x['path']).is_file() or hashlib.sha256((r/x['path']).read_bytes()).hexdigest()!=x['sha256']]; assert not bad,bad; print('Verified',len(m['files']),'packaged source and evidence files')"
```

The hash inventory includes the archive itself, so this checks its published digest before the evidence checker opens it.

The unchanged original tools expect their original repository-root layout. Fetch the immutable source commit and create a separate detached worktree for the verification commands. This leaves the submission checkout in place:

```text
git fetch --no-tags --depth=1 https://github.com/Drefetr/open-math-agents.git e7251c3a68dfce6eb84428fdfaf42b75650022d2
git worktree add --detach .local/audited23 e7251c3a68dfce6eb84428fdfaf42b75650022d2
python -B .local/audited23/Order67G11Evidence.py --archive evidence/Order67G11TwentyThreeVerification.tar.gz --replay
```

The evidence checker validates the source and import closure, dependency keys, recorded logs, exact theorem types and axiom reports against that revision. With `--replay`, it also reruns all 39 frozen arithmetic checks and compares their output with the archive. Its temporary replay directory uses pinned source inputs. Omitting `--replay` performs the same evidence inspection without rerunning the arithmetic. If the detached worktree already exists, verify its HEAD is the exact source revision and reuse it; do not run the worktree-add command again.

## Rebuild the Lean project closure

Use Lean **4.33.1**, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and a FormalConjectures checkout at **`9097e2f90e66d2f6244209cb1c07f7120d17ec53`**, with its pinned Lake dependencies already installed and built. The recorded run used Windows; the source tools also accept non-Windows Lean executable paths.

After creating the detached worktree above, run the following from the package directory with the two installation paths replaced by their actual absolute locations:

```text
python -B .local/audited23/Order67G11Rebuild.py --revision e7251c3a68dfce6eb84428fdfaf42b75650022d2 --target Order67G11Audit --lean /absolute/path/to/lean --formal /absolute/path/to/formal-conjectures --reductions source --out .local/reproduce23
python -B .local/audited23/Order67G11Evidence.py --build .local/reproduce23 --archive .local/reproduce23.tar.gz
```

The rebuild output directory must initially be empty. If that same run is interrupted, add `--resume`; reuse is allowed only when all recorded inputs and output hashes match. The four generated `OMAReductions` sources are already included under `source/OMAReductions/` with their archived hashes.

Evidence collection runs the arithmetic replays automatically. The newly generated archive records the actual compiler/platform, library objects, logs and counts of that run; it is not expected to have the same archive digest as the original Windows record. The mathematical sources and exact theorem types must remain unchanged.

This contribution asserts the verified cutoff through 23 high vertices. It makes no claim about cases with at least 24 high vertices or a complete solution of the unrestricted order-67 problem.
