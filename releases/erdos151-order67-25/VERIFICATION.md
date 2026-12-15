# Verification plan for the frozen 25-high milestone

## Scope and evidence boundary

The proof-source pin is `3dc61d9816226858a089f09e72dac22b4740de10` (tree `0ae94f9af3b78fd876422796ab2410326e18c1aa`). It contains the 25-high proof introduced at `4a5f79b72daa6acad5405883582e0c0daeaee0da`, together with its guide and the already published 23-high audit archive. The intervening changes are documentation and evidence files; the Lean and replay sources are unchanged.

The two public endpoints in `Erdos151.Order67` are:

```lean
safe_fourteen_of_at_most_twenty_five_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4)
    (hc : highCount G ≤ 25) :
    ∃ T, 14 ≤ T.card ∧ Safe G T

transversal_of_at_most_twenty_five_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4)
    (hc : highCount G ≤ 25) :
    G.cliqueTransversalNumber ≤ 53
```

The [checkpoint at the frozen pin](https://github.com/Drefetr/open-math-agents/blob/3dc61d9816226858a089f09e72dac22b4740de10/Order67ThirteenHighRound4Checkpoint.md) reports that both endpoints passed Lean with precompiled imports and all 53 arithmetic replays passed. Those are reported checks. A matching complete project-source rebuild and transitive audit through 25 are still required for this release.

The latest published complete source-build evidence reaches 23 highs at `e7251c3a68dfce6eb84428fdfaf42b75650022d2`. Its 481 compiled project modules include the audit driver; the transitive audit covers 480 imported modules and 15,894 declarations. It validates 30 exact endpoint signatures and contains 39 arithmetic replay logs. The archive has already been independently inspected and its recorded evidence hashes checked. It is supporting historical evidence, not an audit of the 25-high source closure.

Comparing that manifest with the complete frozen 25-high Git tree finds 472 unchanged tracked sources, five changed tracked sources, and four archived generated reductions. The changed files are `Order67G11SmallLinks.lean`, `Order67G11MixedPoint.lean`, `Order67G11MixedSecant.lean`, `Order67G11.lean`, and `Order67G11Audit.lean`. The 25-high closure also adds modules outside the old manifest. This is why the earlier audit cannot stand in for the new full-closure check. The freeze deliberately precedes the later `Order67G11LowPoint.lean` refactor.

| Existing 23-high evidence | SHA-256 |
| --- | --- |
| `Order67G11TwentyThreeVerification.tar.gz` | `50832535e3d6b3a239c84496c67b245cd4bbae1192b1bd04f50ca43b63bf3b3c` |
| `manifest.json` | `e2811c69685e455ff072545c1184c645f18128036b74110bebb329cbc4fcfdb0` |
| `logs/Order67G11Audit.log` | `cc108dab8c7cb920ab4929f8d271b75b474886f070e6be5b3503d861da789002` |

## Prerequisites

Use a checkout containing the frozen revision and the two existing tools, `Order67G11Rebuild.py` and `Order67G11Evidence.py`. The rebuild tool reads proof sources from the specified Git revision, not from uncommitted proof files.

The recorded verification environment uses Lean **4.33.1** (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with its installed Lake dependencies. The default tool locations are `open-math-agents/.oma/toolchain/bin/lean.exe` on Windows (or `lean` on other systems) and `open-math-agents/.oma/formal-conjectures`, relative to the project root. Pass `--lean <absolute executable path>` and `--formal <absolute formal-conjectures checkout path>` to the rebuild if the existing installation is elsewhere.

The current review container has Python and Git but no `lean`, `lake`, or `elan` executable. No new Lean build was run here. The commands below are intended for the existing formalisation environment; installing another toolchain is unnecessary if that environment is available.

The tool's `--plan` mode also calls Lean to identify its version, so it is not a Python-only substitute for the missing compiler.

## Reproduce the frozen proof

Run from the project root. The commands use new output paths and work in PowerShell as well as ordinary shells; the first directory command is Python for portability.

First validate the existing archive and extract the four generated upstream reduction sources it supplies:

```text
python -B Order67G11Evidence.py --archive Order67G11TwentyThreeVerification.tar.gz --sha256 50832535e3d6b3a239c84496c67b245cd4bbae1192b1bd04f50ca43b63bf3b3c
python -c "from pathlib import Path; Path('.local/g11-record23-release25').mkdir(parents=True, exist_ok=True)"
tar -xzf Order67G11TwentyThreeVerification.tar.gz -C .local/g11-record23-release25
```

Then rebuild the entire frozen project closure, including the transitive audit driver:

```text
python -B Order67G11Rebuild.py --revision 3dc61d9816226858a089f09e72dac22b4740de10 --target Order67G11Audit --out .local/g11-release25-3dc61d98 --reductions .local/g11-record23-release25
```

The output directory must initially be empty. If this exact run is interrupted, repeat the command with `--resume`. The tool reuses only successful objects whose source, dependency, object and log hashes match. The external Lean and Lake library objects are prerequisites; this process rebuilds the project closure, not all external libraries.

Once the build exits successfully, collect the evidence:

```text
python -B Order67G11Evidence.py --build .local/g11-release25-3dc61d98 --archive .local/Order67G11TwentyFiveVerification.tar.gz
```

Collection already runs all **53** arithmetic replays from the frozen revision, checks every compiled object and source, and verifies the resulting archive. Adding `--replay` to this collection command would run the replays a second time.

For an independent subsequent replay, use the archive hash printed by that successful collection:

```text
python -B Order67G11Evidence.py --archive .local/Order67G11TwentyFiveVerification.tar.gz --sha256 <published-25-archive-sha256> --replay
```

The final hash is an output of the actual build and collection. Do not substitute the 23-high hash or invent a 25-high hash before the archive exists.

## Acceptance conditions

The existing tools enforce the following checks:

1. The manifest identifies the exact frozen revision and `Order67G11Audit` target. Every source in its dependency closure matches that Git tree or one of the archived generated reductions.
2. Every project-module compilation has return code zero. The recorded source, dependency, object and log hashes agree. The compiled-module inventory and audited imported-module inventory agree exactly after excluding the driver.
3. The audit accepts only `propext`, `Classical.choice`, and `Quot.sound` in the transitive dependencies of the project declarations, including private declarations.
4. The exact 25-high types above are printed with no additional caller premises. The evidence validator should report **34 endpoint signatures**: 26 safe-set/transversal endpoints for cutoffs 13 through 25, and eight conditional or closed stage endpoints. The driver prints additional supporting declarations; 34 is the number of public signatures validated by the evidence pack.
5. All **53** required arithmetic replay logs are present and successful: the earlier 39, six for the 24-high extension, and eight for the 25-high extension.
6. The archive, manifest and audit-log SHA-256 digests are published with the actual module and declaration counts. Those counts must be taken from the completed run, not copied from the 23-high audit.

When these conditions pass, add the archive and its digest record to the release branch and update its verification status. This is the remaining verification gate for the frozen milestone; the mathematical endpoint already exists in the pinned sources.

## Tool and source identities

| File | Git blob |
| --- | --- |
| `Order67G11TwentyFive.lean` | `858c2e67cc654cb0819b72481cd443694db79afd` |
| `Order67G11Audit.lean` | `ffa5592b558774abee55acdd6b5ebd3784457028` |
| `Order67G11Rebuild.py` | `9542a7bc1659ccf87c523ffb8f55384b10cf3b96` |
| `Order67G11Evidence.py` | `ba46e7cfca320ad63a2ff80b73cde2a7f69b8209` |

The [25-high proof guide](https://github.com/Drefetr/open-math-agents/blob/3dc61d9816226858a089f09e72dac22b4740de10/Order67G11TwentyFive.md) gives the graph argument and the eight new replay commands. The [earlier verification guide](https://github.com/Drefetr/open-math-agents/blob/3dc61d9816226858a089f09e72dac22b4740de10/Order67G11Proof.md#reproduction) describes the library prerequisites and source-build model.

