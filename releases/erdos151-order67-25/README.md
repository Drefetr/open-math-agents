# Erdős 151: order 67, at most 25 high vertices

Prepared 16 December 2026 NZDT.

**Status: the 25-high theorem is implemented and reported Lean-checked. This branch prepares its frozen release; the matching full project-source rebuild and transitive audit through 25 remain pending.**

The complete archived source-build evidence currently published reaches 23 highs. That evidence is preserved here with its original revision and hashes.

## Mathematical result

For every simple K₄-free graph on 67 vertices with at most 25 vertices incident to at least six bare edges, there is a safe set of at least 14 vertices. Equivalently, the graph has a clique transversal of size at most 53.

A bare edge lies in no triangle of the original graph. A safe set contains neither a triangle nor an original bare edge. A high vertex has bare degree at least six; high count is distinct from independence number.

The two public declarations, in namespace `Erdos151.Order67`, are:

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

These endpoints have no additional rank, colouring, G15, coverage or numerical premises. The [25-high proof guide](../../Order67G11TwentyFive.md) explains the internally discharged completion, contact, comparison and deletion arguments. The [entry point](../../Order67G11.lean) imports the completed cutoffs through 25; the [endpoint file](../../Order67G11TwentyFive.lean) joins the exact-25 exclusion to the earlier cases.

## Frozen sources and evidence

| Item | Revision or status |
| --- | --- |
| Proof introduced | `4a5f79b72daa6acad5405883582e0c0daeaee0da` |
| Release source pin | `3dc61d9816226858a089f09e72dac22b4740de10` |
| Source tree | `0ae94f9af3b78fd876422796ab2410326e18c1aa` |
| Changes between proof introduction and source pin | Documentation and evidence only; Lean and replay sources unchanged |
| Checks reported through 25 | Both public endpoints passed Lean with precompiled imports; all 53 arithmetic replays passed |
| Published full project-source audit | Through 23, at `e7251c3a68dfce6eb84428fdfaf42b75650022d2` |
| Matching full source-build audit through 25 | Pending; no completed archive or digest is asserted here |

The [checkpoint](../../Order67ThirteenHighRound4Checkpoint.md) records the reported 25-high checks. The [23-high archive](../../Order67G11TwentyThreeVerification.tar.gz) contains the earlier 481-module project build, including its driver, and the transitive audit of 480 imported modules and 15,894 declarations. Its allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

The archived 23-high evidence does not certify the 25-high endpoints or their changed dependencies. [manifest.json](manifest.json) records this boundary explicitly and lists the exact theorem, tool, source and historical-evidence identities.

## Documents in this release preparation

| File | Purpose |
| --- | --- |
| [VERIFICATION.md](VERIFICATION.md) | Exact frozen rebuild, evidence collection and acceptance procedure |
| [ORCHESTRATOR.md](ORCHESTRATOR.md) | Focused handoff for completing the remaining verification and packaging |
| [UPSTREAM.md](UPSTREAM.md) | Research-PR precedents and the separate automated proof-submission requirements |
| [manifest.json](manifest.json) | Machine-readable source pins, theorem scope and verification status |
| [export-baseline.json](export-baseline.json) | Measured raw source inventory of the earlier audited proof |

The existing tools already support the 25-high milestone. A successful verification package is expected to validate **34 endpoint signatures** and **53 arithmetic replays**; the actual imported-module and declaration counts must come from the completed run.

## Remaining work

For this frozen release, complete or recover a source-matching project rebuild and transitive audit, publish its archive and digests, and update the evidence status.

For sharing this partial result upstream, prepare a focused research PR following the existing merged `research/` precedents, with reproducible sources and an explicit evidence boundary. The full order-67 result is not a prerequisite. An automatically checked proof submission is a separate route that requires an eligible exact target and a checker-compatible export; this preparation does not assign a target or reduction slot.

For the unrestricted order-67 theorem, the remaining mathematical cases begin at **26 highs**. Completing those cases is a separate research task. This milestone does not assert the unrestricted order-67 result or the all-orders Erdős 151 conjecture.

