# Erdős 151: the order-67 cutoff through 23 high vertices

> **Theorem.** Every simple \(K_4\)-free graph on 67 vertices with at most 23 vertices of bare degree at least six has a safe set of at least 14 vertices. Consequently, its clique-transversal number is at most 53.

The [audited source revision](https://github.com/Drefetr/open-math-agents/tree/e7251c3a68dfce6eb84428fdfaf42b75650022d2) is `e7251c3a68dfce6eb84428fdfaf42b75650022d2`. The [endpoint file](source/Order67G11TwentyThree.lean) proves the following declarations in namespace `Erdos151.Order67`:

```lean
safe_fourteen_of_at_most_twenty_three_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4)
    (hc : highCount G ≤ 23) :
    ∃ T, 14 ≤ T.card ∧ Safe G T

transversal_of_at_most_twenty_three_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4)
    (hc : highCount G ≤ 23) :
    G.cliqueTransversalNumber ≤ 53
```

These types have only the displayed graph hypotheses. The child bounds, colouring cases and finite coverage arguments are discharged inside the proof.

## Definitions

An edge is **bare** if it belongs to no triangle of the original graph. A vertex is **high** if it has at least six bare neighbours; `highCount G` counts these vertices.

A set is **safe** if it contains neither a triangle nor both endpoints of an original bare edge. In a \(K_4\)-free graph, every maximal clique of size at least two is a triangle or a bare edge. The complement of a safe set therefore meets every such clique, giving the bound \(67-14=53\). This is the convention for nontrivial maximal cliques used by `G.cliqueTransversalNumber`.

Every neighbourhood is safe: a triangle inside it would create a \(K_4\), and an edge inside it already lies in a triangle with the root. Consequently, a counterexample with every safe set of size at most 13 has ordinary degree at most 13 everywhere.

## How the proof closes the exact-23 case

The earlier verified cutoff handles fewer than 23 high vertices. For exactly 23, the proof separates graphs according to whether their **marked edges**, the edges lying in triangles, admit a red/blue colouring with no monochromatic triangle.

A good colouring yields triangle-free comparison graphs. Proved edge lower bounds for those comparisons, together with local contact inequalities and corrections for sparse marked neighbourhoods, contradict the counterexample assumptions.

Without a good colouring, choose an edge-minimal noncolourable subgraph of the marked graph. Its active vertices have positive degree in that subgraph. The verified structural bounds give at least **21 active vertices**, total degree excess above eight of at least **eight**, and at least **88 edges**. These are proved structural conclusions, rather than numerical assumptions of the cutoff theorem.

The deletion argument tracks the union of all surviving critical supports. Its state records the live vertex count, internal marked-degree excess and residual bare-degree shortfall. Each selected deletion has a proved payment and a compatible state transition; termination uses a comparison on the actual remaining graph. A checked finite certificate covers all admissible initial states and continuations.

That recurrence supplies one of four graph inequalities. The final population certificates combine each alternative with the same retained sets and contact accounting. Their strictly negative upper bounds contradict the nonnegative graph score, excluding an exact-23 counterexample.

Useful formal interfaces are listed below; names follow `Erdos151.Order67.`.

| Declaration | Role |
| --- | --- |
| [`G11Core.Critical.twenty_one`](source/Order67G11CoreSizeTwentyOne.lean) | At least 21 active vertices in a critical core |
| [`G11Core.Critical.excess_eight`, `Critical.eighty_eight`](source/Order67G11CoreEight.lean) | Excess and edge bounds used by the deletion argument |
| [`G11Core.Flow.all_covered`](source/Order67G11FlowCover.lean) | Exhaustive coverage for the deletion recurrence |
| [`G11.TwentyThree.exclude67`](source/Order67G11TwentyThree.lean) | Assembles the graph alternatives and their checked certificates |

## Verification record

The frozen verification archive records a project build into an initially empty output directory, with source, dependency, object and log hashes checked before resuming after interruption.

| Check | Archived result |
| --- | ---: |
| Compiled project modules, including the audit driver | 481 |
| Imported modules covered by the transitive audit | 480 |
| Audited declarations | 15,894 |
| Validated endpoint signatures | 30 |
| Successful arithmetic replay logs | 39 |

The transitive audit permits only `propext`, `Classical.choice` and `Quot.sound`, including in private declarations. The endpoint signatures include the displayed original-graph results. The Python replays check the finite arithmetic separately; they are not assumptions of the Lean proof.

Archive: `Order67G11TwentyThreeVerification.tar.gz`  
SHA-256: `50832535e3d6b3a239c84496c67b245cd4bbae1192b1bd04f50ca43b63bf3b3c`

## Included sources and reproduction

The source package preserves the exact audited bytes. Its **453-module endpoint import closure** is accompanied by **28 already-audited modules needed to reproduce the original full audit**, **39 arithmetic replay programs**, **25 certificate/data files**, and the **two original verification tools**. The additional audit modules do not enlarge the two public result claims.

[manifest.json](manifest.json) is the complete source-and-evidence inventory. [VERIFICATION.md](VERIFICATION.md) gives the package hash check, archive inspection, arithmetic replay and source rebuild commands, with the exact Lean 4.33.1 and FormalConjectures pins. The archived proof was built using prebuilt external library dependencies; those prerequisites are identified explicitly.

The original [verification archive](evidence/Order67G11TwentyThreeVerification.tar.gz) is included unchanged. Its records were inspected during submission preparation; this submission does not claim a new Lean build or fresh execution of the 39 replays.

## Scope and attribution

This contribution covers the audited theorem through 23 high vertices and its supporting proofs. Graphs with at least 24 high vertices are outside this contribution; the unrestricted order-67 theorem and the all-orders conjecture are not asserted.

Contributed by **Drefetr**. Research and formalisation used a collaborative swarm of **OpenAI GPT 6.x agents (Luna, Terra, Sol and Astra)** and **DeepSeek 4.1 Flash agents**. The pinned source files and commit history retain the proof's provenance. Imported upstream reductions and Lean, Mathlib and FormalConjectures material retain their original attribution and licence notices.
