# Reduced H = 39 at order 67

**Individual floor raised.** Every minimal noncolourable marked witness spans all 28 lows. On the pinned projection the individual edge count M, the union edge count U and the induced marked edge count I satisfy

    127 ≤ M ≤ U ≤ I ≤ 129.

Every active deletion makes the inherited marked graph colourable. Every witness has maximum degree at most twelve. If M ≤ 128 it has at least M+1 triangles. All new conclusions here are outside Lean.

## Input and replay

The original publication checkout of `Drefetr/open-math-agents`, branch `research/order67-ten-high`, started at `5e293561975f2316af44f4aab2c2822dc96a08ac`. It was an ancestor of the comparison commit `1a9cb153674c52b2dcffd1f548fa3be8e15a7915`. The latter was recovered from the shared `Order67-40High.bundle` and checked in a separate worktree. There we ran the following in `order67_unified_interval/critical_transfer/round17`.

    python3 Impact.py
    python3 Frontier.py

The copy [Round17.csv.gz](Round17.csv.gz) is the complete unmodified After.csv.gz from that revision. SHA-256 is `306697cf17ff448cacfc17aded7ed00839643169dd35890c640f5e6d0bcdb0d6`. [Populations.csv](Populations.csv) comes from the same directory. Only the reduced H = 39 slice is acted on.

The 124- and 125-edge update started from the previous H39 publication `3c85b078c0dc89c619d86f4d8eed6b85cbcf1ddf`, fast-forwarded to `a7791e83fc69e8372c3fe3f38189e69462dde303` through `c53a340ca6216b5cb7eb74434019b77f83303cca` to publication base `4bfeeca051a18d461cc7260de663c5d4e6df7133`. The concurrent H36, H37 and H38 order-28 floors of 125 agree with the first step here. The later H34 and H37 corrections concern restoration credits. The integration update preserves the historical masks. The H39 price calculation uses active deletions and diameter, with no such collision credit. No other high-count exclusion enters the new proof.

The next stage starts at `d9995555a61d1c5cf8ebc093d3e559b0aa1556c7` after H39 checkpoint `3a7ec8314653d19416fa0a346e5db3e3e39d2e8f`. We reviewed the recent triangle extension, H37 and H38 exclusions and adjacent-light bounds (12a76f5, cd5c622, 574e6dc, 9e0dc2b, d999555). The order-28 witness certificate from `51113160c0a31608be0606ff070cafdda3dfa9e8` in H38/overlap applies directly after establishing the exterior colouring. No order-30 light graph bound enters.

Run from the repository root with Python 3.11+, Bash and GNU C++17 on Linux.

    bash order67_unified_interval/by_high/H39/replay.sh

This runs the proofs used for the ledger and checks the saved tables without rewriting them. Builds go to temporary storage. No optimisation solver or external Python package is needed. An optional argument is an absolute directory containing the historical seeds and catalogue, both hash-checked. For regeneration only, run `python3 -B Check.py --write` in this directory and then replay. The published inputs needed for compilation include `active_contacts/round3/Weighted.cpp`, `critical_transfer/round3/Seeds.py`, `critical_transfer/round5/Exterior.py`, their imports, `order67_exclude45/residual11_exc.txt` from the repository root and the TenLinks source in the repository's order67_lower33 tree. Older graph theorems remain dependencies. The script does not reconstruct the entire historical proof chain.

## Scope and separation

Use the [reduced hypotheses](../../integration/MiddleAudit.md), [definitions](../../integration/Proof.md) and [joint projection](../../integration/JointProof.md). The order-67 host is K₄-free, has no safe fourteen, maximum degree thirteen, diameter at most two and no nonempty partial signing giving both signs to every touched triangle. Bare edges lie in no triangle. A safe set contains no triangle and no bare edge. The inherited marked graph has no red/blue edge colouring avoiding monochromatic triangles. All restrictions preserve the labels in the host. The 39 highs have bare degree at least six. H denotes the reduced count. This does not determine the original count H₀.

Let Q be an edge-minimal noncolourable subgraph of the marked graph with its isolates omitted. The seven-position extension gives minimum degree eight. Hence Q can contain only lows. Write A for the union of the witness supports and a for its order. Use U = 4a+E/2 for the size of the edge union and I = 4a+e/2 for the induced marked size on A. D is the total active bare-degree shortfall from five. It equals e plus the marked cut and the total ambient degree shortfall from thirteen on A. X is the pure excess, the sum of (bare degree − 9)₊ over pure vertices. The notation X for a prescribed set in the local witness proof is separate.

At the comparison revision use critical transfer Round 13 for order at least 27 and Rounds 14–15 for at least 125 edges at order 27. Their embedded hypotheses hold at H = 39 in the interval 33–43, including for proper supports. This leaves only orders 27 and 28. At order 27 the complement of the witness contains 39 highs and one low. Its inherited markings are colourable because no minimal obstruction fits there. The same argument applies with all 28 lows in the witness. There is no assumption that the extra low at order 27 has high-vertex contact bounds.

1. **C27.** [A strengthened Hall inequality and 40-vertex weight check](I27.md) give at most 124 induced marked edges on any 27-set with internal marked minimum degree eight and colourable exterior. This contradicts the individual floor, excluding all 41 records at a = 27 and every omitted-active split at a = 28.
2. **H39-E125.** Independently, [cycle reversals](Cycle.md) rule out all eight 125-edge populations from Round 17. An order-27 witness omitting s active vertices forces U ≥ 125+8s−⌊s²/3⌋ by summing union degrees on the omitted vertices and using the K₄-free edge bound there. Here s ≤ 1. Just before deletion two, a surviving minimal witness is an original witness missing at least one active. Thus the nine j = 2 rows require equality at U = 133, with a degree-eight attachment to an exact 125-edge witness. Its impossibility holds before choosing any of the eight attachment positions. This also rejects that split in all j = 1 rows, which by themselves need not require it. In particular, spanning comes from the witness arguments, not from assuming greedy length one implies spanning.
3. **H39-M.** [Order-28 transfer](Span.md) uses the 39-position exterior, the 19-vertex remainder at degree eight, survival closure, reversed incidences and exact discharging with excess 2M−224. A single calculation for M ≤ 123 rejects the 121, 122 and 123 union layers. Two implementations produced identical 26,182 compressed small-root signatures. The integer prices and signature digest are checked in replay. The individual proof imports the 65-edge prescription theorem of Round 11 and the local link and extension arguments used in Rounds 12–17. [H39-T128](Cycle.md) supplies the further strict triangle bound independently of the discharging.
4. **H39-HW.** Enumerate all refinements of e,D by slack u, marked cut c, number n of mixed highs and internal bare count B. The [Hall certificates](Hall.md) imply e+2B ≤ 44. Combine them with [exterior weights and the single bare pair](Weight28.md) and the [mixed degree constraints](Prices.md). This removes all I ≥ 130.
5. **H39-P.** For each remaining X use [joint integer prices](Prices.md) at pure roots after active deletion. A bit is removed only when every remaining refinement fails. The first successful price per refinement is independently checked by [PriceAudit.py](PriceAudit.py). The coefficient of B is nonnegative, so it suffices to test the least surviving B for each fixed e,u,c,n and X.
6. **H39-M124.** [The 124-edge certificate](Step124.md) bounds the supply of surviving neighbours at larger vertices and matches demands along reversed incidences. Every local score is strictly negative while the sum is at least 424,192 even using only T ≥ M.
7. **H39-M125.** [The 125-edge certificate](Step125.md) uses strict triangle excess, [a boundary bound for failed prescriptions](Boundary62.md) and implications between two starts in a single link. The sum is at least 2,798,926 and all checked upper bounds are negative. Both individual exclusions hold even for witnesses in larger unions. The ledger charges these last two steps only for the prior live bits where the new individual floor exceeds U.
8. **H39-M126.** [The order-28 certificate](Lower/README.md) now uses [Boundary63](Boundary63.md) in the main ledger. Strict triangle excess and 28 total degree excess force a score of at least 32,934, whereas each root gives a negative score. The replay checks the H38 certificate and two independent searches including 523,020,536 large-root masks. [An additional nine-link argument](Light/README.md) covers the regular case directly. A 126-edge individual witness is impossible even when the union is larger.

## Exact residual and accounting

| Unit | Round 17 | Through 123 | After 124 | After 125 | After 126 |
|---|---:|---:|---:|---:|---:|
| (H,a,E,D) | 333 | 119 | 89 | 64 | 43 |
| (H,a,E) | 15 | 6 | 5 | 4 | 3 |
| (H,a,E,D,e,j) | 1,707 | 350 | 231 | 142 | 78 |
| Detailed record with X | 24,439 | 4,027 | 2,452 | 1,394 | 702 |

[Residual.csv](Residual.csv) preserves the input schema. Bit X of Xmask is the decision for X. Xmin and Xmax are the least and greatest set bits. The field near is the projection onto bits 67 through 80 shifted down by 67. No interval is filled in. [Removed.csv](Removed.csv) uses the same first six columns, followed by the removed mask and certificate ID. [Check.py](Check.py) regenerates the decisions in the order above. [Audit.py](Audit.py) independently expands both files to individual bit decisions and checks uniqueness, coverage, the groups and the digest of the labelled partition. Relabelling later cuts as live recovers the earlier partition digests. [Through125.csv](Through125.csv) is the byte-identical 1,394-pair residual published at 3a7ec83.

| Certificate | Keys with a removal | Removed pairs |
|---|---:|---:|
| C27 | 41 | 338 |
| H39-E125 | 9 | 76 |
| H39-M | 759 | 11,898 |
| H39-HW | 424 | 4,112 |
| H39-P | 472 | 3,988 |
| H39-M124 | 119 | 1,575 |
| H39-M125 | 89 | 1,058 |
| H39-M126 | 64 | 692 |
| Total mask rows | 1,977 | 23,737 |

There are 1,707 distinct removal keys. Different certificates can cover disjoint bits of the same key. [Groups.csv](Groups.csv) lists exactly the six groups (28,U,I,1) for 127 ≤ U ≤ I ≤ 129. The smallest key is (39,28,30,30,30,1) with X from 93 through 115. A surviving bit is only a necessary profile.

## Transfer

For a K₄-free graph F with a triangle-free prescribed set X, if no good colouring makes all edges of F[X] blue, then **at least 63 edges meet the complement of X** provided either |F| ≤ 23 and |X| ≤ 13, or |X| ≤ 9 at arbitrary order. This uses [the stronger computation](Boundary63.md) required by H39-M126. Replay it separately with `python3 -B Boundary63.py CACHE` in this directory, using the same seeds as the main replay. To make just that cache, create an empty directory CACHE and run `python3 -B ../../critical_transfer/round3/Seeds.py CACHE/seeds` here. The 62-edge version used for M = 125 is checked in the main replay. At eleven outside positions, independent enumerations matched the 88 and 29,488 terminal colour checks for the two budgets. At twelve positions in the stronger computation, Python and C++ independently obtained 40 profiles and 1,240,825 nodes with no surviving graph. Only the Python check is needed for this step.

The order-28 arguments require the stated host, degree, safety and link hypotheses and a colourable inherited exterior on the other 39 vertices. They do not require every exterior vertex to be high once that colouring is established. The active count and the exact number of highs still matter for the other ledger cuts.

The 27-set inequality 269e + 514B + 185u ≤ 10623 and the resulting 124-edge ceiling in [C27](I27.md) use no particular high count. They require the unaltered exterior colouring hypothesis, internal marked minimum degree eight and the stated host hypotheses. This lets another slice test a witness on 27 vertices even with extra lows outside it. Applying the individual 125-edge floor separately still requires its own hypotheses. No result for another high count or for the original high count is claimed here.
