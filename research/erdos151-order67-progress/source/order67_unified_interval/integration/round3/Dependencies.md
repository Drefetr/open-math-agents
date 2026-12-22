# Joint v1 dependency ledger

## Boundary of this version

The input tree is `96fccb65b0118e95225eca70b66634459e887db0`. Its only difference in order67_unified_interval from `35a58112dc83945441280707cd9e1dd2ca34ee56` is the added hall directory. The numerical inputs are unchanged. [Inputs.sha256](Inputs.sha256) pins this layer and the three historical manifests. [Outputs.sha256](v1/Outputs.sha256) pins the generated catalogue. The v1 numbers do not incorporate unpublished round-three specialist claims. Use the exact commit containing v1 for a replay if a later specialist revision changes a pinned file.

| Stream | Inputs used in v1 | Scope and outstanding compatibility |
|---|---|---|
| Critical transfer | [Order floor](../../critical_transfer/RoundTwo.md), [JointProof](../JointProof.md) | Every minimal witness has order ≥25 and lies on lows. A ceiling on the edges of one witness need not bound the entire induced excess for a larger union. |
| Inactive lows | [Rank](../../inactive_recurrence/Rank.md), [coverage](../../inactive_recurrence/Coverage.md), [restoration](../../inactive_recurrence/closure43/README.md) | Use the actual e,u,aa and mixed-count mask in the restoration join. No inference from a first-witness histogram or a displayed degree population. |
| Pure neighbourhoods | [FamilyJoin](../FamilyJoin.md), [five-root caps](../../pure_neighbourhoods/five/README.md) | Family tests and contact lower bounds are retained. Membership of all roots in one graph remains open. |
| Active contacts | [Terminal](../Terminal.md), [Partners](../../active_contacts/Partners.md) | Regenerated 1,705 partner inequalities and checked the common-population catalogue. Terminal partner existence and the signed-column model are imported graph arguments. |
| Simultaneous selection | [Transport](../Transport.md), [TwoEnds](../TwoEnds.md), [Two](../../simultaneous_selection/transition/Two.md), [Pages](../../simultaneous_selection/transition/Pages.md) | The 119 open original IDs use the Pages crossing restriction on the original graph. The promotion credit is applied only to the minimum-positive signing. Counts from an independently normalized host are never identified with those of a completed successor. |

The [historical proof ledger](../JointProof.md) gives the component revisions and [MiddleAudit](../MiddleAudit.md) records the inherited graph and comparison hypotheses. The full integration replay starts from published component inputs. It does not replace the earlier link censuses, upper and lower interval arguments or the graph-to-column proofs.

## Hall audit and new work

1. [Private groups](Private.md). Regenerate 138 relevant bases and check 18 labelled four-vertex graphs. Among 319,575 order-seven lists with one quad and nine triples, 33,508 pass initial propagation and zero survive full branching. At (d,z)=(8,16), the trivial capacity 40 suffices. Both the historical eight prices and the 87 new prices give identical floors under that weakening.
2. [Original Hall prices](../../hall/Order67HallStreams.md). At two bare contacts with one repeated position a failed insertion must meet the unique common neighbour via an internal bare edge. Assign the exterior vertex once to one blocking edge and its corresponding endpoint, even if both directions fail. Loss already pays V toward the 2V ceiling, so at most V remains. Each endpoint has at most five exterior contacts, giving the 10V aa allowance. With zero internal bare edges, unblocked independent partners can be added together. Each meets at most one old neighbour and the new partners are nonadjacent. The loss and payments use the same blocking mask. Taking the best allowed enlargement at each incidence and dividing by 13−d prevents reuse of the same root surplus.
3. [Crossing prices](CrossingHall.md). Use the additional internal marked degree floor eight, endpoint-specific reserves, a marked crossing price and the saving at the shared exterior position. The [integer verifier](CrossingHall.py) tests all local bounds. The separate [Venn audit](Direct.py) checks 1,884,860 cases requiring an explicit test, using the same floor function. Numerical discovery has no role in the replay.
4. [Joint enumeration](README.md). Rebuild the 119,655-row input, retain all possible bare counts at each slack, recompute X endpoints and near bits, test 26,977 signed queries with exact X masks and rejoin both signs at common original counts. The earlier cap, older two-sign join and new projections are distinct layers. Their reductions cannot be added across tables.

## Formal boundary

[Hall.lean](Hall.lean) has 11 axiom reports checked with Lean 4.33.1, each contained in propext, Classical.choice and Quot.sound. They cover the assigned exception budget, the three overlap bounds, summation with signed prices, five even caps, two conditional crossing consequences and the integer insertion interval. The 31 earlier integration reports have their own [scope](../Terminal.md). The new statements assume the relevant numerical inequalities or graph-to-count implications. The assignment of actual exceptions, safe insertions, concrete finite price verification, private graph generation, signed transport construction, terminal search and final contradiction are outside these Lean statements.

## What would close an endpoint

A proof that every 25-vertex embedded witness is impossible would exclude H=42. Alternatively a bound 2(X−E)≤123+7r for the reduced H=42 host would contradict its lower bound. For original H=33 it would suffice to obtain this upper bound on at least one of the two designated completions of each origin. These are open targets. Excluding only the 86 equality rows leaves strict-surplus routes. The current projection still permits incompatible vertex, deletion, neighbourhood and triangle assignments.
