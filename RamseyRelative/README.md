# Erdős 151 for K₄-free hosts · Ramsey-relative recurrences

The new results here have mathematical proofs and reproducible arithmetic
or finite graph checks. **The uniform comparison remains open.** The
most useful change is that a terminal graph can now be enlarged in some
cases without any numerical Ramsey input. No existing certificate or
Lean import was changed. The isolated Lean source drafts are uncompiled.

This directory is based on
[ba4f5c67](https://github.com/Drefetr/open-math-agents/commit/ba4f5c67be557c049fca4b239f1557d428ade9cd),
the refreshed head of `general-n-parametric-theorem` at the start of this study.

## When all four outside transversals can be bipartite

[The component argument](Components/README.md) gives a negative
answer even when all four orientations pass the top and near tests.
With the two original anchors fixed, the outside support can be
forced to have size $2(C-3)$. Every component colouring then
supplies its own missed lower trace. The obstruction survives
live deletions and all good terminal signings. Changing one anchor
contact suffices on these examples.

## Bipartite transversals and the three ranks

[The seven-site investigation](Bipartite/README.md) gives a negative
answer with the two original anchor rows fixed. Every outside
transversal can be forced to contain an induced five-cycle on
both shores of both signs, even after every live route and every
good terminal signing. One contact change at an anchor suffices on
this family when the other five rows are free. There is also a
uniform neighbourhood exchange, an exact residual colouring test
and a lower-rank transversal supplied by opposite witnesses.

## A single outside transversal

[The private-maximum construction](Private/README.md) resolves the unique
outside transversal case for the one-bare alternating root. The pivot
also gives an induced extension by four vertices at one additional
unit of cap for triangle-free graphs with a vertex of degree at most
six, when the original cap is at least three. A separate seven-site
test can work without any intermediate three-site core. A failure
now needs both signed exteriors connected, with no outside transversal
on either shore of either sign.

## Shared exterior contacts

[Coupling the opposite triangles](Shared/README.md) gives a repair
when one shore has only near-level contact demands. A failure
forces odd alternating walks supported by maximum traces on every
shore of both signs. With singleton host intersections, five marked
exterior contacts at just one link vertex suffice, as do six if its
centres are nonadjacent. A separate family distinguishes adding
an old boundary edge from adding an exterior contact.

## Controlled boundary rewiring

[The boundary-deletion obstruction](Rewire/README.md) excludes every
subset of old boundary-edge deletions on both specified signs of
a 42-vertex host at cap twelve. One link addition suffices there,
and at any cap when the link contacts into the exterior are bare.
The proof reduces arbitrary repairs to a smaller transversal problem
and extends the prescribed live-route equivalence to deletion budgets.

## Simultaneous blockage on both signs

[The fixed-edge obstruction](Blockage/README.md) gives a 22-vertex
K₄-free host at cap seven where no two vertices can replace the
common root on either specified side with all other adjacencies
fixed. Two shared exterior traces at size $C-3$ finish the obstruction.
One edge change repairs both sides. The study also gives a transfer
for mixed transversals, a family of high-degree obstructions and
an equivalence for prescribed live routes.

## One bare neighbour and the alternating four-cycle

[The common exterior](Alternating/README.md) gives a repair when one
sign's maximum and near-maximum lists are contained in the other's,
and a more general partition test on a missing pair. The original
two supplements can fail on both signs after every live route.
The exact test for arbitrary new neighbourhoods distinguishes a
further constraint two levels below the exterior cap.

## Degree three on the two actual sides

[Competing transversals and repairs](DegreeThree/README.md) proves the
pair and marked-spoke hitting rules and a repair even for coinciding
solutions at nonadjacent spokes. In a one-step failure any vertex
without old bare contacts has at least six old marked neighbours.
At exactly six, only one signed link pattern survives, and it allows
a reduction to degree two. [Forced-sign examples](DegreeThree/Forced.md)
separate failure of the proposed local tests under every signing
from failure to repair the whole side.

## Degree-two folding and blockers

[The folding study](Folding/README.md) gives an exact odd-cycle
formula for the maximum number of folds in an independence-critical
side. Pooling the cap also pays for removals on five-cycles. In a
one-deletion failure at cap at least four each side has at most two
degree-two vertices. If there are two they are adjacent, with a
prescribed external neighbourhood. [The paired argument](Folding/Paired.md)
uses both actual signs, and [the Ramsey-gap equivalence](Folding/Critical.md)
explains a limitation of working on just one abstract blocker.

## Joint trace follow-up

[Coupling both terminal sides](Traces/README.md) gives a full-batch
test, a mixed gluing construction, a stronger paid-width inequality,
and full restoration on several noncolourable families with unbounded
debt. It also gives live examples with identical original-link trace
profiles on both sides but arbitrarily different costs of changing
bare spokes when old guard edges stay. Both admit unrestricted recovery.

## Results to use first

1. [Gluing](Gluing.md) gives a simultaneous extension by pairs of old
   vertices, a block recurrence, a separator test, a smaller-cap induction
   test and two links to the paid deletion ledger. For example, write
   $M=M_3$. If $B$ is a simple triangle-free graph on the indices with
   $\deg_B(i)\le M(c_i)$, then
   $M(\sum_i c_i)\ge\sum_i M(c_i)+|E(B)|$.
   For a safe set of size $0<j<C$, let $h$ be the fewest other vertices
   one must discard to make every remaining ambient-safe subset extend
   that set. Under smaller-cap induction it suffices that $h\le M(j)+1-j$. The count is an explicit vertex-cover problem.
2. [Selective completion](Selective.md) gives an exact test for a class
   of allowed edge additions and a sufficient local exchange. It extends
   the seven-cycle to eight vertices at cap three even though no choice
   of just the new vertex's neighbourhood works.
3. [A switch obstruction](Obstruction.md) shows that the same host,
   deleted vertex, both degree lists and both independence numbers
   can conceal different answers for a designated side. It holds at
   every $C\ge15$. The host is colourable. The example does not preclude
   using the other side, changing the old graph or exploiting liveness.
4. [Energy](Energy.md) proves the proposed potential, a stronger bound
   when no witness crosses a lost set, and a recurrence with one integer
   budget shared across steps. [Contacts](Contact.md) proves the requested
   inequality for arbitrary $Y$, strengthens the missing-contact allowance
   and explains when testing several sizes matters.
5. [Controls](Controls.md) replays all three archived grids and changes
   just the discount. With the same directions the scalar substitution
   misses 7, 18 and 1 cells at caps 19, 20 and 21. The integer recurrence
   preserves all three covers. The results concern only those substitutions.

## Target and induction

A safe set contains no triangle and no bare edge, where bare means in
no triangle of the ambient graph. In a triangle-free graph the safe
sets are exactly the independent sets. Thus $M_3(C)\le M_4(C)$. A
safe set measured in an induced subgraph stays safe in the host, so
one may restrict a first failing cap to order $M_3(C)+1$. Existence
of a triangle-free comparison of order $n$ at cap $C$ is equivalent
to $n\le M_3(C)$ by restriction. These arguments include the empty
graph at cap zero.

Induct on $C$ with hypothesis that for *every* $b<C$ each capped
K₄-free graph admits a triangle-free comparison on the same number of
vertices with independence at most $b$. This is available for any
induced remainder whose reduced safe cap has been proved. A comparison
obtained by induction has no assumed correspondence between its independent
sets and the original safe sets. The constructions in (2) and (3) of
[Gluing](Gluing.md) only use orders and independence bounds on those
blocks. Stronger compatibility requirements are needed for prescribed
interfaces.

## Proof inventory at the base revision

The Lean entries below describe the supplied source proofs. Their
existing kernel reports are upstream. The current run checked source
and replayed the numerical inputs, without rebuilding Lean.

### Graph transition and conservation

| Source | Reusable statement and boundary |
|---|---|
| [Intrinsic20](../Cap19Research/AdaptiveClosure/lean/Intrinsic20.lean) | The witness project supplies $Q=20,\beta=16$ for K₄-free hosts at arbitrary order. |
| [Trace19](../Cap19Research/AdaptiveClosure/lean/Trace19.lean) | `adaptive_walk_route` takes noncolourability, cap, K₄-freeness and witness floors. It produces one paid walk, route and colourable final restriction. A failed trial consumes no step. |
| [Selection](../Cap19Research/AdaptiveClosure/lean/Selection.lean) | `Route.record` records the set before each deletion. `Series.threshold` realises the actual prefix above a threshold strictly exceeding the final live maximum. `Series.bill` includes the last pick. A Series alone forgets the stopping rule and final colouring. |
| [Prefix19](../Cap19Research/AdaptiveClosure/lean/Prefix19.lean), [SeriesPrice](../Cap19Research/AdaptiveClosure/lean/SeriesPrice.lean), [VariableCost](../Cap19Research/AdaptiveClosure/lean/VariableCost.lean) | The two loss indicators can overlap. The suffix estimate uses a common root slack. The variable version takes a proved lower schedule and independent prices for the two discounts. [Variable.md](../Cap19Research/AdaptiveClosure/Variable.md) describes touch iteration and distinguishes optional tests. |
| [JointLoss](../Cap19Research/AdaptiveClosure/lean/JointLoss.lean), [JointPayment](../Cap19Research/AdaptiveClosure/lean/JointPayment.lean) | Exact twelve, larger split and whole loss counts share one slack constraint. Payment prices use initial excesses to bound savings. A schedule of lower excesses alone cannot upper-bound savings. |
| [LoadLedger](../Cap19Research/AdaptiveClosure/lean/LoadLedger.lean), [PairCredit178](../Cap21Research/lean/PairCredit178.lean) | Width, inactive load, payment and marked credit refer to a common remainder. Credit splits into initially exterior marks and missed internal marks. |
| [CappedSuffix](../Cap21Research/lean/CappedSuffix.lean), [ReachEnergy](../Cap21Research/lean/ReachEnergy.lean) | The suffix theorems quantify over $C,n,Q,\beta$ despite their location. With $\beta\ge16$ each preliminary pick pays $\min(e,8)$ above the base. A shared large-loss flag retains another $e$ on small losses. Capacity uses the actual later bare count. |
| [TwentyReach](../Cap21Research/lean/TwentyReach.lean) | The supplied theorem fixes $C=21,t=20$. Its path double count is general. At that particular cap the proposed clipping does not change any valid product, because $r>0$ implies $q\le20$. |

### Comparison with triangle-free graphs

A good signing of the ambient marked edges on a set $F$ gives two
triangle-free graphs there. Both include the bare edges in $F$, and each
keeps one marked colour. An independent set in either side avoids bare
edges, and a triangle of the host in it would be monochromatic on the
other side. Hence every such set is ambient-safe. This proves the entire
colourable branch at $F=V$, using the side construction in
[ReachGate176](../Cap21Research/lean/ReachGate176.lean) before its
numerical contradiction.

In a triangle-free cap-$C$ graph of order $N$, deleting a vertex and
its neighbourhood leaves a cap-$(C-1)$ graph, since that vertex can be
adjoined to any remaining independent set. Let $f$ be a lower edge
bound there. For degrees $d_v$, summing the surviving edge counts
over the deleted roots gives $N|E|-\sum_v d_v^2$. Indeed the deleted
neighbourhood is independent and each removed edge is counted by
exactly one neighbour of the root. Thus
$$
 \sum_v \left[2(d_v^2+f(N-1-d_v))-Nd_v\right]\le0 .
$$
Strict positivity degree by degree excludes a comparison graph.
[Comparison19](../Cap19Research/AdaptiveClosure/lean/Comparison19.lean),
[Comparison20](../Cap20Research/lean/Comparison20.lean) and
[Comparison21](../Cap21Research/lean/Comparison21.lean) encode
successive floors. [PairedBridge](../Cap21Research/lean/PairedBridge.lean)
instantiates the terminal child floor at cap 21. The paired test keeps
the two actual degrees on the same remainder. They need not agree even
on an initially inactive vertex.

At 21 the strict test has margins $92,1,-30,-55$ at orders
$176,173,172,171$. Even perfect noncolourable prices do not repair a
failed strict comparison. Under the relative formulation a colourable
host is already handled. The two final sides in the other branch have
order $n-k-1$. Neither their existence nor the smaller-cap hypothesis
by itself recovers the missing $k+1$ vertices.

### Finite separation

[PriceModel](../Cap19Research/AdaptiveClosure/lean/PriceModel.lean)
parameterises row validity, signed cuts and child degree lines, but a
model still needs a proved host bill, a child floor and coverage.
[ReachLower176](../Cap21Research/lean/ReachLower176.lean) fixes the
host and order, shifts the old host price, chooses 19 survivors with
the last vertex, and prices the shared count.
[ReachFit176](../Cap21Research/lean/ReachFit176.lean) specifies the
admissible row maxima, paired lines, funded penalty and strict target.
[ReachGate176](../Cap21Research/lean/ReachGate176.lean) combines lower,
terminal and upper bounds conditional on coverage and uses the separate
strict degree test to obtain noncolourability.
[Endpoint176](../Cap21Research/lean/Endpoint176.lean) imports the
certified cover and lifts the exclusion. None of these last implications
asserts coverage for every cap and order.

## Proposed state and transitions

Keep the following data together, with the original marked and bare
relations fixed. A numerical relaxation can forget information only in
the direction that retains all possible graphs.

| Stage | Data and transition |
|---|---|
| Root | Keep $C,n$, the support $A$ of all witnesses, $s=\lvert A\rvert$, exterior $I$, the per-vertex marked and bare degrees into each part, and witness floors. In a noncolourable host an active vertex has at least eight marked neighbours in $A$ and degree at most $C$, so $C\ge8$. |
| Before pick $i$ | Keep remaining $P_i$, live $U_i$, $L_i=\lvert U_i\rvert$, marked excess $E_i$, $e_i(v)=d_{U_i}^{m}(v)-8$, remaining bare degree $B_i(v)$, and peak of $3e_i+2B_i-2(C-8)$. Store the time label at each choice. |
| Preliminary step | Pick a peak maximiser, remove it from $P_i$, recompute live support and debit the actual live shrinkage. Keep $L_i-Q-(k-i)$ and $E_i-\beta-8(k-i)$ on the same path for a proposed length $k$. Apply the suffix recurrence and the capacity and touch forecasts in [Energy](Energy.md). |
| Every deletion | Add $16+2e_i+4B_i$ to $p$, marked neighbours in $P_i\setminus U_i$ to credit $\gamma$, and the initial exterior load $2h+r$ to the inactive bill. Preserve the crossings. |
| Terminal | Before the final deletion there are still $Q$ live vertices or more and $E_k\ge\beta$. Keep the actual stop rule. Pick the common live pool containing the last choice. Apply [Contacts](Contact.md) on its subsets. Delete that vertex to get $F$. |
| Reverse | Keep the two actual sides on $F$, their boundary adjacency and top independent-set traces, with debt $d=k+1$. Use the exact update in [Gluing §4](Gluing.md), or add whole batches via pair completion, the block rule or [selective completion](Selective.md). Re-evaluate the profile after changes. |

**Remaining bridge.** For a first failing cap, show that every hypothetical
noncolourable host of order $M_3(C)+1$ either contradicts the necessary
conditions or supplies a triangle-free graph of the full order at cap
$C$. A sufficient target is the existence of one route and good terminal
colouring for which a sequence of the proved extensions pays the whole
debt, possibly after a smaller-cap split. This sufficient target may be
stronger than the conjecture. Neither a universal extension for a fixed
side nor a guarantee for these particular moves is proved. The
K₄-containing case is a separate problem. Even the safe-neighbourhood
argument for $d_v\le C$ uses K₄-freeness.

## Lean implementation order

The workspace contained no Lean compiler, Lake or Mathlib installation.
The following drafts are isolated from the endpoint. No verification
by Lean is claimed.

* [Anchor.lean](Anchor.lean) gives `completion_cap` under the four
  incidence requirements and disjointness. It represents a cap by absence
  of an independent injection from `Fin (C+1)`. First bridge that predicate
  to an independence bound on a finite simple graph. Then prove
  `block_triangleFree (hB : B.CliqueFree 3) (hh : ∀ i, (H i).CliqueFree 3) (ha : DistinctAnchors a) : (blockGlue H B a).CliqueFree 3`
  and derive (2) by counting the disjoint sum.
* [Potential.lean](Potential.lean) imports `SeriesPrice` and gives
  `potential_step` and `potential_suffix` with the rational slope
  cleared. Use `JointLoss` for parity and the twelve-vertex lemma.
  Prove the no-split case and the finite minimum by induction on the
  series as specified in [Energy](Energy.md).
* Generalise the contact sum and the common reserve using the signatures
  in [Contacts](Contact.md). Then define the exact deletion profile
  on finsets, prove `profile_add (hi : Independent H A) (sub : A ⊆ B) (r : R ⊆ B) : profile (addStar H A) R = max (profile H R) (1 + profile H (R ∪ A))`
  for old $R$, and connect the terminal graph using `side_triangleFree`
  and `side_cap_of`. The source-level cap remains an explicit
  hypothesis at every extension.

[Reproduction commands and exact control tables](Controls.md) ·
[Captured output](Checks.txt)
