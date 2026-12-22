# The order-67 master theorem

[Master.lean](Master.lean) proves the **conditional** order-67 instance of
`erdos_151.variants.cliqueFree_four`. The Ramsey upper bound is proved.
Three groups of hypotheses remain open. They are listed below.
The result makes no claim about other orders.

```lean
import order67_lean.master.Master
open Erdos151.Order67

#check Master.upper67
#check Master.Lower.ofSearch
#check Master.reduced33
#check Master.exclude33
#check Master.reduced34
#check Master.reach33
#check Master.small_cut_bounds
#check Master.pure_mass
#check Master.privateChecks
#check Master.cell_width
#check Master.bounded34
#check Master.trial34
#check Master.enter34
#check Master.noPure34
#check Master.exclude34
#check Master.reduced35
#check Master.order32_edges
#check Master.exclude35
#check Master.reduced36
#check Master.support22
#check Master.order31_edges136
#check Master.exclude36
#check Master.reduced37
#check Master.order30_edges132
#check Master.exclude37
#check Master.reduced38
#check Master.order29_edges129
#check Master.exclude38
#check Master.reduced39
#check Master.order28_edges126
#check Master.exclude39
#check Master.lower30
#check Master.lower28
#check Master.reduced_ceiling
#check Master.master67
#check Master.master67_of_reduced
#check Master.master67_of_safe25
#print axioms Master.master67
```

The [consumer](Consumer.lean) checks the three-argument application
`master67 catalogues lower local28` and both variants
with a separate endpoint. Each application must have the following type.

```lean
∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 →
  G.cliqueTransversalNumber ≤ 67 - Erdos151.H 67
```

Here `Erdos151.H 67` is the Ramsey function. In case names such as H34,
the number counts high vertices, those of bare degree at least six.

## The Ramsey inequality is proved

[Circulant.lean](Circulant.lean) proves `Master.upper67 : Erdos151.H 67 ≤ 14`
with no hypotheses. Label the vertices from 0 to 66. Join two vertices
when their difference modulo 67 is in the set ±{1, 5, 12, 19, 22, 28, 30}.
The positive differences are encoded in the mask `0x4408120a050481022`.
No sum of two allowed positive differences is allowed, ruling out
triangles by ordering the three vertices.

Translate a nonempty independent set by subtracting its least label. Its
cardinality and all positive differences are preserved. Removing zero
and its neighbours leaves 52 candidates for at most 13 further vertices.
[Search.lean](Search.lean) pairs adjacent candidates to bound an independent
set. Where the pairs give an insufficient bound, the search checks both
omission and inclusion of the first vertex. Inclusion removes its forbidden
neighbours. Running out of depth requires a successful cover. Lean proves
the checker sound for arbitrary difference masks and evaluates this
instance in the kernel. No external search result enters the proof.

## Excluding at most 32 highs on the completed graph

[Endpoint.lean](Endpoint.lean) proves `Master.reduced33`. A capped,
noncolourable K₄-free graph with no admissible signing after completion
has at least 33 highs given just `Local`, `Selection32.Nine34` and
`ComparisonFloors.Ten`. The [consumer](Consumer.lean) checks this type
separately. It takes no middle price, contact estimate, H32 comparison,
late catalogue or terminal ledger as an input.

* [Room.lean](Room.lean) selects an exterior set without assuming a high
  count when at most 43 vertices are active. Suppose a smallest witness
  has order at most 26. Reserve 24 inactive vertices. Outside both sets
  choose 17 vertices minimising the number of internal edges. Any witness
  on these 17 vertices has order r at least that of the smallest witness.
  There are at least 26−r unused candidates. Exchanging a witness vertex
  for each candidate forces at least r−8 contacts into the witness per
  candidate. The spare incidence budget is 5r minus its excess. The weak
  density bound contradicts this for every r from 12 to 17. Thus the
  chosen 41-set admits a colouring, and the early catalogue gives the
  witness order floor 27. At 26 highs the earlier density-free selection
  remains available.
* [LiveGain.lean](LiveGain.lean) proves an eight-unit decrease in the
  internal excess at each live deletion. A witness meeting the new live
  set pays by its edge cut. A disjoint witness pays by its own excess.
  This works for every support size under the density tests.
  [Payment.lean](Payment.lean) counts bare and marked incidences along
  one actual deletion sequence. Marks outside the current live set are
  credited separately for the terminal trimming step.
* [Choice.lean](Choice.lean) chooses a live vertex minimising
  ℓ = 13 − live marked degree − remaining bare degree. Write q for
  its live marked degree minus eight. This pays 36 − 4ℓ − 2q.
  [Debt.lean](Debt.lean) bounds the new debt by the old debt plus
  5 − 2(ℓ + q). [Drop.lean](Drop.lean) charges at least 8 + q units of
  excess whenever the next state remains noncolourable.
* [Budget.lean](Budget.lean) counts backwards from the first colourable
  set. For n+1 deletions let b be 18 plus the sum of 8+q for the first
  n steps. The initial live set has at least 27+n vertices. The initial
  excess e is at least b. With debt D, the quantity g = D−b bounds the
  sum of the slacks, so ℓ ≤ ⌊g/(27+n)⌋. After a nonterminal step the
  next g is at most g+13−2ℓ. [Allowance.lean](Allowance.lean) proves the
  resulting recurrence monotone and checks 2,376 pairs (n,g) in the
  kernel. The proof uses the same vertex for every inequality.
* For t active vertices, loss ⌊(3t+9e+7D−107)/7⌋ suffices when e ≤ 97.
  Replacing 107 by 57 covers e through 102. At 26 highs the checked price
  gives e ≤ 92. [Lower.lean](Lower.lean) applies the stronger loss to
  the existing wide price.
* [Signing.lean](Signing.lean) signs the spokes of any nonempty
  bipartite marked link using the two colours. Every touched triangle
  contains both signs. A retained independent set missing only one
  neighbour would give such a link, as would marked degree two.
  Consequently both the star and leaf savings vanish. Crossing credit
  starts at zero and never decreases, so `trimming` holds at every
  walk length, including at 26 highs.
* [EndpointPrices.lean](EndpointPrices.lean) transports the 26-high prices
  to all smaller high counts. A separate full price for 0–12 gives
  full excess at most 99 there and the uniform ceiling is 102.
  [Endpoint.lean](Endpoint.lean) applies the same deletion argument
  when t ≤ 43, which includes all cases with 24 or 25 highs.
* For t ≥ 44 there are at most 23 highs. The checked dual price in
  [LargePrice.lean](LargePrice.lean) gives 4e − D ≤ 21, where e is
  induced excess and D is active debt. A walk of length j has 8j ≤ e
  and pays at least 16j. Since e ≤ 102, it suffices to check
  `338 ≤ val strong13 (67-j) + 14*j` for j from 0 to 12. Lean checks
  all thirteen values and derives the endpoint payment. No additional
  hypothesis about large supports or stopping times is needed.
* [Restricted.lean](Restricted.lean) proves that a vertex of degree d
  and bare degree b either is pure or has at least five marked neighbours.
  In the second case its retained set has size at most d−b−2. These
  restrictions apply to the actual completed links. The two new prices
  check the vertex inequalities only on these possibilities. They use
  the ordinary checker for the other columns and have zero private rates.
* [ReducedFull.lean](ReducedFull.lean) uses the same price on the high
  and low populations. Monotonicity gives **full and induced excess at
  most 88** at every high count through 31. The graph theorem
  `reduced_ceiling` needs only the small link census, K₄-freeness, the
  safe cap, no signing and completion. The earlier bounds in
  [Ceiling.lean](Ceiling.lean) still apply outside this argument.
* At 27 highs the walk has n+1 deletions with 18+8n ≤ 88, hence n ≤ 8.
  [Reduced27.lean](Reduced27.lean) checks all 1,944 pairs of n and the
  slack bound g from 0 through 215. The terminal comparison contradicts
  [ReducedSlice.lean](ReducedSlice.lean) for every resulting payment.

### 28 highs

[WeightedBudget.lean](WeightedBudget.lean) follows the
[weighted deletion argument](../../order67_lower/StrongerDeletion.md).
The potential is 29 times the residual mass minus the sum of vertex fees.
[FeeStep.lean](FeeStep.lean) charges the fee change to the vertex actually
deleted. [LastChoice.lean](LastChoice.lean) bounds the joint cost of slack
and excess at the final step. Summing back from the first colourable
remainder gives the payment for the retained links.

[WeightedPrice.lean](WeightedPrice.lean) adjusts the vertex and cut
columns and retains the contact inequalities for those same links.
[Exclude28.lean](Exclude28.lean) checks the four archived price vectors
on even excesses 18–22, 24–38, 40–54 and 56–88. The last two estimates
use 45 and 275 units of the respective price margins. Each adjusted
upper bound still contradicts the payment.

### 29 highs

[Upper29.lean](Upper29.lean) uses the three archived prices at 32, 40
and 48 with the loss from the actual [live deletion](../../order67_lower/LiveDeletion.md)
in place of the historical cut. [DropBound.lean](DropBound.lean) and
[Ratio.lean](Ratio.lean) justify the transitions and the choice of a
vertex. [Recurrence29.lean](Recurrence29.lean) checks that every allowed
choice meets the loss bound. [Slices29.lean](Slices29.lean) covers the
36 even excesses from 18 to 88 and 191 debt values from 0 to 190.
[Exclude29.lean](Exclude29.lean) handles the cases requiring a sharper
support bound or a shorter walk.

For excess 18 or 28 and debt at most 34, [Small29.lean](Small29.lean)
uses a separate weighted comparison. After one or two deletions the
[terminal bounds](SmallTerminal.lean) at orders 66 and 65 give the
loss needed to apply the same prices. [Lower.lean](Lower.lean) combines
both exclusions in `through29`, independently of the payment and price
inputs for larger high counts.

### 30 to 32 highs

[ForceWalk.lean](ForceWalk.lean) charges the neighbours that disappear
with each deleted vertex. [AcrossRows.lean](AcrossRows.lean) accounts for
contacts between active and inactive lows. [Exclude30.lean](Exclude30.lean)
and [Exclude31.lean](Exclude31.lean) apply three signed prices each.

[Force32Walk.lean](Force32Walk.lean) proves excess drops of at least
8, 14, 18 and 22 for zero, one, two and at least three forced neighbours.
[Full32.lean](Full32.lean) and [Upper32.lean](Upper32.lean) first bound
induced excess by 78 and then by 20. [Debt32.lean](Debt32.lean) bounds
debt minus excess by seven. This also bounds the number of crossing marks.
[SevenCut.lean](SevenCut.lean) proves that at most seven crossing marks
rule out marked edges internal to the exterior. A conflict graph controls
extensions to a partial signing. [CrossOdd.lean](CrossOdd.lean) handles
the odd-cycle case. [Exclude32.lean](Exclude32.lean) applies the last
price to the resulting set of possible exterior vertices.

### Excluding 33 highs

Assume also the order floor of 28. [Upper33.lean](Upper33.lean)
uses ten price tests to bring the induced excess down to 20.
[Last33.lean](Last33.lean) verifies the remaining integer ranges.
Write t for active order, e for induced excess and q for debt minus e.
The first branch of `Window33` has thirteen possible triples.

| e | t | q |
|---|---|---|
| 18 | 28 | 8–12 |
| 18 | 32 | 8–9 |
| 20 | 28 | 8–10 |
| 20 | 29 | 8–9 |
| 20 | 30 | 8 |

For all thirteen triples [CutBounds.lean](CutBounds.lean) shows that
the marked crossing count is between eight and q. With at most seven
crossing marks there would be at most one inactive low.
[ThinWidth.lean](ThinWidth.lean) bounds the comparison width using actual
exterior incidences. [Thin33.lean](Thin33.lean) checks a single price for
all thirteen triples and proves the contradiction.

In the other branch, e = 18 and q ≤ 4, or e = 20 and q ≤ 1.
[PureCut.lean](PureCut.lean) shows that all 33 exterior vertices are
pure highs. The active order is 34 and every mark is internal.
At e = 18, [the degree sum](CutBounds.lean) shows that at least 413
ambient edges would force pure excess X ≥ 69 + D ≥ 87, where D is
the active debt.
[Omit.lean](Omit.lean) proves simultaneous savings for each of the
thresholds 1, 3, 6 and 9 on edges minus triangles.
[OmitRoot.lean](OmitRoot.lean) applies the savings after deleting each
closed high neighbourhood meeting the active set. At excess 18,
[OmitLoss.lean](OmitLoss.lean) proves a lower bound of 2r − 5 on the
remaining edges minus triangles, where r counts active neighbours of
the root. Each active vertex pays the integer part of its slack divided
by 312. The slack identity bounds the combined cost.

[PriceRoot33.lean](PriceRoot33.lean) bounds the width between 1341 and
1452. For excess 18 the width is 2 modulo 4. For excess 20 it is divisible
by 4. [PureChecks.lean](PureChecks.lean) covers both progressions with
26 interval certificates. Each certificate prices vertices by bare degree,
number of high bare neighbours and degree. [PurePrices.lean](PurePrices.lean)
checks that the two charges at the ends of every possible bare edge sum
to at most zero. Summing the vertex inequalities would give a strictly
positive total. [PureExclude.lean](PureExclude.lean) uses this contradiction
at both excess levels, with the omission savings needed only at 18.

[Exclude33.lean](Exclude33.lean) combines the two branches. The resulting
[reduced34](Endpoint.lean) uses the local tests, comparison floors and
order-28 inputs. It needs no hypothesis about the H34 prices or later ledger.

### Excluding 34 highs

[TrialBound34.lean](TrialBound34.lean) proves that the induced excess
is at most 24 and the active debt is at most 37. The upper bands use
[sevenfold deletion](SevenRows.lean) and [two width prices](CutExclude.lean).

[TrialComplete34.lean](TrialComplete34.lean) proves that every mark
is internal. If at least eight marks cross, the two comparisons in
[Thin34.lean](Thin34.lean) and [Edge57.lean](Edge57.lean) force active
order 28 and debt at most 28. [SecFinal.lean](SecFinal.lean) eliminates
this last order by splitting on the number of mixed highs.

With one to seven crossings the common cut bound forces a single mixed
vertex and active order 32 or 33. [CutFive.lean](CutFive.lean) uses
the bounds on [inactive lows](LowExclude.lean) and
[mixed vertices](MixedExclude.lean) at order 32. At order 33 it sums
the [edge payments](FiveExclude.lean) for the unique mixed high.

Consequently all 33 lows are active and all 34
highs are pure. [PureDebt34.lean](PureDebt34.lean) then bounds the debt
by 22. This also bounds the induced excess.

[DebtWindow34.lean](DebtWindow34.lean) and [DebtSlope34.lean](DebtSlope34.lean)
use the width of the actual host. The prices at the second deletion
separate the active and exterior contributions. They leave the following
necessary conditions, with every range of widths taken in steps of four.

| Induced excess | Debt | Width |
|---|---|---|
| 18 | 18 | 1366–1382 |
| 18 | 19 | 1366–1378 |
| 18 | 20 | 1370–1374 |
| 20 | 20 | 1372–1376 |

Write W for width, D for debt, e for induced excess and X for the
pure excess. The mass identity and the contact price in
[ExcessDebt34.lean](ExcessDebt34.lean) give

$$W+2D \le 1206+e+2X, \qquad 26X+17D \le 2856.$$

[PureTrial.lean](PureTrial.lean) uses these inequalities to prove membership
in the repaired table at the graph's own value of X. No membership
assumption is needed in this branch.

#### Closing the seven remaining widths

The last comparison uses the actual marked links. Write $M$ for the
marked graph, $r$ for triangles minus edges in $M$, and $k(v)$ for the
number of edges in the link of $v$ minus its degree in $M$. The degree
sum gives $\sum_v k(v) = (264+e)/2 + 3r$.

At excess 18 the spanning witness equals $M$. At excess 20 the witness
may lack one mark. [OneMark.lean](OneMark.lean) counts the new triangles
by the common neighbours of its endpoints. These neighbours form an
independent set in both witness links. [Gain11.lean](Gain11.lean)
uses the incidences on the two sides of this set to sharpen the slack at
degree eleven. [Rho34.lean](Rho34.lean) then proves $0\le r\le 7$ at
excess 18 and $0\le r\le 18$ at excess 20. The sum of the degree costs
plus $312r$ is at most 2352 and 6400 respectively.

After a closed high neighbourhood is deleted, omit marked edges
simultaneously in both comparisons. The graph of conflicts between
eligible omissions is triangle-free. [Quarter.lean](Quarter.lean)
and [OmitQuarter.lean](OmitQuarter.lean) allow at least a quarter of the
remaining edge count minus triangle count to be omitted.
[QuarterSlope34.lean](QuarterSlope34.lean) applies the resulting gain
at the root and again in the two-slope comparison.

[FlexPairs.lean](FlexPairs.lean) checks the two ends of the allowed
interval for each $k(v)$ on each bare incidence. [FlexCheck.lean](FlexCheck.lean)
sums those inequalities over the graph. [NoPure34.lean](NoPure34.lean)
covers the seven widths and all integral values of $r$ with seventeen
kernel-checked certificates. This proves the contradiction directly,
without a hypothesis about the removal steps of the 140-cell table.

[Reduced.lean](Reduced.lean) now proves `exclude34`, and
[Endpoint.lean](Endpoint.lean) proves `reduced35` from `Local`, `Lower`
and `Local28` on a completed obstruction. Neither needs a terminal ledger.

## Exclusion at 35 highs

[Exclude35.lean](Exclude35.lean) proves `exclude35` using the same inputs
as `exclude34`. A completed obstruction with no signing and the local
inputs therefore has at least 36 highs by [reduced36](Endpoint.lean).
This step uses no coverage or removal premise from the H35 table.

### The order-32 witness

[Order32.lean](Order32.lean) proves that a witness on 32 positions has
at least 139 edges. If it had at most 138, its excess would be at most
20. The prescribed-path estimate would then require
$64\cdot32 \le 102\cdot20$, which fails by eight. To apply that estimate,
[Path32.lean](Path32.lean) rules out each path core omitting a light
neighbour. The two-position case needs the sharper endpoint gain
in [EndpointGain.lean](EndpointGain.lean). At eleven omissions
[Eleven24.lean](Eleven24.lean) proves a loss of at least 24 using
the light and heavy degrees inside the omitted set. Deleting the centre
from a twelve-position omitted set costs at most two of those units.
[SharpDrop.lean](SharpDrop.lean) combines the remaining sizes.
When the active set has size 32, the existing small-excess spanning
lemma transfers the floor of 22 to the induced excess.

### Crossing edges

[Tight35.lean](Tight35.lean) gives $D \le 57$ and $e \le 52$, with
$e \le 32$ for at least eight crossing marks. At excess 42,
[ShortPayment35.lean](ShortPayment35.lean) averages the weighted cost
before rounding and uses the active order to bound the number of live
deletions. In the large-crossing case [Many35.lean](Many35.lean)
gives $e \le 22$ and $a+D \le 59$. The order-32 floor and $e+c\le D$
then rule out $a=32$. [FrontExclude35.lean](FrontExclude35.lean)
handles the smaller orders using the exposed vertices and the peeling
bounds. For $c\le7$, [Crossing35.lean](Crossing35.lean) excludes both
positive-cut possibilities, leaving $c=0$ and $a=32$.

### The final widths

All 35 highs are now pure. [PureRange35.lean](PureRange35.lean),
the width residue and the order-32 floor leave four widths at $e=22$
and one at $e=24$. [BusyRange35.lean](BusyRange35.lean) removes
1370 at 22 and 1376 at 24. Thus $W$ is 1374, 1378 or 1382 and $e=22$.
The inequality $17(W-e)+58D\le24412$ gives $D-e\le2$. In this case
[TriangleSlack35.lean](TriangleSlack35.lean) identifies the marked
graph itself as a minimal witness.

Fix a pure twelve and let $F$ be its neighbourhood. A zero is an
outsider with no bare edge into $F$. A single has exactly one, to
its anchor. Count by $k$ the high anchors with two low singles.
[SparseRange35.lean](SparseRange35.lean) forces a twelve with three
zeros and $k\ge7$. Unless $W=1378$ it forces one with $k\ge8$.

The three zeros form a triangle. Each pair of singles has to block
all three zeros, so at least one of the two singles blocks two of
them. [BusyLinks35.lean](BusyLinks35.lean) proves
$9+5k\le\sum_v(L_v+R_v)$ over this triangle, where $L_v$ counts
edges of the marked link and $R_v$ counts bare contacts to lows.
For $k\ge8$, each zero has at most one high neighbour, and their
ambient degrees sum to at least 37. [EightDouble35.lean](EightDouble35.lean)
uses [17 possible profiles per vertex](EightDoubleTable35.lean).
The physical bounds and the lower bound of 49 on the link and
contact sum force triangle slack greater than the entire budget of
9208. This proves that eight double groups are impossible.

There are two checked ways to force eight groups at 1378.
The main proof uses [RoundRange35.lean](RoundRange35.lean).
Sum $d+b$ over the neighbours of the pure root and subtract the
degree deficits of its low neighbours. For root bare degree and
high contact count $(11,8)$, $(12,8)$ and $(12,9)$, the integral
upper bounds are respectively 238, 261 and 262.
[RoundBounds35.lean](RoundBounds35.lean) derives them from the
comparison slopes and clipping inequality. The alternate proof in
[TripleRange35.lean](TripleRange35.lean) splits on whether at least
two actives have at most one high contact. It counts the anchor
slots unavailable to singles at a three-zero root. The consumer
checks both derivations.

## Exclusion at 36 highs

[Exclude36.lean](Exclude36.lean) proves `exclude36` with the same hypotheses
as `exclude35`. The conclusion [reduced37](Endpoint.lean) applies to
the completed reduced host. Neither theorem needs a terminal table.
The proof uses the following bounds on an individual minimal witness.

| Order | Minimum edges | Minimum excess |
|---|---:|---:|
| 28 | 123 | 22 |
| 29 | 127 | 22 |
| 30 | 131 | 22 |
| 31 | 136 | 24 |

[Range36.lean](Range36.lean) combines the excess-20 exclusions. If the
induced excess is below 22, the spanning theorem applies to every witness.
Monotonicity of the edge count on the same support contradicts the
individual bound. [OrderThirtyOne.lean](OrderThirtyOne.lean) repeats
this argument at order 31 with the stronger floor.

At order 31 and excess 22, label each neighbour in a small link by
whether it has degree at least nine and whether it has degree at least
ten. [NineBound22.lean](NineBound22.lean) treats the nine-links whose
charge would exceed their budget. A neighbour of degree at least eleven
can pay the additional 61 units. Otherwise the closed starts have a common
remainder. [StarCore22.lean](StarCore22.lean) takes the union of the
supports of all the minimal failures there and bounds its edges and
the total size of the surviving prescriptions. Applying the chart
bounds forces a contradiction. [End22.lean](End22.lean) cancels the
opposite transfers on every edge. The resulting inequality would be
$300\cdot31\le420\cdot22$.

For 36 highs, [Tight36.lean](Tight36.lean) bounds the debt by 57 and
the induced excess by 52. A marked crossing count of at least eight
reduces the excess ceiling to 32. [Wide36Exclude.lean](Wide36Exclude.lean)
then rules out these cuts. [Crossing36.lean](Crossing36.lean) treats
the smaller cuts. All 31 lows must be active and all highs must be pure.

[BusyRange36.lean](BusyRange36.lean) and the order-31 floor now force
induced excess and debt both equal to 24. Every active vertex has degree
13. The only possible widths are 1372, 1376 and 1380. At a high of bare
degree twelve let $k$ count double groups and $z$ count uncovered outsiders.
[BusySigned36.lean](BusySigned36.lean) gives $k+z\le12$ whenever
there is an uncovered outsider. When $z=3$, [Eight36.lean](Eight36.lean)
also gives $k\le7$.

[LooseCharge36.lean](LooseCharge36.lean) proves three simultaneous
inequalities. In each row the sum of demands over the twelves is at
most the sum of supplies over active vertices. Here $t$ is the number
of bare high neighbours of the active vertex. All unlisted values are zero.

| Row | Demand by $(k,z)$ | Supply at $t=0$ | $t=1$ | $t=2$ |
|---|---|---:|---:|---:|
| V | 3 at (7,3) | 9 | 14 | 6 |
| W | 2 at (9,2), 1 at (10,1) | 9 | 2 | 0 |
| U | 2 at (10,2), 1 at (11,1) | 2 | 0 | 0 |

[LooseCheck36.lean](LooseCheck36.lean) combines these inequalities with
the comparison prices and the incidences along ordered bare edges. The
three integer certificates [1372](LooseCert36_1372.lean),
[1376](LooseCert36_1376.lean) and [1380](LooseCert36_1380.lean)
contradict the resulting total at each width. [Core.lean](Core.lean)
therefore dispatches 36 directly.

## Exclusion at 37 highs

[Floor30Strong.lean](Floor30Strong.lean) proves that an individual
witness on 30 vertices has at least 132 edges. At 37 highs there are at
most 30 active vertices. When all 30 are active, the induced marked
graph has excess at least 24, even if the witness omits a vertex.

[Crossing37.lean](Crossing37.lean) reduces the proof to three cases.
With at least eight crossing edges, at most six vertices are exposed
and the induced excess lies between 22 and 28.
[Wide37Exclude.lean](Wide37Exclude.lean) rules out this range.
With a positive smaller crossing, the only surviving case has one
mixed vertex, 30 active vertices and debt at least 29.
[Wide37Single.lean](Wide37Single.lean) excludes that case.

For a pure exterior, [PureExclude37.lean](PureExclude37.lean) forces
excess 24 and width from 1364 through 1396. The width is divisible by
four, so there are nine possibilities. [H37B24.lean](H37B24.lean)
bounds the internal bare count in the units used by the conflict
estimates. [PureTight37.lean](PureTight37.lean) rules out any positive
active degree shortfall. With debt exactly 24,
[EndSharp37.lean](EndSharp37.lean) eliminates all nine widths.

[Exclude37.lean](Exclude37.lean) combines these cases. The resulting
[reduced38](Endpoint.lean) uses the local and lower-bound premises and
the order-27 checks. It is independent of terminal ledger coverage.

## Exclusion at 38 highs

At most 29 vertices are active. [End124.lean](End124.lean) proves
that a witness on 28 vertices needs at least 125 edges.
[End128.lean](End128.lean) proves the corresponding bound of 129
edges on 29 vertices. Each gives marked excess at least 26.
[Span38.lean](Span38.lean) transfers this bound to the full active set.

[Crossing38.lean](Crossing38.lean) separates cuts with at most seven
edges from larger cuts. For a small cut [H38Sharp.lean](H38Sharp.lean)
forces zero crossing and 29 active vertices. For a larger cut
[Wide38Exclude.lean](Wide38Exclude.lean) rules out a mixed high.
The cut then requires an inactive low, and the price for the remaining
28 active vertices gives a contradiction.

With a pure exterior and 29 active vertices, excess at least 34
contradicts [Pair34Apply.lean](Pair34Apply.lean). At excess at most
33 the cost of omitting a vertex forces every witness to span.
[PureFinal38.lean](PureFinal38.lean) rules out every remaining width,
including the boundary excess of 26. [Exclude38.lean](Exclude38.lean)
combines these results. The [reduced39](Endpoint.lean) bound is
independent of terminal ledger coverage.

## Exclusion at 39 highs

[Exclude125.lean](Exclude125.lean) gives a stronger order-28 bound.
Write `d(x)` for the degree in the witness and `p(x)` for the ordered
edge count in its link. If a witness has at most 125 edges,
[End125.lean](End125.lean) and [StarLarge125.lean](StarLarge125.lean)
give the local inequality

```text
92517 - 100000 (d(x) - 8) ≤ sum of outgoing charges - 1671 (p(x) - 3 d(x)).
```

The two orientations of each edge cancel. On 28 vertices the left
side sums to at least −9,524. [StrictRank38.lean](StrictRank38.lean)
gives a triangle surplus of at least six, so the right side sums to
at most −10,026. This proves the 126-edge floor.

All 28 low vertices are active, so every witness spans. A cut of size
at least eight contradicts [Wide39Exclude.lean](Wide39Exclude.lean).
For a smaller cut [H39Small.lean](H39Small.lean) forces a pure exterior.
The excess is between 28 and 52, where the pure width test applies.
[Exclude39.lean](Exclude39.lean) closes this last case. The master
theorem now uses only the local catalogue, comparison floors and
order-27 checks. No terminal ledger hypothesis is needed.

## Deriving the contact estimates

[Lower.lean](Lower.lean) proves `contact_inputs` for the same retained
link assignment used in the comparison. Every contact condition follows
from the graph hypotheses, retention, saturation and the small link
census proved in [SmallCensus.lean](SmallCensus.lean). There is no independent contact input.

* [ContactBridge.lean](ContactBridge.lean) identifies the outsider set,
  bare incidences, nonisolated common neighbours and summed costs on the
  two representations of the same graph. [ContactBounds.lean](ContactBounds.lean)
  compares the two numerical floor functions on all 196 degree pairs.
  The physical contact inequality then gives the basic floor.
* [ContactFloor.lean](ContactFloor.lean) charges missed contacts at
  degree 13 to anchors. [FuelTight.lean](FuelTight.lean) proves that
  equality forces every anchor to receive two units and spends all
  marked income. [FuelClean.lean](FuelClean.lean) shows that any two
  adjacent outsiders missing the same marked support would leave a
  unit unspent.
* [Fuel.lean](Fuel.lean) now gives six units of reverse payment unless
  every anchor has a private bare repair. [FuelAssignment.lean](FuelAssignment.lean)
  uses the physical assignment and Hall matching theorems on that
  very graph. With at most two excess contacts the private case is
  impossible. This proves `Pay.FuelSplit` at every high count.
* [ActiveFive.lean](ActiveFive.lean) uses the small link census to
  bound the marked contribution at an active five-bare vertex by 112.
  Two or fewer high bare neighbours would contribute at most 72 more,
  below the floor of 186.
* [Heavy.lean](Heavy.lean) forces purity at bare degree at least nine.
  [HistoricContacts.lean](HistoricContacts.lean) transfers raw and
  clipped costs, high bare counts and zero-contact counts. Completion
  supplies a common neighbour for every nonadjacent high pair.
  At bare degrees 10–13 the raw bounds proved here are 124, 146, 164
  and 192. The clipped bound at degree 12 is 166. At degree 11 the
  exceptional bounds are 148 with six uncovered outsiders and 150
  with at least seven.
* [NoPure.lean](NoPure.lean) excludes a pure twelve with exactly six
  high bare neighbours. [PureTwelve.lean](PureTwelve.lean) gives private
  contact at least 168 with three uncovered outsiders. The two remaining
  degree-eleven exceptions in that module are discharged by
  `pure_eleven` in [ContactBounds.lean](ContactBounds.lean).

## How the graph arguments fit together

1. [Core.lean](Core.lean) reduces an obstruction to a completed graph
   with no admissible signing. `master67` uses the lower-endpoint proof
   above. Alternatively, `master67_of_reduced` accepts a direct exclusion
   through 25 highs, and `master67_of_safe25` uses the historical safe-set
   theorem. Both apply their endpoint to the completed graph.
   In each route the two empty reduction paths let the
   completed graph serve as its own predecessor. The proof makes no
   inference that the original graph already had 33 highs.
2. [ReducedFloors.lean](../selection32/ReducedFloors.lean) removes the
   cap-nine order-35 premise. The nine remaining floors suffice at both
   26 and 32. [FloorSeeds.lean](FloorSeeds.lean) narrows these to 22
   order and edge-count pairs. [FloorWindow.lean](FloorWindow.lean)
   supplies degree, neighbourhood and overlap constraints on each pair.
   [Floor29.lean](Floor29.lean) proves at least 57 edges at order 29
   with independence cap nine. [FloorEight.lean](FloorEight.lean) proves
   at least 81 edges at order 30 with cap eight. The cap-ten search on
   39 vertices starts at 117 edges after the smaller comparisons.
   [FloorGate.lean](FloorGate.lean) derives restrictions on separations,
   minimum degrees and folds for the remaining candidates.
   [Lower.ofSearch](FloorSearch.lean) reduces two of these searches
   further. Its output is the same `Lower` used by the master theorem.

   * At cap nine a 71-edge obstruction on 31 vertices has a vertex of
     degree five whose neighbours have degree sum at least 23. Otherwise
     the sum of the local bounds would give 994 ≤ 992.
     [Deleting it](Floor31Transfer.lean) leaves 30 vertices and 66 edges.
     The independent five must meet every independent nine. The other
     25 vertices have 46 to 48 edges and independence number at most
     eight. For each of the five vertices there must be an independent
     eight missing that vertex and meeting the neighbourhoods of all four
     others.
   * At cap ten and 117 edges on 39 vertices, [FloorTen.lean](FloorTen.lean)
     restricts the degrees to five, six and seven. The counts at five
     and seven are equal. Six or seven vertices of degree five would
     force a [complete bipartite graph](FloorBip.lean) with a side of
     size three. [Deleting that side and its neighbours](Floor39Side.lean)
     contradicts the cap-seven comparison. Each of the two counts is
     therefore zero or between eight and thirteen.

   After the exclusion through 32, [LateFinal.lean](LateFinal.lean) and
   [LateRegionTests.lean](LateRegionTests.lean) use the late tests to give
   witness order at least 28 and a ceiling of 39 highs.
3. [Reduced.lean](Reduced.lean) splits the reduced range. At 33, excess
   18 forces every witness to equal the induced marked graph on the active
   set. At 34 the crossing argument and the seventeen final certificates
   exclude the graph. The earlier comparison bounds remain available
   separately. [Width34.lean](Width34.lean) proves the rounded width bound
   and [Initial34.lean](Initial34.lean) gives at most 25 internal bare
   edges for the retained cells. At 35 the link and neighbourhood
   arguments above eliminate the last possible width.
   At 36 the crossing arguments, order-31 bound and three occupancy
   prices exclude every width.
   At 37 the order-30 bound and the two debt cases exclude the pure
   exterior, while the crossing estimates handle all other cases.
   At 38 the two witness floors force excess at least 26 and the cut
   argument forces a pure exterior. The pair and width bounds exclude it.
4. At 39 the strict triangle surplus forces at least 126 edges in
   every witness. Every witness spans the 28 active vertices, and
   the crossing and width estimates give the final contradiction.
   [Reduced.lean](Reduced.lean) retains the independent finite accounting
   of 1,707 keys and 24,439 key–X pairs for comparison with the original
   computational argument. The proof no longer needs a coverage or
   removal assumption for any of those keys.
5. `coreReduced` and `noObstruction` combine these cases. For a colourable marked graph,
   the comparison yields a safe set of size `H 67` directly. Otherwise,
   exclusion of a capped obstruction gives a safe set of size at least 14.
   The proved upper bound now gives the symbolic conclusion. The separate
   theorem `bound53` uses the opposite inequality `14 ≤ H 67`.

## Local checks

[PrivChecks.lean](PrivChecks.lean) supplies all six private-group
tests unconditionally. [SmallCensus.lean](SmallCensus.lean) and
[SmallCensusTen.lean](SmallCensusTen.lean) prove the link censuses on
eight through ten positions. [OrbitRun.lean](OrbitRun.lean) and
[SmallScreenTenOrbit.lean](SmallScreenTenOrbit.lean) certify the
ten-position recolouring screens. [PairCounts.lean](PairCounts.lean)
counts 4,071 residual masks after 133 rounds on the 68 links.
[PathWindow.lean](PathWindow.lean) reduces the large pivot check to
(order, degree, residual order) equal to (18,9,8), (19,10,8) or (19,9,9).

## Open proof obligations

| Argument | Required proof or data |
|---|---|
| [Local](Local.lean) | Supply the eleven-position orientation and star coverage, the Round 13 matrix certificate, the residual pair projections and the three large pivot placements. |
| [Lower](FloorSeeds.lean) | Exclude the remaining sparse triangle-free graph windows at independence cap nine on orders 29–34 and cap ten on orders 37–39. |
| [Local28](Core.lean) | Prove the [Round 15 score test](LateLedger.lean) for all labelled links and blocks, plus completeness of the fourteen-vertex and paired censuses. The Hall estimate is already derived. |

These declarations are the interfaces for further work. A proof of a field
should be applied at its consumer so the corresponding hypothesis can be
removed. The [computational manuscript](../../order67_unified_interval/manuscript/README.md)
gives the mathematical arguments and the provenance of the tables.

## Reproduce the check

Use Python 3.10 or newer with assertions enabled, Lean 4.33.1, the
[pinned revisions](../build/dependency_manifest.json) and a populated
Mathlib cache. Set `FORMAL` and `MATHLIB` to the two source roots and `LEAN`
to the compiler executable. From the repository root run

```bash
python3 -B order67_lean/master/check.py --formal "$FORMAL" --mathlib "$MATHLIB" --jobs 1
```

The default builds into a fresh temporary directory. It uses the
[threshold checker's focused imports](../threshold/check.py) with the
upstream definition of `H` and five intact pivot proofs. It verifies the
lower-price and H34 generated sources, builds the transitive dependencies
of the consumer, and checks each public master theorem's axiom report against
`propext`, `Classical.choice` and `Quot.sound`. This focused check does
not build the entire historical project or import an open conjecture.

[PriceBooks.py](PriceBooks.py) regenerates the seven H28 and H29 price
modules from the archived integer vectors. [MakeGrid.py](MakeGrid.py)
regenerates the H29 loss table. The checker compares these eight files
byte for byte with their committed versions before building them.

The focused contact build uses the repository's original graph proofs.
[check.py](check.py) lists the Mathlib imports used in place of the full
tactic collection. It imports the common-pair lemma directly in the
nine-position checker and copies the three-line `NearBipartite` predicate
from `Order67Generalisation14DegreeEightProof.lean` into the temporary
excess checker. This avoids the unrelated critical-order import chain.
No historical source is edited. The inputs and checks require the
repository root files as well as the `order67_lean` directory.

For a faster integration check, append `--reuse /path/to/object-root`.
This trusts prebuilt non-master project objects from the same checkout,
including the generated price modules and historical contact dependencies. It still regenerates the inputs,
rebuilds the six focused prerequisites and all Lean files in this directory,
and checks the consumer. An axiom report concerns the proof under its
stated hypotheses. It does not discharge those hypotheses.
