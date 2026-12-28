# Integer profiles and terminal degrees

The full graph proofs cover [order 173](#nested-degree-comparison-at-173),
[order 174](#exact-last-peak-at-174),
[order 175](#priority-walk-at-175), [order 176](#twenty-live-vertices-at-176),
[order 177](#capped-suffix-prices-at-177) and [order 178](#the-full-grid-at-178).
The individual profile tests below concern the cell (70, 26, −18) at
orders 160 and 161 for cap 20, or (94, 35, −20) at orders 173 through
178 for cap 21.

## Nested degree comparison at 173

Replaying the 105 prices from 174 gives 272,967 successes out of
298,375 cells. The strict comparison for a colourable graph has minimum
slack one. The remaining argument assumes the graph is not colourable
and uses the initial support size before choosing a deletion sequence.

| Initial support | Score maximised at every deletion | Peaks | Cells | Direct prices |
| --- | --- | --- | ---: | ---: |
| 20–43 | 3e + B | 3–39 | 11,100 | 86 |
| 44–173 | 2e + B | 2–26 | 290,875 | 234 |

Here e is the current live marked degree minus eight, and B is the bare
degree in the remaining graph. The last deletion attains the peak.
[TrioGate173](lean/TrioGate173.lean) and [DuoGate173](lean/DuoGate173.lean)
each use a single sequence for all the prices applied to it. A change
of score does not justify transferring individual peaks. We recheck the
whole grid for each selected range of supports.

### Two successive neighbourhood deletions

Fix a triangle-free terminal side on m vertices with independence
number at most 21. Removing a vertex x of degree i and all its neighbours
leaves an induced graph on m−1−i vertices with independence number at
most 20. Apply a second degree comparison inside it using the edge
floors for cap 19. [NestedChild](lean/NestedChild.lean) charges each
surviving vertex by a fee depending on its degree in that induced graph.
[NestedLoss](lean/NestedLoss.lean) sums the loss of degree of y over all
choices of x retaining y. The result is the sum of d(z)−1 over neighbours
z of y. The slopes are nonincreasing with degree, so summing over
unordered edges gives the lower bound used by
[NestedBound](lean/NestedBound.lean).

[NestedRate](lean/NestedRate.lean) uses these integer lines for preliminary
counts 1 through 27. It retains the ordinary comparison at all other
counts. The finer rounding for eight preliminary deletions is used only
in the regional checks. Each line has a nonnegative sum on either
terminal side. This permits the same pair of degree labels and the same
bare and marked credit identities in the upper bound.

### Contacts and the small-support test

[NestedContact](lean/NestedContact.lean) lets the price choose separate
weights for first steps into the active and inactive sets. The support
cutoff in the contact estimate can vary between prices. Independently,
let u count inactive vertices with 21 bare neighbours. Each initially
active vertex with b bare neighbours, a of them active, satisfies
u ≤ 21b−9a by [NestedFull](lean/NestedFull.lean). One may charge this
inequality at the last deletion or condition on a range of u.

At an initial active vertex x, let d be its degree and q its marked
degree into the support. Remove its closed neighbourhood, retaining
p pairwise nonadjacent marked neighbours from the support. The new
active positions number at most s−1−q−a+p, where s is the support size.
Fewer than 20 positions imply colourability by the intrinsic witness
floor. The two signed sides have independence number at most 20 since
an independent set in either side can be extended by x. The marked and
exterior loads then bound the initial excess E by
[NestedRetain.Bound](lean/NestedRetain.lean).

For the equality case choose x maximising q and take p from 1 through 3.
If no such retention is colourable, each retained graph contains a
witness on all 20 active positions. Every marked neighbour can be
included in an independent retention by the
[three-endpoint argument](lean/NestedTwenty.lean). Thus each has at
least eight marked neighbours in the common core outside the closed
neighbourhood. [NestedCore](lean/NestedCore.lean) bounds their capacity
there. The [volume calculation](lean/NestedVolume.lean) also counts
the marked edges in the pivot link. Together these give

    8q ≤ (20−p)(q−8)
    176 + 2q + 16(q−p) + 16 ≤ E + 8s.

[NestedState](lean/NestedState.lean) extracts one common choice of q,
d, E and u from the graph. [NestedRegions](lean/NestedRegions.lean)
uses the parity of E and tests either the entire u interval or six
consecutive subintervals covering 0 through 173.

### Finite certificate

Of 301,975 cells, 301,835 have a direct price. Among the remaining
140, the common state is impossible in 63, one regional price suffices
in 63 and 14 use multiple regions. The 217 regional prices bring the
total to 537 tables with 6,514 supporting lines. The 21,165 direct
selector entries choose prices by peak coverage. The minimum over
the best available direct margins is 891 for the larger supports and
299 for the smaller supports. Among the actual direct selections the
least margin is 148 at (55, 25, 7), table 62 of the larger supports.
The minimum regional margin is 16,575. These scaled margins depend
on the integer normalisation of each price.

[descend173.py](descend173.py) regenerates the entire calculation
from the stored integer prices. [TrioAll173](nested/TrioAll173.lean)
and [DuoAll173](nested/DuoAll173.lean) cover all 11,935 pairs of support
and deletion counts. [Endpoint173](lean/Endpoint173.lean) combines
them and lifts the graph exclusion to larger orders.

## Exact last peak at 174

[DownRun174](lean/DownRun174.lean) chooses a maximiser of 2e + B even
for the deletion that first makes the remainder colourable. Monotonicity
of the live set and the remaining bare degree gives all preliminary
deletions height at least H. The last deletion has height exactly H.
This keeps the prefix, suffix and terminal estimates of the priority
walk and narrows the final row maximum to the level set at H.

### Contact deficits

Write A for the initial support of size s and I for its complement.
A row records a and h bare neighbours in A and I, and q and r marked
neighbours in those sets. Put

* links = 2(21h + 12a + r),
* holes = min(30, binom(24 − d, 3) − 1), where d is the full degree,
* supply = rq on A and rq + 2 holes on I.

For any subset Y of A, [contacts](lean/DownContact174.lean) bounds
2|Y||I| by total supply, the sum of links over Y and
2|I| max(0, s − 30). Indeed each inactive vertex has at most
holes + max(0, s − 30) unhit vertices in Y. Sum the direct contacts
and paths from Y through a bare edge first. An intermediate vertex
has at most 20 neighbours in I if inactive, or 12 if active, as it
already meets the starting vertex and an active one has at least eight
marked neighbours in A. The remaining marked paths contribute at most
the sum of rq over all rows.

Select precisely the active rows with links below 288. Since
288 = 2(174 − 30) and |Y| + |I| ≤ 174, the sum of supply over all
rows less the sum of max(0, 288 − links) over A is at least
−348 max(0, s − 30). Each direction has one nonnegative coefficient
for this inequality. Eleven retained directions use it.

### Reproduction

[down174.py](down174.py) checks the 45 prices from 175 with their old
last-row test first. The 13,601,250 comparisons leave 16,021 cells.
On requiring equality the same directions leave 9,021. The optional
[search](search_down174.py) uses three schedules of 39, 74 and 50 LP
targets. Each target is still uncovered when selected. All original
directions remain available during search. The middle pass explores
additional contact budgets, then the final pass strips those terms
and covers the 437 reopened cells using only the budget at 30.
Greedy selection and reverse redundancy removal keep 20 of the
original directions and 85 new ones.

The [final prices](prices174.json) use 1,310 supporting lines.
For each of 302,250 cells take the best of the 105 integer margins,
a total of 31,736,250 comparisons. There are 20,392 selector entries.
[DownColumns174](lean/DownColumns174.lean) checks the row bounds with
the shared order-179 columns. This uses k + 5 in the terminal degree
table and subtracts 20s times the active price in the target.
[DownSelector174](lean/DownSelector174.lean) and the generated band
proofs apply these bounds to all supports and counts. The limiting
cell is checked separately in [Endpoint174](lean/Endpoint174.lean).

## Priority walk at 175

### From the original residuals to the new prices

[priority175.py](priority175.py) first evaluates the 90 directions and
1,169 supporting lines of [prices176.json](prices176.json) on the actual
order-175 host rows. Of 453,102 cells, 428,424 pass and 24,678 remain
after 40,779,180 comparisons. The worst best margin is −29,278,784 at
support 155, preliminary count 44 and peak −23.

The new rule uses H = 2e + B in place of 3e + 2B − 26. For a fixed H,
each integer e from max(0, H − 13) through floor(H/2) gives a candidate
label B = H − 2e and old peak 2H − e − 26. The
[search](search_priority175.py) requires an original gap at the same
support and count for at least one such label. It also checks that the
new cell still fails all directions accumulated so far. This relation
between labels guides the search only. Changing the deletion rule can
change the count and the terminal live set, so the proof checks the
entire new grid independently.

To seed the search, replace each old positive height h (the signed peak
plus 26) by floor(2h/3) and add coefficients at coincident thresholds.
These 90 seeds leave 31,949 new cells uncovered. The recorded 61 LP
targets all pass the two residual tests above. Check each candidate
using integer prices on the full row domains. Greedily cover the grid
at a minimum surplus of one million, then remove redundant directions
in reverse order. The resulting [45 directions](prices175.json) comprise
three rescaled seeds and 42 new directions. No LP calculation enters the
Lean dependency chain.

For each retained direction the optional search also checks one cell
where only that direction achieves a million units of margin. Direct
enumeration of the terminal degree pairs gives at least the certified
margin in all 45 tests and the same margin in nine. At (79, 30, 2),
direction 9 has direct margin 6,787,380.

### Graph reduction

[PriorityRun175](lean/PriorityRun175.lean) constructs a walk from a
failure of colourability of the initial marked graph. At each step it
deletes a live vertex maximising 2e + B, with e the marked degree into
the current live set minus eight and B the bare degree into the current
remaining set. It stops when deleting a vertex allows a colouring.
The state assigned to each deletion is the actual state when it is
chosen. Both degrees decrease weakly on later sets, so deletions at
or above any threshold above the terminal maximum form a prefix.

Immediately before the last deletion the live set has size at least
twenty and energy at least sixteen. Some live excess is positive.
Since e, B ≥ 0 and e + B ≤ 13 on live vertices,
[PriorityPeak175](lean/PriorityPeak175.lean) puts the terminal maximum
in [2, 26]. For the nineteen other live vertices used in the contact
bound below, even the bare degree before the last deletion is at most
this maximum. The reserve and contact terms can use one test.

Consider the first state below a threshold r. A live row there has
2e + B ≤ r − 1. If E is its initial excess and b its initial bare degree,
[PriorityEnergy175](lean/PriorityEnergy175.lean) uses the two capacities

```
max(0, min(E, floor((r − 1 − B')/2)))
max(0, min(E, floor((r − 1 − b )/2)))
```

where B' is its bare degree at its own deletion or in the final
remainder. The first bound follows from B' ≤ B. For the second,
add the row's bare contacts to the deleted prefix. Summing these
contacts in reverse order costs at most the bare contacts from that
prefix to the initial live set. The nonnegative capacities also allow
rows which have already ceased to be live. Each suffix uses the same
large-step indicators and the same energy losses as at 176.

[PriorityCredit175](lean/PriorityCredit175.lean) tracks bare crossings,
missed contacts and seven-neighbour gaps along this walk.
[PriorityTerminal175](lean/PriorityTerminal175.lean) sums the two
terminal degrees on each surviving row. [PriorityGate175](lean/PriorityGate175.lean)
combines these bounds with the [lower estimate](lean/PriorityLower175.lean)
and proves the strict comparison with margin 59. The order-179 columns
are reused with deletion index k + 4 and a subtraction of 16sF in the
target for support s and active multiplier F.

### Replay and certification

Every support s from 20 through 175 admits k from 0 through s − 20
in the checker. There are 12,246 such pairs and 25 peaks. The integer
replay runs 13,776,750 comparisons. The best margin over the 45
directions has minimum 1,036,884 at (79, 30, 2), direction 9. Lean
checks that specific surplus in `limiting175`. The minimum over all
cells is computed separately by the replay.

[PriorityColumns175](lean/PriorityColumns175.lean) uses five new
columns for B and the two parity cases of each capacity.
[PriorityTable175](lean/PriorityTable175.lean) recovers the scalar
contracts. The [selector](lean/PrioritySelector175.lean) uses 17,930
entries. [All175](priority/All175.lean) assembles every support proof
and [Endpoint175](lean/Endpoint175.lean) proves the exact-size result
for all n ≥ 175. The certificate leaves the minimum possible order open.

## Twenty live vertices at 176

### Contacts to a common set

Suppose the cap is 21. Let A be the initially active set, s its size,
and I its complement. Choose any twenty vertices Y in A. At a vertex,
write q and r for the numbers of marked neighbours in A and I, and
a and h for the corresponding bare counts. Let d denote total degree
and let H(d) = min(20, binom(24 − d, 3) − 1).
[Reach.twenty](lean/TwentyReach.lean) proves

```
40(n − s) ≤ Σ_all q r + 2 Σ_I H(d) + 2 Σ_Y (21h + 12a + r).
```

For each y in I, the first-contact estimate charges two units for
each of the twenty positions. The bound on vertices missed by the
neighbourhood of y permits H(d) exceptions. Direct edges from Y to I
contribute 2(h + r) per chosen vertex. A bare first step from Y to
a vertex in I leaves at most twenty neighbours in I. A step to a vertex
in A leaves at most twelve, since that vertex already has eight marked
neighbours and the bare edge in A. These two contributions together
give 2(21h + 12a + r). Paths with two marked edges contribute at most
q r at each intermediate vertex.

[ReachLower176](lean/ReachLower176.lean) chooses the last deletion z
and nineteen other vertices live just before that deletion. The same
nineteen receive the reserve credit. If m is the terminal peak and B
is the bare degree remaining after deleting z, each of these nineteen
satisfies 2B ≤ m + 26. This allows the row bounds to use one eligibility
test for both prices.

### Shared suffix losses and terminal degrees

[ReachEnergy](lean/ReachEnergy.lean) calls a preliminary step large
if at least twelve vertices leave the live set, including the deleted
vertex. The k preliminary deletions remove at least k live vertices and
leave at least twenty. Each large step removes at least eleven more,
so at most floor((s − 20 − k)/11) such steps can occur. A step with
live marked excess e costs at least 8 + min(8, e) energy. A step that
is not large pays an additional e. [ReachCuts176](lean/ReachCuts176.lean)
applies these charges after each high-score prefix. One indicator
per deletion must work for every suffix. A single price for large
steps pays for their common count.

[ReachFit176](lean/ReachFit176.lean) uses the actual bare degree B
remaining on each survivor, and the bare degree at deletion for each
deleted row. An active survivor whose two terminal degrees sum to t
satisfies t ≤ q + r + 2B. A negative supporting slope charges the
shortfall max(0, 7 + r + 2B − t) against the missed marked contacts.
The penalty is bounded by twice the paid price. The bare crossing
identity in [ReachBalance176](lean/ReachBalance176.lean) permits a
signed price because the total bare loss on survivors equals the
crossing count computed on the deleted side. The graph proof allows
different terminal degrees on the two sides for an inactive vertex.

### Replay and certification

Run `python3 -B reach176.py` in Cap21Research. The 112 capped suffix
directions cover 433,505 cells at order 176, leaving 25,406.
[search_reach176.py](search_reach176.py) optionally proposes new prices
only at residual cells and reevaluates rounded prices over the full grid.
The supplied [prices176.json](prices176.json) combines six repriced
directions from order 177 with 84 further directions. The search can
find different covers. Only the exact integer data enter verification.

Each direction covers at least one cell missed by the other 89.
Of these 90 directions, 72 use a positive price on the twenty-vertex
contact inequality. Removing those 72 leaves 11,579 of the original
residual cells open. This measures dependence within this particular
cover. Other prices could give a different count.

Run `python3 -B search_reach176.py --audit-lines` for an optional
cross-check. It maximises directly over degree pairs at one uniquely
covered cell per direction. All 90 direct margins meet or exceed the
corresponding line bounds, with equality at 25 of the sampled cells.
At the limiting cell, direct enumeration for direction 32 gives 745,032.
The theorem uses the smaller certified surplus of 113,856.

The 90 directions use 1,169 supporting lines. Across 41,301,990
comparisons the minimum best surplus is 113,856 at support 71,
deletion count 36 and peak −18. The selector has 19,641 entries
across 12,403 rows. The minimum strict degree margin is 92.

Supplying a fresh directory to `reach176.py` regenerates [61 modules](reach).
Eight columns extend the certified order-179 inputs. In particular the
three residue columns implement all shifted capacity quotients.
[ReachColumns176](lean/ReachColumns176.lean) checks both possible
indicators and [ReachTable176](lean/ReachTable176.lean) recovers scalar
bounds from the packed columns. The shift of the active host price is
12s times its coefficient and the degree column uses index k + 3.
[ReachSelector176](lean/ReachSelector176.lean) checks each row of peaks.
[All176](reach/All176.lean) assembles all 157 supports and
[Endpoint176](lean/Endpoint176.lean) proves the exact size theorem
and checks direction 32 at the limiting cell.

## Capped suffix prices at 177

Consider a preliminary deletion of a live vertex x. Its live marked
degree is 8 + e, with e ≥ 0. Write E for the energy before this deletion,
E′ for the energy after it, and β for the witness excess floor. The two
indicators a, b from [`excess_step`](../Cap19Research/AdaptiveClosure/lean/Prefix19.lean)
lie in {0, 1} and satisfy

$$
 E-E' \ge 8+2e-ea-\max(0,e-(\beta-8))b .
$$

Even when both indicators are one, the right side is at least
$8+\min(e,8)$ for β ≥ 16. Sum this estimate along a suffix of length
ℓ. The terminal witness still requires energy β. Thus the energy at the
start of that suffix is at least

$$
 \beta+8\ell+\sum_{\text{suffix}}\min(e_x,8).
$$

[`suffix` and `threshold`](lean/CappedSuffix.lean) prove these bounds
for any cap and witness order with the stated floors. For a threshold
r above the terminal peak m, the deletions scoring at least r form an
initial segment A. The two existing prefix estimates each bound the
energy after A. Add 8|A| to each upper bound and subtract the clipped
excess of the remaining preliminary deletions. Since |A| + ℓ = k,
both resulting quantities are at least β + 8k. The last vertex stays
outside the preliminary sum. The equality case at r belongs to A.

### How the checker uses the bound

* [CappedFit177](lean/CappedFit177.lean) and [CappedCuts177](lean/CappedCuts177.lean)
  use this payment on the two suffix coefficients of each slice. The
  original root energy coefficient still pays twice the selected excess
  and takes the old global discount. The target subtracts 8s times the
  active host price to compensate for the order-179 input columns.
* [CappedRows177](lean/CappedRows177.lean) and [CappedLower177](lean/CappedLower177.lean)
  sum these prices over one actual deletion series. [CappedGate177](lean/CappedGate177.lean)
  uses the two terminal graphs at order 177 − 1 − k. The degree prices
  are the archived 179 columns at index k + 2. The two terminal degrees
  of an active survivor share its row. Inactive degrees are bounded
  separately on each side.
* [CappedColumns177](lean/CappedColumns177.lean) recovers the clipped
  payment from the certified column for 2e. [CappedTable177](lean/CappedTable177.lean)
  checks the required support, deletion and peak entries of each
  direction against the full host and degree domains. The
  [selector](lean/CappedSelector177.lean) covers a row of 37 peaks
  at a time. Each selected bit uses a checked bound and a strict margin.
* [Endpoint177](lean/Endpoint177.lean) combines this cover with the graph
  reduction and lifts the exclusion to all larger orders. It also
  verifies two individual scalar fits and their exact surpluses.
  The theorem `central177` gives 704,665 for direction 48 at
  (94, 35, −20). The theorem `limiting177` gives 11,644 for
  direction 66 at (77, 34, −23). The earlier
  obstruction theorems concern families that omit the independent
  suffix price. Their weighted profiles cannot describe an actual
  counterexample at 177.

### Integer replay

Run `python3 -B capped177.py` in Cap21Research. Given
[prices177.json](prices177.json), the script checks 112 directions and
1,550 supporting lines in 52,052,784 comparisons. The 464,757 cells have
minimum best margin 11,644 at (77, 34, −23) in direction 66. The selector
uses 15,874 direction references across 12,561 rows. The separate strict
comparison has minimum margin 125. Supplying a fresh output directory
regenerates the 51 Lean modules in [capped](capped). The verification
script checks their hashes and replays the kernel certificates.

[search_capped177.py](search_capped177.py) optionally rediscovers prices
using column generation. It maximises over both terminal degrees at fixed
sum, proposes a price for an uncovered cell, then checks the rounded
integers on the grid. A greedy cover and redundancy pass reduce the 179
candidates to 112. The proof only consumes the integer prices.

## Marked contacts at a score threshold

The cell (94, 35, −20) has 36 deleted vertices, including the last
vertex z. There are 58 initially active survivors and 83 initially
inactive vertices. Let V denote the terminal live vertices other than z.
At deletion, write e for the live marked excess and B for the remaining
bare degree. The translated score is 3e + 2B. The terminal maximum is
at most 6. The preliminary deletions choose a current maximum.

Fix an integer H ≥ 6. Let P consist of deletions with translated score
above H and Q consist of the other deletions. Write q for initial
marked degree into the initial support. For a vertex of V write g for
its marked degree into the initially active survivors, J for its
adjacency to z in the marked graph, h for its terminal live excess and
b′ for its final bare degree after deleting z. Put

    d(H,l,b) = max(0, l − floor((H − 2b)/3)).

[FrontierLoss.marked_frontier](lean/FrontierLoss.lean) proves the
following inequality, where δ is the total number of missed marked
contacts and equals half of `slack2`.

    Σ_Q d(H,q−8,B) + Σ_V d(H,q−g−J+h,b′)
        ≤ δ + Σ_P (16+2e−q).

**Why earlier deletions pay.** At a stage with remaining set R,
count the marked contacts from each pending deletion and each vertex
of V to vertices already removed. Give each pending deletion its own
missed contacts and its signed balance. The balance is 16+2e−q above
the threshold and −d(H,q−8,B) otherwise. The potential is the sum of
these quantities. Its required lower bound is the demand of V.

* At a high step, the departing vertex's past contacts and missed
  contacts account for at least q−8−e. Adding its balance gives at
  least 8+e. This pays the increase in past contacts of the other
  pending vertices and V, since they are all currently live. An edge
  within the early prefix can therefore supply only one contact.
* At a low step, each live vertex has live excess at most
  floor((H−2b)/3) for any lower bound b on its current bare degree.
  A pending deletion can pay its demand from its past contacts and
  the missed contacts still present when it is deleted. A currently
  nonlive neighbour cannot be a pending deletion or become live later.
  For a vertex of V, at most g+J−8−h neighbours in the remaining
  initial support can be nonlive. Subtracting that allowance gives
  exactly the second demand above.

The initial past-contact count is zero. Induction on the series proves
the inequality even if no preliminary deletion is above H. The proof
uses neither a fixed prefix length nor a bound on the number of
extinction layers.

### Integer certificate

[FrontierPlan](lean/FrontierPlan.lean) gives positive integer weights to
21 thresholds from 16 through 38, omitting 24 and 27. Their sum is
3,352,803. In doubled units the total marked slack price is 9,764,928.
The remaining 6,412,125 funds the seven-neighbour deficit. The terminal
terms also use the 19-survivor floor, the exact last-vertex adjacency
count and the intrinsic excess inequality E + 2(N−20) ≥ 22.

| Group | Multiplicity | Maximum price per vertex |
| --- | ---: | ---: |
| Initially active survivor | 58 | 72,130,950 |
| Preliminary deletion | 35 | 5,247,746 |
| Final deletion | 1 | 86,509,526 |
| Initially inactive | 83 | −2,987,911 |

The weighted sum is at most **4,205,779,123**. The required total
**4,211,405,765** exceeds this by **5,626,642**. Scaling by any positive
denominator preserves the strict gap.

[FrontierDual.noProfile](lean/FrontierDual.lean) needs only `jointLive`,
the excess floor and the new inequalities. [Frontier177](lean/Frontier177.lean)
specialises it to both incidence modes and all 444 pairs of the sorted
table. Independently, `frontierCell177` applies the price to a graph
ledger. [FrontierTerminal](lean/FrontierTerminal.lean) keeps both
terminal degrees on each inactive vertex. The proof uses every ordered
degree pair allowed by its width. It does not require the repeated
inactive degree used by the earlier profile model.

[frontier177.py](frontier177.py) reads the prices from Lean, reconstructs
all three packed tables, checks the previous branch/X list and recomputes
the maxima over the full host domain. Lean checks the deletion columns,
all degree splits and all live labels independently. The conclusion is
specific to this cell. No other order-177 cell is counted as closed by
this certificate.

## What changes at cap 20

The original [profile at 160](../Cap20Research/lean/Profiles20.lean) has
total bare degree 2,177. Each bare edge contributes two, so this is
impossible. At 161 the total is 2,249,484 / 1,024, which is not an integer.
[Refinement20.lean](lean/Refinement20.lean) proves both facts and checks
new integer weights on subsets of the same respective sample lists.

| Order | Weights | Total bare degree | Initial maximum | Degree sum per terminal side |
|---|---|---:|---:|---:|
| 160 | Reweighted | 2,190 | 7 | 1,964 |
| 161 | Reweighted | 2,176 | 8 | 2,000 |
| 160 | New types, paired | 2,172 | 9 | 1,968 |
| 161 | New types, paired | 2,182 | 6 | 2,002 |

All four assignments use denominator one. They satisfy the original
`feasible` predicate, including the six group counts, signed flow
equalities, price inequalities and threshold checks. They have even bare
and marked degree sums on the whole vertex set, the active set, and its
complement. The terminal multisets can be split into two identical sides,
each with the correct counts, even degree sum and nonnegative comparison
sum. In particular these tests do not rely on odd entries cancelling
between the two sides.

The first deletion is a further constraint. While the full support is
present, its selected labels must be the initial labels and its score
must attain the maximum among the active rows. The score column above is
`3e + 2B − 2(C−8)`. The first parity-only reweightings failed this test.
The displayed reweightings enforce it as well. Theorems `refined160` and
`refined161` check them, and `stillBlocked160` and `stillBlocked161` apply
weak duality to arbitrary bids.

## A stronger necessary inequality

At an initially inactive vertex x, let W be the initial marked degree
plus twice the initial bare degree. Write d₀ and d₁ for the two terminal
side degrees **at x**. Both count bare edges and each surviving marked
edge belongs to just one side. Deletions can only decrease the total.
Hence d₀ + d₁ ≤ W. The definitions of the six price groups use `d0` for
both inactive side degrees and `d1` for both active side degrees.

This local inequality rules out every assignment confined to either
original cap-20 sample list. In both lists the last vertex has two marked
neighbours outside the initial support. Consequently some inactive vertex
has a marked neighbour in the support. Every such inactive type on those
lists has W < 32, yet each available inactive terminal degree is at least
16. Theorem `excluded_supports` proves the contradiction with arbitrary
multiplicities. It uses the last row, the inactive rows and the inactive
terminal degrees only.

Summing the pointwise inequality after taking positive parts gives the
following additional test for each integer r, where (u)₊ = max(0,u).

    ∑ inactive (2r − W)₊ ≤ ∑ inactive [(r − d₀)₊ + (r − d₁)₊]

[TrialBudget.lean](lean/TrialBudget.lean) proves this inequality for every
ready trial. At r = 16, all eight original profiles have right side zero.
The table gives the left side in units of the indicated denominator.

| Order | Denominator | Left side numerator |
|---|---:|---:|
| 160 | 1 | 26 |
| 161 | 1,024 | 44,642 |
| 173 | 1,024 | 29,693 |
| 174 | 1,024 | 25,519 |
| 175 | 1,024 | 16,211 |
| 176 | 1,024 | 22,880 |
| 177 | 1,024 | 23,788 |
| 178 | 65,536 | 1,642,673 |

The two cap-20 integer reweightings violate the inequality by 36 and 48.

## Allowing new row types

[Paired20.lean](lean/Paired20.lean) and [Paired21.lean](lean/Paired21.lean)
record new assignments. Each inactive row is assigned the same integer
degree d on each terminal side, with 2h + r′ ≤ 2d ≤ W. Here h and r′
count bare and marked neighbours outside the initial support. These
neighbours all survive. Assigning equal degrees is a choice in the
construction. General graph trials may have different side degrees.

The assignments at 160, 161 and 173 through 177 pass all the preceding
arithmetic tests. In particular `all_cuts` holds for every integer
threshold. The proofs expand each inactive sample into one initial row
and two side degrees, then check the original dual conditions with
denominator one. The existence of these assignments prevents this
combination of tests from ruling out the corresponding cells.

At 178, a new assignment with denominator **four** passes the paired
budget and the initial maximum test. Theorems `paired178` and
`paired_block178` certify it. The positive-part inequality holds for
every integer threshold by `all_cuts`. The
[minimum denominator analysis](#minimum-denominators-at-order-178)
below also pairs the surviving active degrees.

None of the profiles is a graph construction. They omit, among other
things, consistency of the full sequence of live sets and the joint
realisation of the two terminal graphs. The cap-20 and cap-21 minimum
theorems refer to their respective original scalar checkers.

## Pairing the active survivors

Let A be the initially active vertices left after the preliminary and
final erasures. It has s − k − 1 members. At **each** surviving vertex x,
the sum of the two side degrees lies between two quantities on the
initial row.

    2h(x) + r′(x) ≤ d₀(x) + d₁(x) ≤ W(x)

The singleton terminal load is the surviving marked degree plus twice
the surviving bare degree. Initially inactive neighbours are never
erased, giving the lower bound. Including all initial neighbours gives
the upper bound. [TrialInterface.lean](lean/TrialInterface.lean) proves
both in `Trial.ready`, identifies A in `tagged_record` and counts it in
`Ready.tagged_card`. The original inactive bound remains available as
`Ready.budget`.

[TrialBudget.lean](lean/TrialBudget.lean) proves `Ready.activeCut` for
every integer r.

    ∑ x ∈ A (2r − W(x))₊ ≤ ∑ x ∈ A [(r − d₀(x))₊ + (r − d₁(x))₊]

The two sides depend only on the initial survivor rows and the pooled
tagged degree counts. Each archived `d1` sample contributes **twice**
its recorded multiplicity. [SurvivorProfiles.lean](lean/SurvivorProfiles.lean)
proves all eight violations and `noMatching20` and `noMatching21`.
Even arbitrary reassignment between sides and further rational splitting
of the weights cannot pair these two histograms. The archive is unchanged.

| Order | r | Left | Right | Violation |
|---|---:|---:|---:|---:|
| 160 | 11 | 23 | 0 | 23 |
| 161 | 12 | 42 | 0 | 42 |
| 173 | 11 | 24 | 0 | 24 |
| 174 | 12 | 57 | 42 | 15 |
| 175 | 13 | 73 | 0 | 73 |
| 176 | 12 | 54 | 0 | 54 |
| 177 | 13 | 90 | 52 | 38 |
| 178 | 13 | 359/4 | 0 | 359/4 |

## What can change when degrees are chosen anew?

At **160, 173, 174, 175 and 177**, changing just the tagged degree values
suffices. [JointProfiles.lean](lean/JointProfiles.lean) retains every
host multiplicity, deletion label and inactive degree. A tag block
contains a count, a zero-based index in the surviving active rows and
two degrees. The checker requires the blocks to exhaust each row
exactly. It checks both bounds at that row before expanding to the
original six groups. It also tests each side separately for both group
counts, even total degree and nonnegative comparison sum.

At **161, 176 and 178**, even replacing every terminal degree on both
sides fails with the original host counts and deletion labels.
[FixedHosts.lean](lean/FixedHosts.lean) uses only the two width
histograms, the cap and the two degree budgets. The signed inactive flow
fixes the inactive sum I. If P is the host contribution to the paid
inequality, the active sum is at most P − I. The combined comparison
must be nonnegative. The bounds below are in the original profile units.

| Order | Active budget | Inactive budget | Combined comparison at most |
|---|---:|---:|---:|
| 161 | 1,032 | 2,972 | −120 |
| 176 | 1,452 | 2,676 | −128 |
| 178 | 6,210/4 | 10,924/4 | −2,996/4 = −749 |

For the one-degree comparison contribution z, take the difference
u = z(t) − z(t−1). For each width W, bound z(l) + z(r) − u(l+r) by
evaluating it at the balanced split of min(W,2t). Lean verifies u ≥ 0
and checks **every** ordered pair l,r in [0,C] with l+r ≤ W. Summing and
using the degree budget proves the bound even after clearing a further
denominator. The active values of t are 13, 14 and 15 respectively.
The inactive value is 17 throughout. The Python replay instead takes
the maximum directly over all allowed pairs.

### Reweighting the same host types

[Reweighted.lean](lean/Reweighted.lean) changes multiplicities and
degrees at the three remaining orders. The `usesHosts` test checks that
each role, initial cut row and deletion label already occurred at the
same order. The following were the first joint assignments. Entries in the
last two columns are numerators with the indicated denominator.

| Order | Host multiplicities | Denominator | Side degree sums | Side comparison sums |
|---|---|---:|---|---|
| 160 | Fixed | 1 | 1,970 and 1,968 | 2 and 4 |
| 161 | Reweighted | 1 | 2,002 and 2,002 | 14 and 6 |
| 173 | Fixed | 1 | 1,954 and 1,954 | 120 and 170 |
| 174 | Fixed | 1 | 2,022 and 1,996 | 3,506 and 94 |
| 175 | Fixed | 1 | 2,048 and 2,032 | 2,274 and 178 |
| 176 | Reweighted | 1 | 2,070 and 2,070 | 128 and 128 |
| 177 | Fixed | 1 | 2,108 and 2,108 | 6 and 18 |
| 178 | Reweighted | 3 | 6,436 and 6,436 | 0 and 0 |

[JointCuts.lean](lean/JointCuts.lean) proves that the checked blocks give
a matching of the prescribed histograms and that all eight new profiles
pass the active cut for every integer r. The inactive degrees still come
in equal pairs on their original rows. The `joint_block` theorems apply
weak duality to the original scalar checker.

## Minimum denominators at order 178

At the cell (94,35,−20), the answer depends on which host labels may
occur. [Denominators178.lean](lean/Denominators178.lean) proves both
minima and gives the four existence statements in `denominators178`.

| Admissible hosts | Denominator 1 | Denominator 2 | Least positive denominator |
|---|---|---|---:|
| Arbitrary reweighting of the 33 labels in `pairs178` | Impossible | Exists | 2 |
| All labels allowed by `joint` | Exists | Exists | 1 |

A host label specifies the role, initial cut row and the two deletion
labels e and B. Multiplicities and terminal degrees may change, and a
label may be omitted or split into several rows. The distinction matters
even though the earlier denominator-three assignment used only archived
labels. The archived weights themselves already fail the fixed-host
test above.

### Two checked assignments

Both witnesses use first deletion score **7** in the convention
3e + 2B − 26. This score differs from the grid peak −20. The table
gives numerator sums. Each side separately needs even scaled degree
and nonnegative comparison.

| Witness | Denominator | New host types | Degree sums | Comparison sums |
|---|---:|---:|---|---|
| [Half178](lean/Half178.lean) | 2 | 0 | 4,288 and 4,294 | 4 and 184 |
| [Unit178](lean/Unit178.lean) | 1 | 11 | 2,144 and 2,146 | 0 and 6 |

In `Half178`, the preliminary row with marked degree 8, bare degree
13, two bare and eight marked neighbours in the support, e = 0 and
B = 11 has numerator one after merging all copies. Its weight is
genuinely one half. `Unit178` uses a different final deletion, with
initial marked degree 17 and bare degree zero. The archived final
deletion has marked degree 21. Eleven new labels suffice for this
witness. The minimum number of new labels is unknown.

The discovery procedure first searched over integer counts of host
labels using the necessary comparison bound below. It then assigned
ordered degree pairs to the surviving rows. For the integral witness
the candidate labels were expanded using fractional solutions of the
host constraints. Both witnesses pass the original six-group
`feasible` predicate, all threshold tests, the initial maximum, the
six parity checks, row-by-row attachment, separate side tests and
`jointCut` for every integer threshold. Both also imply rejection of
every original scalar bid at this cell by the existing weak duality
theorem. The [marked-edge cut](#marked-edges-used-by-deletions)
below excludes both assignments from graph trials.

### Why reweighting the archive cannot give denominator one

[TerminalBound178.lean](lean/TerminalBound178.lean) eliminates the
terminal degrees from a necessary inequality. Write z(d) for the
one-degree comparison contribution at this order. For 0 ≤ d ≤ 21,
Lean checks

    z(d) − 122d ≤ min(−1834, 14d − 2012, 24d − 2106)
    z(d) − 114d ≤ min(−1710, 20d − 1990).

For a pair of degrees summing to at most W, add the bounds for each
affine function and then take the minimum. This gives the corrections

    A(W) = min(−3668, 14W − 4024, 24W − 4212)
    I(W) = min(−3420, 20W − 3980).

With P the host payment and J the inactive degree sum fixed by the
signed flow, every joint profile therefore satisfies

    0 ≤ 122P − 8J + ∑ stay A(W) + ∑ idle I(W).

[HostSystem178.lean](lean/HostSystem178.lean) combines this inequality
with four counts, two flow equalities, the remaining aggregate bounds
and all 33 original thresholds. The projection needs neither parity nor
a particular first score. It applies to all tagged degree pairs, including
unequal pairs and interior degrees.

[Branch178.lean](lean/Branch178.lean) checks a tree whose 25 internal
nodes split an integer sum of multiplicities at n into the two cases
at least n+1 and at most n. Each of the 26 leaves takes a nonnegative
integer combination of lower bounds. The resulting coefficient of
every archived host is nonpositive, while the right side is strictly
positive. This excludes every integer assignment to those counts.
`noIntegralReweight178` transfers that contradiction to `joint` and
`usesHosts` directly. No solver status enters the proof.

In the certificate, the newest branch constraint has index zero.
After the branch constraints come both signs of the six equalities,
the eight aggregate bounds, then c, t, c minus loss and t minus loss
at each integer threshold from −19 through 13.

## Marked edges used by deletions

The cap-independent [edge count](lean/DeletionEdges.lean) gives a
necessary condition for the deletion sequence. It rules out eight of
the first ten joint assignments, including the three then known at 178.
The [joint tests with this cut](lean/MarkedProfiles.lean) still admit
the two integral assignments at 174 and 175. A later search found
[two new assignments at 178](#full-domain-jointwithedges-at-178).

### Counting the edges

Let K include every preliminary deletion and the last deletion. Write
A for the initially active vertices that survive and I for the initially
inactive vertices. The initial active set is K ∪ A. Every vertex in I
survives. At a deleted vertex, q and a are the initial marked and bare
degrees into K ∪ A. Write m and b for the total initial marked and bare
degrees. The exterior bare degree is h = b − a. The bare degree at
deletion is B.

The number X of bare edges between K and A can be recovered exactly.

    X = Σ_K (2B − b − h).

Indeed, b − B counts bare neighbours deleted earlier. In Σ_K a, each
bare edge within K occurs twice. Subtracting 2Σ_K(b − B) cancels those
edges and leaves just the crossing. Lean proves this as
`Series.bareCrossing`. The original [cap-21 crossing bound](lean/Crossing179.lean)
now follows by nonnegativity of that count.

For vertices in A the terminal bare degree sum is Σ_A b − X. Bare edges
contribute to both sides and each marked edge contributes to one.
Consequently the terminal marked degree sum M and the marked crossing L
between K and A are determined by the recorded data.

    M = Σ_A (d₀ + d₁) − 2(Σ_A b − X)
    L = Σ_A m − M

A marked edge within K can be used only at its first deleted endpoint.
A marked edge from K to A can be used only at its deleted endpoint.
The sum Σ_K q counts the former twice and the latter once. Adding L therefore
gives twice the number available. When x is deleted it requires 8 + e(x)
marked neighbours still live. They belong to the remaining part of the
initial active set. Thus

    2Σ_K (8 + e) ≤ Σ_K q + L.

The inequality allows neighbours still present to have lost live status.
`Series.activeEdges` telescopes the induced degree sum after each
deletion, including the last step. `Series.markedEdges` uses inclusion
of the live set in the remaining part of the initial active set.
[TrialInterface.lean](lean/TrialInterface.lean) proves
`terminalMarked_record`, `lost_record` and `edgeCut_record` from the
actual series and terminal colouring. The result is available via
`Trial.Ready.markedCut` to every checker using `Trial.reduce`.

### Replay on joint profiles

Every numerical column after D is multiplied by that denominator.
Slack is available minus required. The Lean test compares twice the
required count to the undivided right side, so fractions need no rounding.

| Order | D | X | M | L | Required | Available | Slack |
|---|---:|---:|---:|---:|---:|---:|---:|
| 160 | 1 | 17 | 358 | 171 | 251 | 247 | −4 |
| 161 | 1 | 2 | 370 | 154 | 248 | 238 | −10 |
| 173 | 1 | 4 | 498 | 286 | 342 | 340 | −2 |
| 174 | 1 | 13 | 400 | 311 | 344 | 379 | +35 |
| 175 | 1 | 11 | 450 | 239 | 332 | 344 | +12 |
| 176 | 1 | 24 | 482 | 229 | 329 | 324 | −5 |
| 177 | 1 | 15 | 500 | 202 | 327 | 313 | −14 |
| 178 | 3 | 9 | 1,456 | 554 | 997 | 949 | −48 |
| 178 | 2 | 4 | 966 | 381 | 667 | 637 | −30 |
| 178 | 1 | 0 | 478 | 208 | 330 | 322 | −8 |

`edgeCounts20` and `edgeCounts21` certify these counts. Theorems
`excludedEdges20` and `excludedEdges21` exclude any ready trial
whose six totals are proportional to a failed assignment, even under
arbitrary positive integer rescaling on both sides. `survivingEdges21`
proves `jointWithEdges` for the two surviving assignments. Graph
realisability would require additional checks. The original `joint` predicate, its
denominator minima and the graph endpoints are unchanged.

### Equivalent payment test

For a joint profile write P for the sum of `Sample.paid` over the full
list from `withTags`. Each deleted vertex has r = m − q marked neighbours
in I. Let R = Σ_K r. The signed inactive balance is zero, so subtracting
it from P leaves P unchanged. This cancels the inactive rows and their
degrees. The surviving active rows then contribute Σ_A(m + 2b − d₀ − d₁).
A deleted row contributes q + 2r − 2(8 + e) − 2(2B − b − h). Hence

    Σ_K q + L − 2Σ_K(8 + e) = P − 2R.

[MarkedPayment.lean](lean/MarkedPayment.lean) proves this identity and
the equivalent test **P ≥ 2R** for every joint profile at caps 20 and 21.
The original paid inequality requires only P ≥ 0. At order 178 all three
earlier assignments have P = 0. The required lower bounds in numerator units
are 16 for `Unit178`, 60 for `Half178` and 96 for the denominator-three
assignment. A checker can therefore evaluate the cut with the existing
paid sum and the deletion rows alone.

## Full-domain jointWithEdges at 178

At (94,35,−20), **both denominators work**. The theorem
[`edgeDenominators178`](lean/EdgeDenominators178.lean) gives two
explicit witnesses to the unchanged `jointWithEdges` predicate.
`minimumEdgeDenominator178` proves that its least denominator over the
full host domain is one. Each witness uses host labels outside
`pairs178`. This leaves the earlier exclusion of integral reweightings
of those 33 labels intact.

The last four columns give numerators with denominator D. The first
score is 3e + 2B − 26 at the initial maximum. It differs from the
grid peak −20.

| Witness | D | First score | Side degree sums | Side comparisons | Marked edges required | Available |
|---|---:|---:|---|---|---:|---:|
| [EdgeUnit178](lean/EdgeUnit178.lean) | 1 | 7 | 2,144 and 2,146 | 4 and 6 | 331 | 331 |
| [EdgeHalf178](lean/EdgeHalf178.lean) | 2 | 8 | 4,290 and 4,288 | 4 and 20 | 667 | 667 |

Both meet the cut with **equality**. In the integral assignment the
bare crossing X is zero, the terminal marked mass M is 458 and the
marked crossing L is 226. In the half-integral assignment their scaled
values are 4, 906 and 448. Theorems `edgeData178` and `edgePayment178`
verify the counts and the equalities P = R = 0 in the payment test.
The previous three assignments at 178 had P = 0 and R > 0.

The half-integral witness has total weight 1/2 on the preliminary
label (m,b,a,q,e,B) = (8,13,3,8,0,10). `EdgeHalf178Odd` sums over
all copies of the label, so combining duplicates preserves that
denominator. The replay finds 14 distinct host labels outside
`pairs178` in the integral assignment and 15 in the half-integral one.

### Finding and checking the assignments

The search used the payment test to subtract 2(m − q) from the
available degree budget at each deletion. It used fractional host
counts to select candidates from the full domain, then branched on
integer sums of multiplicities. A separate integer assignment chose
the ordered degree pairs for each surviving row. In the integral
witness, the 16 survivors with (m,b,a,q) = (21,0,0,19) contribute
fifteen pairs (11,10) and one pair (12,9). Restricting the difference
of the two degrees to at most two would miss this assignment.

The search only supplies data. Lean checks the full predicates with
`decide +kernel`, including the two separate side tests. Each witness
also satisfies the active cut at every integer threshold and implies
rejection of every original scalar bid at the cell. These conclusions
concern the arithmetic relaxation. Neither witness establishes a
graph realisation.

## Seven marked neighbours at equality

Write δ for the available marked edges minus the required ones. The
payment identity gives 2δ = P − 2R. In particular **P = R = 0 forces
δ = 0**. Then every vertex of A must have at least seven marked
neighbours in A.

To see this, follow a survivor y through the deletions. While live, y
has at least eight live marked neighbours by K₄-freeness. Deleting one
vertex leaves at least seven marked neighbours in the remaining part
of the initial active set, even if y ceases to be live at that step.
Any later increase in the shortfall below seven requires deleting a
marked neighbour while y is already outside the live set. This edge
was available at deletion but did not contribute to the live degree.
Each such edge can account for only one unit at one survivor.

[SevenNeighbours.lean](lean/SevenNeighbours.lean) sums the changes
through the last deletion. [SevenTrial.lean](lean/SevenTrial.lean)
identifies the total missed edges with δ. With g(y) the marked degree
of y inside A, the resulting bound holds for every cap.

    Σ_A (7 − g(y))₊ ≤ δ

### Testing the bound using the recorded pairs

On a surviving row let r = m − q and h = b − a count the marked and bare
neighbours in I. If x bare neighbours were deleted, the terminal degree
sum d = d₀ + d₁ equals g(y) + r + 2(b − x). We have x ≤ a and Σ_A x = X.
Define two deficits on each tagged row.

    J = (7 + r + 2h − d)₊
    F = (7 + r + 2b − d)₊

The first is at most (7 − g(y))₊. The second is at most that shortfall
plus 2x. Each bare crossing can cover two units only at the same
vertex. Rounding up half of F at each vertex gives a third test.

    Σ_A J       ≤ δ
    Σ_A F       ≤ δ + 2X
    Σ_A ⌈F / 2⌉ ≤ δ + X

[SevenProfiles.lean](lean/SevenProfiles.lean) applies the ceiling before
multiplying by the tag count. `jointWithSeven` adds all three tests to
`jointWithEdges`. At equality, `sevenPair` requires d ≥ 7 + r + 2h for
each attached pair. Both order-178 profiles start with (m,b,a,q) =
(8,13,1,8) and (d₀,d₁) = (14,14). Here r = 0 and h = 12, so the lower
bound is 31 and the recorded sum is 28.

[Seven178.lean](lean/Seven178.lean) checks the following totals. All
columns after D use numerator units, including the sum of ceilings.

| Assignment | D | δ | X | Σ J | Σ F | Σ ⌈F / 2⌉ |
|---|---:|---:|---:|---:|---:|---:|
| EdgeUnit178 | 1 | 0 | 0 | 37 | 181 | 100 |
| EdgeHalf178 | 2 | 0 | 4 | 70 | 366 | 218 |
| pairs174 with tags174 | 1 | 35 | 13 | 144 | 237 | 126 |
| pairs175 with tags175 | 1 | 12 | 11 | 60 | 222 | 123 |

All four fail all three tests. `sevenRejects178` proves that both
order-178 profiles pass the earlier predicate and fail the new one.
`noSevenMatch178` rules out any actual series with a terminal colouring
on a K₄-free graph whose five totals agree with either profile up to
positive rescaling.

## Full-domain exclusion at 178

**No denominator works for `jointWithSeven` at (94,35,−20).**
[SevenDomain178.lean](lean/SevenDomain178.lean) proves
`noJointWithSeven178` for arbitrary D and `sevenDenominators178` for
D = 1 and D = 2. The host and tag lists are unrestricted. Any positive
rational weights can be expressed with a common denominator.

The proof uses the full deficit inequality alone among the three new
tests. Write U for the weighted sum Σ_A F from the previous section.
Use numerator units throughout, so the host counts sum to 178D.
The test requires

    2U ≤ 2δ + 4X = P − 2R + 4X ≤ P + 4X.

But `sevenGap178` gives the following inequality using just `feasible`
on the combined list and `attached` on the surviving hosts and tags.

    106345 D ≤ 1800 (2U − P − 4X)

Since D is positive, the two inequalities are incompatible. The doubled
deficit exceeds even P + 4X by more than 59D. No parity, initial maximum,
separate side comparisons or assumptions about the support of the host
list are needed for this gap.

### Checking the linear combination

[SevenLinear178.lean](lean/SevenLinear178.lean) records integer
multipliers for the existing inequalities and signed balances. Let V be
their weighted sum over the combined list. The threshold multipliers
use 25 of the 33 available thresholds. The original feasibility bounds
give

    24,965,709 D + 1,800 (P + 4X) ≤ V.

To bound V from above, let z(d) be the terminal comparison contribution
`Sample.z 178` at degree d. For each degree from 0 through 21,
[SevenPairs178.lean](lean/SevenPairs178.lean) verifies

    z(d) − 154d ≤ min(−2170, −1774 − 36d)
    z(d) − 114d ≤ −1710.

For an active survivor put W = 7 + r + 2b. Adding the first line for
both degrees and subtracting 36F gives at most
min(−4340, −3548 − 36W). Multiplying by 100 gives the correction on the
host. The tag counts for each index sum to the host multiplicity, so the
correction is used exactly once per unit of host weight.

[SevenColumns178.lean](lean/SevenColumns178.lean) reuses the certified
columns from `Inputs179`. Changing the order from 179 to 178 adds four
to `activeAt` on live rows and leaves it unchanged on inactive rows.
[SevenUpper178.lean](lean/SevenUpper178.lean) proves the translation
and sums the bounds below. The survivor bound includes its correction.
Labels with score −20 are tested in both deletion roles.

| Role | Labels | Multiplicity divided by D | Upper bound per unit |
|---|---:|---:|---:|
| Active survivor | 2,380 | 58 | 269,554 |
| Preliminary deletion | 23,387 | 35 | 277,817 |
| Last deletion | 5,253 | 1 | 431,181 |
| Initially inactive host | 12,188 | 84 | 330,934 |
| Inactive terminal degree | 22 | 168 | −171,000 |

    V ≤ 24,859,364 D + 3,600 U

Subtracting the bounds proves the gap. The multipliers were found using
a continuous relaxation of this one cell. Lean checks the integer
certificate directly. The certificate uses the existing `Bid` fields
to evaluate columns and adds a correction for the paired degrees. It
does not change the scalar checker or the archived grid directions.

## The full grid at 178

[PairGate178.lean](lean/PairGate178.lean) proves the graph exclusion
from coverage for every support s, deletion count k and peak m in
the grid. It uses the actual series and the same terminal colouring
throughout. On a survivor, the only attachment needed for the upper
bound is the pair of degrees i and j at that vertex and i + j ≤ W,
where W = m₀ + 2b is the original width and m₀ is the initial marked
degree. The two inactive degrees are each bounded separately by 21
and priced independently. In particular the reduction does not need
the equal inactive degrees used to encode the earlier joint profiles.

Let R sum the original marked contacts to initially inactive vertices
over all deleted vertices. Let X be the bare crossing and let P be
twice the unused credit a in the deletion ledger. The argument in
[PairCredit178.lean](lean/PairCredit178.lean) sums the exact one-step
residual identity. Every initially inactive vertex survives, so each
unused contact is either counted by R or missed within the initial
support. Thus `slack2 = P − 2R`. For a surviving initially active
vertex let r be its original marked degree outside the support. Put

    V = 7 + r + 2b = W − excess − 1
    F = sum of max(0, V − i − j) over these survivors.

The second seven-neighbour inequality gives 2F ≤ P − 2R + 4X.
Let u and v be the nonnegative prices of paid surplus and bare crossing.
A penalty t with t ≤ 2u and 2t ≤ v therefore satisfies

    t F + 2u R ≤ u P + v X.

The first term funds the shortfall on the paired survivors. Subtracting
2u times the exterior marked degree on each selected row accounts for
the second. The scalar price bounds alone lost this information.

For each supporting line (α, β), the kernel checks α ≥ −t and

    line(d) ≤ shift(k) + β + α d      for all 0 ≤ d ≤ 21.

Here `line` is the active terminal price. Adding the two inequalities
and using i + j ≤ W bounds their sum by

    2 shift(k) + 2β + α L + t max(0, V − i − j),

with L = W for α ≥ 0 and L = V otherwise. The minimum over the lines
is valid separately at every survivor. [PairFit178.lean](lean/PairFit178.lean)
proves this directly, including the sign change. Since Z is indexed at
order 179, the terminal degree price uses k+1 to represent the remainder
of order 178−1−k. Host columns at order 179 omit four units of active
charge per active row relative to order 178. Accordingly the generator
subtracts 4f from each active bound computed at 178 and the Lean target
subtracts 4sf. The proof of this translation is in
[PairLower178.lean](lean/PairLower178.lean).

The first replay left 5,756 cells after pairing the old directions
and adding the seven-neighbour direction. Of these, 5,050 had supports
from 60 through 109. The search prioritised negative peaks in that range,
solved linear programs on uncovered cells and tested rounded prices by
integer arithmetic. A greedy selection followed by deletion of redundant
directions gave 64 tables. The proof uses only their integer coefficients
and supporting lines. [The generator](paired178.py) reconstructs all
bounds, selects tables per row and regenerates the 39 modules.
[Endpoint178.lean](lean/Endpoint178.lean) lifts the resulting exclusion
to every larger order.

## Why the paired checker fails at 177

The [replay](paired177.py) evaluates the same 64 directions and 219
supporting lines at n = 177. There are 12,561 support and deletion pairs
and 37 peaks. Of 464,757 cells, 442,941 pass. The separate degree
comparison has minimum 125 at degree 21. Among the remaining cells,
(94, 35, −20) has best scaled margin −5,894,891 under the archived
directions. This is the same cell used in the earlier scalar obstruction.

The [new witness](lean/Seven177.lean) has 46 host entries. Twelve tags
assign both terminal degrees to the nine surviving active entries.
The denominator is four throughout. The following numbers are **numerators**.

| Quantity | Value |
|---|---:|
| Stay, preliminary, last, inactive counts | 232, 140, 4, 332 |
| Degree sums on the two terminal sides | 8,504 and 8,486 |
| Comparison sums on those sides | 48 and 0 |
| Required and available marked edges | 1,332 and 1,332 |
| Paid surplus P and exterior marked sum R | 0 and 0 |
| Bare crossing X | 7 |
| Outside deficit, full deficit F and rounded sum | 0, 9, 7 |

With zero slack, the outside deficit must vanish. The full deficit
passes because 2 · 9 ≤ 4 · 7. The rounded sum attains the bound
2 · 7 = 2X. Lean checks the whole `jointWithSeven` predicate,
including the side comparisons, parity and first selection.

### Why more prices cannot cover this cell

[PairedRows.lean](lean/PairedRows.lean) translates each sample to the
paired checker at the actual order. [Dual21.lean](lean/Dual21.lean)
keeps the paid surplus and bare crossing in the lower bound, for
arbitrary lists of integer thresholds. Write D for the denominator,
T for the target and U for the total of the six fitted upper bounds
with their group sizes. With the prices u, v and t defined above,
[PairedDual.lean](lean/PairedDual.lean) gives

    D T + u P + v X ≤ weighted price sum ≤ D U + t F + 2u R.

Each survivor cost cancels against the charge on its attached pair.
Splitting a host multiplicity among different tags preserves the
cancellation. The funding inequality gives t F + 2u R ≤ u P + v X,
so D > 0 forces T ≤ U. Every fit requires U < T. This rules out
even arbitrary survivor costs satisfying the paired bounds.
[Obstruction177.lean](lean/Obstruction177.lean) specialises the
contradiction to the witness and rejects every generated direction.

The obstruction concerns this arithmetic relaxation. Its fractional
multiplicities give no graph counterexample. No minimality of the
denominator or monotonicity in the order is used.

### Reproducing the search

Run `python3 -B paired177.py` for the solver-free replay of the prices
and the archived Lean witness. To repeat the optional proposal search,
choose a fresh output path and run

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B search177.py /tmp/profile177.json
```

[search177.py](search177.py) first verifies that the cell is uncovered.
It uses a rounded price from a continuous relaxation to keep candidates
within one unit of their group maximum. For the integer search it tries
initial maximum score 6, equal inactive degrees and active degree pairs
differing by at most one. The four groups retain 547, 242, 2 and 358
candidates. HiGHS chooses multiplicities subject to the side, parity,
selection, payment and seven-neighbour constraints. With the versions
below this reproduced the 49 weighted rows after attaching the tags.
These search restrictions are only a way to find a witness. The
universal bound on offers uses none of them.

## Live survivors before the last deletion

Let T be the set just before deleting z. Write A for the initially
active vertices in T minus z. For each y in A, write d for the sum
of its two terminal degrees, b for its original bare degree and r for
its original marked degree outside the initial support. Let H denote
the peak plus twice the score width. Here H = −20 + 26 = 6.

[LiveTrial.lean](lean/LiveTrial.lean) attaches four numbers to y.

* L counts bare edges to deleted vertices. The final bare degree is b − L.
* V is one if y is live in T and zero otherwise.
* J is one if y is live in T and joined to z by a marked edge.
* E is the live marked degree in T minus eight when y is live, and zero otherwise.

The terminal load identity on a singleton gives the exact number W of
marked neighbours in A. Define the marked deficit g by

    W = d − r − 2(b − L)
    g = max(0, 7 − W).

We require 0 ≤ L ≤ a, where a counts initial bare contacts inside the
support. Also 0 ≤ W and W + J is bounded by the initial marked degree
into the support. If V = 1, then E ≥ 0 and

    8 + E ≤ W + J
    3E + 2(b − L) ≤ H.

The second inequality uses the score just before deleting z. Any bare
edge to z can only increase the bare degree at that time. Let X be the
bare crossing, e the last vertex's live excess and δ half the marked
slack `slack2`. The graph proof gives

    Σ L = X                 Σ g ≤ δ
    Σ V ≥ q − 1             Σ J = 8 + e
    Σ E + e ≥ β.

Here q is the witness order and β its excess floor. The count and energy
bounds come from the same live set. The J identity sums incidence from
z over that set, using the absence of loops. The seven-neighbour theorem
bounds the deficit. This uses no equality between the two degrees of
an initially inactive vertex.

### Testing the first witness

Every live vertex must have d ≤ marked degree + min(2b, H).
Write R = ⌈max(0, 7 + r + 2b − d)/2⌉ for the loss required to reach
seven without a marked deficit. Each R ≤ L + g. Evaluate the bare
degree and W at L = R. Let N₇ and N₈ count rows that pass the bare
limit at that loss and reach at least seven or eight marked neighbours
in A respectively. [The pointwise bounds](lean/LiveModel.lean)
and [their weighted sums](lean/LiveProfiles.lean) imply

    live count ≤ N₇ + X + δ − Σ R
    live count ≤ N₈ + 8 + e + X + δ − Σ R.

For a live row, L must be at least R. Increasing L by even one costs
one unit of the spare budget. At L = R, a row with W = 7 needs J = 1.
In the first witness δ = 0 and X = Σ R = 7 in numerator units.
Every loss is therefore forced. Width permits 69, N₇ = 64, N₈ = 12
and the final vertex supplies 32 contacts after scaling by four.
The last bound is 44, below 76. `pinnedFails` permits any relabelling
preserving the seven projected sums.

### Pricing and the replacement profile

For nonnegative live and excess prices c and h, signed contact price j,
paid price u and crossing price v, add the following reward to the two
degree prices at each survivor.

    c V + h E − j J − v L − 2u g

Add h e + j(8 + e) to the last row and c(q − 1) + h β to the target.
The aggregate inequalities pay the reward using the same crossing and
marked slack as the earlier paired calculation. The reward charges
the actual losses and marked deficits once. At zero new prices
`Live.lift` recovers every old fit. [The generator](lean/LiveGenerator.lean)
maximises over ordered degrees at each sum and enumerates every valid
label for that sum. [The dual argument](lean/LiveDual.lean) bounds
even offers with arbitrary survivor costs.

The new [Lean witness](lean/Live177.lean) has 45 host entries and 12
labelled tags. Multiplicities are in quarters. The table uses numerators.

| Test | Value |
|---|---:|
| Terminal degree sums | 8,510 and 8,484 |
| Side comparison sums | 0 and 4 |
| Required and available marked edges | 1,304 and 1,306 |
| Bare losses and crossing | 6 and 6 |
| Marked deficit and half the marked slack | 2 and 2 |
| Live count, links and live excess | 76, 32 and 64 |
| Last excess | 0 |

The same degree pair (16, 15) on the first host splits into one unit
with no bare loss and six units with one loss each. The former has W = 5
and consumes both units of marked deficit. The latter have W = 7.
The live rows with W = 7 use 22 final contacts. Another ten contacts
go to rows with W = 9 and live excess two. The remaining 44 live units
have excess one. This gives all 64 excess units and uses every contact.

Run `python3 -B live177.py` to read the Lean data and check both
profiles without a solver. To repeat the optional search, use a fresh
output path.

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B search_live177.py /tmp/live177.json
```

The search reuses the earlier shortlist at this cell and expands the
survivor labels to 3,805 candidates. It permits new multiplicities and
charges each loss to the crossing. The proposal restrictions do not
enter the universal proof. No minimum denominator is claimed. The model
counts contacts and degrees without constructing a graph realising them.

## Intrinsic witness bounds at low peaks

Work on the live set in T immediately **before** the last deletion z.
Write N for its size, E for its total marked excess over eight, Z for
the excess at z, and J for the number of marked neighbours of z with
live degree ten. The peak condition gives 3e + 2b ≤ H at every live
vertex, where H = m + 2(C − 8). For H ≤ 6 all live degrees are at most
ten. There is no upper degree assumption on the ambient graph.

### Density

[LiveDensity.lean](lean/LiveDensity.lean) takes a minimal witness Q
through z. Its support lies in the live set, each witness degree is at
most the corresponding live degree and its excess x is at most E.
Write t for its support size. The existing intrinsic bounds give
20 ≤ t ≤ N and x ≥ 16.

If t ≤ 25 and x < 20, then x = 2|E(Q)| − 8t is even and x ≤ 18.
Thus Q has at most 4t + 9 edges and satisfies `Thin`. Relabel Q on
67 sites to use the [sharp density bounds](../Cap18Research/Lean134/project/WitnessOrder/SharpDensity.lean).

* For t ≤ 24 there are at most 105 edges. The two alternatives of
  `ratio_thirteen` are 24t ≤ 26x and 69t + 40 ≤ 77x. Both fail already
  at t = 20 and x = 18.
* For t = 25 there are at most 109 edges. The bound 8t ≤ 11x from
  `ratio_eleven` would require 200 ≤ 198.

Hence E ≥ 20 for N ≤ 25. When t is 26 or 27, `density_through_27`
gives 2t < 3x, so E ≥ 18 throughout N ≤ 27. For N ≥ 28 the original
E ≥ 16 suffices. Together these give **2E + N ≥ 60**.

### Degree-ten contacts

[LiveTens.lean](lean/LiveTens.lean) handles N ≤ 23 and Z = 0.
The witness through z has degree exactly eight at z. The degree sum
bound 10t implies `Thin`. After relabelling, `responds67` and
`eight_survives` give the hypothesis of
[`four_tens`](../Cap18Research/Lean134/project/WitnessOrder/FourTens.lean).
The four neighbours map injectively to marked neighbours of z and the
live degree cap keeps each at degree ten. Thus J ≥ 4. If Z ≥ 1 then
N − 1 ≥ 19 suffices, and if N ≥ 24 the survivor count alone suffices.
This gives **J + (N − 1) + 4Z ≥ 23**.

### Pricing both bounds

[IntrinsicTerminal.lean](lean/IntrinsicTerminal.lean) identifies the
three sums over attached survivors with N − 1, E − Z and J. In
[IntrinsicPrices.lean](lean/IntrinsicPrices.lean), let d and f be
nonnegative integer prices. A row with live flag V, excess e and
marked contact indicator j gains

    d(2e + V) + f(j [e = 2] + V).

Add (2d + 4f)Z to the final reward and 59d + 23f to the target.
The constant 59 accounts for the one copy of z in N. No test of N is
needed in the generator. Above H = 6 the old rule applies, and setting
both prices to zero preserves every earlier fit at every peak.

### A new obstruction at the same cell

At (94, 35, −20) the translated peak is six. The two
[Lean profiles](lean/Intrinsic177.lean) use denominator four.
All entries below are numerators.

| Quantity | Live177 | Sharp177 | Required |
|---|---:|---:|---:|
| Entire live count | 80 | 80 | ≥ 80 |
| Total excess | 64 | 80 | ≥ 80 at this size |
| Last excess | 0 | 0 | |
| Contacts to degree ten | 10 | 16 | ≥ 16 at this size and last excess |
| Density left side | 208 | 240 | ≥ 240 |
| Contact left side | 86 | 92 | ≥ 92 |

The replacement has 43 host entries and 11 labelled tags. After
dividing by four, its live degree counts at 8, 9 and 10 are **5, 10, 5**.
The last vertex has **4, 0, 4** contacts in those classes. In numerator
units the nine bare losses exhaust the crossing, all 1,291 available
marked edges are required, and the two side comparisons have surpluses
110 and 446.

[`intrinsicObstruction177`](lean/IntrinsicObstruction177.lean) applies
the same linear combination to the weighted rows. It excludes every
fitted offer at this cell, including arbitrary survivor costs, so
`intrinsicRejects177` excludes every generated direction. The theorem
`intrinsicCovered178` transfers the earlier cover. The profile has
fractional row weights. It establishes a limit of this checker.

Run `python3 -B live177.py` for an independent integer replay from
the Lean lists. An optional search using a fresh path is

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B search_live177.py --intrinsic --seconds 300 /tmp/intrinsic177.json
```

This search uses the existing shortlist. It asks for E ≥ 20, J ≥ 4
and at least five degree-ten survivors outright. These restrictions
guide the choice of profile only. The proof checks the resulting rows
in the full model with both linear bounds. It makes no claim about the
minimum possible denominator.

## Effective clients at low peaks

Use N, E and Z as above. Write A₈ and T₁₀ for the numbers of live
vertices of degrees eight and ten. Write J₈ for the number of
degree-eight live neighbours of the last vertex z. All degrees and
contacts refer to the marked graph on the live set just before
deleting z.

### Counting effective incidences

Work first in a minimal witness Q of maximum degree ten with at most
107 edges, and fix a degree-eight centre. Let L be its degree-eight
neighbours, S its effective sources and T all witness tens.
[EffectiveClients.lean](lean/EffectiveClients.lean) counts incidences
between L and T. The lemmas
[`four_sources`](../Cap18Research/Lean134/project/WitnessOrder/FourTens.lean)
and [`charge_iff`](../Cap18Research/Lean134/project/WitnessOrder/Density.lean)
give demand at least 4|L| and |S| ≥ 4. The bound
[`ten_four_clients`](../Cap18Research/Lean134/project/WitnessOrder/ClientFive.lean)
limits each ten to four clients. For a ten in S the
[definition of sources](../Cap18Research/Lean134/project/WitnessOrder/Recipients.lean)
gives at most one neighbour in L. Thus

    4|L| ≤ 4(|T| − |S|) + |S| ≤ 4|T| − 12.

For Sharp177 this would require seven tens where there are only five.
Equivalently, including the centre, the four sources could serve at
most eight clients between them and the fifth ten at most four more.
The five eights would require twenty incidences.

[LiveClients.lean](lean/LiveClients.lean) proves the transfer for any
such witness through z when H ≤ 6 and Z = 0. Its degree at z must be
eight. Its neighbours there form a subset of the eight live neighbours,
so the sets agree. Each live eight in that set has witness degree
eight. Conversely each witness ten stays a ten by the live degree cap.
This proves **T₁₀ ≥ J₈ + 3** without assuming equality of the two supports.
When N ≤ 21 the witness has at most 105 edges by the degree sum.

### Eliminating the size test

At a low peak every live degree is eight, nine or ten, hence
T₁₀ = E − N + A₈. Also A₈ ≥ J₈ + [Z = 0]. Outside the small case
N ≤ 21 and Z = 0, it suffices to show

    E + N + [Z = 0] + 3Z ≥ 43.

For N ≤ 25 use E ≥ 20. If Z = 0 then N ≥ 22 in this case, and if Z
is positive use N ≥ 20. For N = 26 or 27 use E ≥ 18. From N = 28 on,
2E + N ≥ 60 gives E + N ≥ 44. Combined with the small case this proves

    T₁₀ + 2(N − 20) + 3Z ≥ J₈ + 3.

[ClientPrices.lean](lean/ClientPrices.lean) adds a nonnegative multiplier
for this bound when H ≤ 6. Each survivor with live flag V, excess e
and contact j earns 2V + V[e = 2] − j[e = 0]. The last vertex earns
[Z = 2] + 3Z. The target is 41 because the survivors count N − 1.
[ClientTerminal.lean](lean/ClientTerminal.lean) sums the rewards on
the graph record. Setting the multiplier to zero preserves all earlier
fits, and above H = 6 the original live prices apply.

### Two denominator-four obstructions

At (s, k, m) = (94, 35, −20) all three assignments have N = 20 and
Z = 0. The table uses numerators throughout. Degree classes are listed
in the order eight, nine, ten.

| Quantity | Sharp177 | Client177 | Slack177 |
|---|---:|---:|---:|
| Degree counts | 20, 40, 20 | 16, 48, 16 | 16, 47, 17 |
| Contacts at z | 16, 0, 16 | 4, 12, 16 | 4, 11, 17 |
| Density, target 240 | 240 | 240 | 242 |
| Degree-ten contact, target 92 | 92 | 92 | 93 |
| Effective clients, target 164 | 156 | 164 | 165 |
| Required and available marked edges | 1291, 1291 | 1290, 1290 | 1293, 1294 |
| Bare crossing | 9 | 2 | 6 |
| Side comparisons | 110, 446 | 114, 0 | 26, 3608 |

The [kernel checks](lean/Client177.lean) reject Sharp177 and certify
both replacements against the same strengthened predicate. Client177
has integral live degree and contact counts after division by four.
Both replacements split the last vertex equally between two host
types. Slack177 also has fractional live degree counts.
[`clientObstruction`](lean/ClientObstruction177.lean) uses any such
weighted assignment to exclude every fitted offer at the cell,
including arbitrary survivor costs. The result proves a limitation of
the checker. Graph realisability and minimum denominator are separate
questions.

Run `python3 -B live177.py` for the solver-free replay. The optional
searches use the same shortlist as before. The first command reproduces
the earlier proposal with coefficients 3 and 12 and tests it against
the tighter target. The second searches directly with coefficients
2 and 3. Both check the resulting rows by exact arithmetic.

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B search_live177.py --client-seed --seconds 300 /tmp/client177.json
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B search_live177.py --clients --seconds 300 /tmp/slack177.json
```

## Four tens and adjacent eights

At H ≤ 6 write N for the terminal live count, T₁₀ for the number of
live tens, Z for the last excess and J₈ for the number of live eights
adjacent to the last vertex in the marked graph. Include the last
vertex in N and T₁₀ whenever applicable.

### Direct link proof

[FourTenLink.lean](lean/FourTenLink.lean) proves the exclusion without
enumeration. In a thin minimal witness of maximum degree ten with
exactly four tens, every eight sees all four by `four_tens`. Suppose
two eights z and y are adjacent. In the eight-position link H of z,
let S be the neighbours of y and let B be the remaining positions
after removing S and y. All tens of the link belong to S, so |B| ≤ 3.
The link is triangle-free, so S is independent. Each member of S has
link degree at least two and therefore has a neighbour in B.

Omit one member of B. By `Survives` there is a nonempty stable set A
avoiding it. The eight y cannot be in A. Each ten in A spends its
single exit on y, and a nine has no exits. Thus every neighbour in B
of a member of A is in A. In particular A meets B, even if its first
known member lies in S.

Colour S one colour and the rest of the link the other. Monochromatic
edges can only lie in B. None crosses from B ∩ A to B ∖ A. Both
parts are nonempty and together they have at most three elements, so
there is at most one monochromatic edge. This contradicts `hard_link`.
The proof needs neither the 107-edge hypothesis nor an exact count of
nines in the link.

### Independent census

[LinkCensus.lean](lean/LinkCensus.lean) checks the count for the
specific labelled link with y, its four independent ten-neighbours
and three nines. Each nine has a five-bit mask for its edges to y and
the tens. The remaining three bits are edges among the nines. Lean
filters impossible masks early and tests firmness by fixing the colour
of y, trying all eight colourings of the nines and minimising each
ten's monochromatic edge count independently. It then tests nonempty
stable subsets for the omission of every position.

The separate [Python replay](link177.py) visits all 262,144 edge masks
and checks all 128 colourings up to simultaneous reversal when needed.
Both calculations give **3,622** triangle-free links of minimum degree
at least two, **126** of these firm, and **zero** firm links satisfying
`Survives`. The graph theorem uses the direct proof above, independently
of the bit encoding.

### From the witness to the price

For a minimal witness with at most 107 edges and an eight at the centre,
let t count its tens and j its eight-neighbours. When t = 4 the direct
proof gives j = 0. When t ≥ 5, `client_bound` gives j + 3 ≤ t, so
j + 8 ≤ 2t in both cases. For N ≤ 21 and Z = 0, the support through
the last vertex has at most 105 edges. The earlier
[`witness_transfer`](lean/LiveClients.lean) gives J₈ ≤ j and t ≤ T₁₀.

[LiveLink.lean](lean/LiveLink.lean) proves the branch-free bound

    2T₁₀ + 3(N − 20) + 8Z ≥ J₈ + 8.

For N = 22 or 23 and Z = 0, the four-ten contact result gives T₁₀ ≥ 4
and J₈ ≤ 4. For N ≤ 25 the histogram and E ≥ 20 imply
T₁₀ + (N − 20) ≥ J₈. This suffices if Z ≥ 1, and also if N ≥ 24
because T₁₀ + 2(N − 20) ≥ 8. For N ≥ 26 use J₈ ≤ 8 + Z.

[TenCut](lean/ClientPrices.lean) shares the row arithmetic for the
client and link bounds. At a low peak the new multiplier prices
3V + 2V[e = 2] − j[e = 0] on a labelled survivor and 2[Z = 2] + 8Z on
the last vertex. Since the sum of live flags V is N − 1, the target
is 65. [LinkTerminal.lean](lean/LinkTerminal.lean) proves payment for
the same graph record as before. The earlier prices lift by setting
the new multiplier to zero.

### The remaining cell

[Link177.lean](lean/Link177.lean) checks the following data at
(94, 35, −20). Each column uses denominator four and entries are
numerators. Degrees and contacts are ordered eight, nine, ten.

| Quantity | Client177 | Slack177 | Link177 | LinkSlack177 |
|---|---:|---:|---:|---:|
| Live degrees | 16, 48, 16 | 16, 47, 17 | 16, 48, 16 | 16, 47, 17 |
| Last contacts | 4, 12, 16 | 4, 11, 17 | 0, 16, 16 | 0, 15, 17 |
| Density, target 240 | 240 | 242 | 240 | 242 |
| Ten contacts, target 92 | 92 | 93 | 92 | 93 |
| Effective clients, target 164 | 164 | 165 | 168 | 169 |
| Link, target 260 | 256 | 258 | 260 | 262 |

Both replacements put all four units of the last vertex on the same
host of marked degree 18. In Link177 each live survivor tag has weight
divisible by four. This gives three other eights, eight nonadjacent
nines, four adjacent nines and four adjacent tens, where adjacency is
to the last vertex. The remaining weights include fractions. The
side comparison surpluses are 142 and 64 for Link177, and 50 and 26
for LinkSlack177.

[`linkObstruction`](lean/LinkObstruction177.lean) applies to either
profile and excludes all fitted offers at this cell. The minimum denominator for this model remains open.

Run `python3 -B link177.py` for the census and `python3 -B live177.py`
for all profile checks. To repeat the optional searches in fresh paths,
use the following commands. The first fixes the live histogram and
last host to look for an integral live pattern. The second uses the
four intrinsic bounds directly. The search filters and shortlist play
no role in the universal proof.

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B search_live177.py --link-fixed --seconds 300 /tmp/link177.json
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B search_live177.py --link --seconds 300 /tmp/link-slack177.json
```

## Incidences into the tens

### Counting the available incidences

Take a minimal witness Q of maximum degree ten, order t ≥ 20 and at
most 105 edges. Write A₈, A₉ and T for its degree counts, X for its
total excess and I for the number of edges joining two tens.
[TenIncidence.lean](lean/TenIncidence.lean) uses `responds67` to supply
the outcomes for [`nine_tens`](../WitnessOrder/TightCuts.lean) and
`eight_survives` to supply survival for `four_tens`. Neither use
requires an envelope. Counting the ten endpoints gives

    4A₈ + 3A₉ + 2I ≤ 10T
    4t + 2I ≤ X + 12T.

The second line uses X = A₉ + 2T. The first floor is therefore 80.

For the improvement, [EightPair.lean](lean/EightPair.lean) labels a
degree-eight link by one of the seven certified matrices. It marks
every position occupied by a ten. If those positions are independent,
there are ten possible masks of size at least four across the seven
links. At each omitted position the remaining link must admit a
nonempty subset whose members have at most one exit for a ten and
zero otherwise. This permits every unmarked position the budget of
a nine. The kernel finds zero masks meeting all eight omission tests.
Thus an eight forces I ≥ 1. If there is no eight, then X = t + T
and 3t ≤ 13T forces T ≥ 5. Both cases give X + 12T ≥ 82.

### From a witness to the live graph

Take H ≤ 6 and count the last vertex in N, E and T₁₀. For N ≤ 23,
[LiveIncidence.lean](lean/LiveIncidence.lean) transfers the excess
and injects the witness tens into the live tens. A witness ten cannot
gain a marked neighbour under the live degree cap. If the witness
has more than 105 edges, E ≥ 212 − 8N ≥ 28 and the histogram gives
T₁₀ ≥ E − N ≥ 5. Thus [`sharp_small`](lean/SharpIncidence.lean)
proves E + 12T₁₀ ≥ 82 throughout this range. For N ≥ 24 the
[existing density bounds](lean/LiveDensity.lean) suffice, giving

    E + 12T₁₀ + 16(N − 20) ≥ 82.

[IncidencePrices.lean](lean/IncidencePrices.lean) pays each survivor
`e + 12V[e=2] + 16V` and the last vertex `Z + 12[Z=2]`. Since the
survivor count is N − 1, the target is 82 + 16·19 = 386, or 384
for the original bound. [IncidenceTerminal.lean](lean/IncidenceTerminal.lean)
proves the payment on the same graph record as the earlier prices.
The choice of bound is a price parameter. No test on N is needed.

### Profiles at (94, 35, −20)

[Incidence177.lean](lean/Incidence177.lean) checks the assignments
at denominator four. All entries below are numerator units. The two
price thresholds are 1,536 and 1,544.

| Profile | N | E | T₁₀ | E + 12T₁₀ | Price score |
| --- | ---: | ---: | ---: | ---: | ---: |
| Link177 | 80 | 80 | 16 | 272 | 1,488 |
| LinkSlack177 | 80 | 81 | 17 | 285 | 1,501 |
| Incidence177 | 80 | 80 | 20 | 320 | 1,536 |
| IncidenceSlack177 | 81 | 80 | 21 | 332 | 1,564 |
| IncidenceSix177 | 80 | 80 | 24 | 368 | 1,584 |

In ordinary units, IncidenceSix177 has degree counts (6, 8, 6) and
last contacts (2, 1, 5), with a single last host of marked degree 18.
Every live label has integral multiplicity. The two terminal comparison
surpluses are 62 and 144 in numerator units. Some other host weights
still include fractions. The search used a shortlist
only to find assignments. [`incidenceObstruction177`](lean/IncidenceObstruction177.lean)
uses the six-ten assignment against arbitrary fitted prices and bounds.
It implies rejection of every generated direction at this cell and
failure of full coverage. Taking the incidence price to be zero lifts
the order-178 cover. The minimum denominator for this model remains open.

Run `python3 -B link177.py` and `python3 -B live177.py` for independent
integer replays of the masks and archived assignments. The optional
proposal searches use fresh paths and require SciPy with HiGHS.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B search_live177.py --incidence --seconds 400 /tmp/incidence177.json
python3 -B search_live177.py --incidence-sharp --seconds 400 /tmp/incidence-sharp177.json
python3 -B search_live177.py --incidence-fixed --seconds 400 /tmp/incidence-six177.json
```

## The excess floor at twenty live vertices

### Why a ten can serve at most three eights

In a K₄-free minimal witness with at most 93 edges, suppose a ten has
four light neighbours, meaning four vertices of degree eight. If a
prescription response loses the ten, `Response.no_light` also loses
those four. Their link is triangle-free. Applying `Order27.link_bound`
to the four chosen vertices bounds their internal degree sum by eight.
Thus `bill_of_missing` requires at least

    120 + 2·10 + 14·4 − 8 = 188

in twice-edge units. Only 186 are available. Every response retains
the centre. Now `ten_light` makes all the lights in its link independent.
Each remaining position sees at most one light by `Kept.light_bound`
and `Kept.space`. Every light needs at least two neighbours in the link
by `two_link`. Hence 2L ≤ 10 − L for L lights, contradicting L ≥ 4.
[TenLights.lean](lean/TenLights.lean) proves this for any finite order
given the responses.

### From the minimal witness to a price

Assume maximum degree ten. For t supported vertices write X for witness
excess, A for the number of eights and T for the number of tens.
[`light_capacity`](lean/LightDensity.lean) uses `responds67` and
`four_tens` to obtain 4A ≤ 3T. The degree identity X + A = t + T
therefore gives T ≤ 4(X − t). If t ≥ 20 and X ≤ 21, then T ≤ 4 and
X + 12T ≤ 69. The [previous incidence proof](lean/TenIncidence.lean)
requires at least 80, using `nine_tens`. This proves X ≥ 22 in the
93-edge range.

At H ≤ 6 the minimal witness through the last live vertex has maximum
degree at most ten. Its support is contained in the live set and its
excess is at most E. If N = 20 and E ≤ 21, it has exactly 20 supported
vertices and at most 90 edges, so the preceding contradiction applies.
For N ≥ 21, [the existing density floors](lean/LiveDensity.lean) give
the remaining cases of E + 2(N − 20) ≥ 22.

The price pays `extra + 2V` per survivor and `Z` for the last vertex,
where V is the indicator of live membership and Z is the last excess.
There are N − 1 live survivors, giving a target of 60. The
[graph proof](lean/ExcessTerminal.lean) sums these terms on the same
labels as the earlier prices. Setting the new rate to zero preserves
every earlier fit.

### What remains at (94, 35, −20)

[Excess177.lean](lean/Excess177.lean) checks the two rejections and
five replacements. N and E below are in ordinary units. Degree counts
and final contacts are ordered by degree 8, 9, 10. The last column
uses numerator units at denominator four, so the threshold is **240**.

| Assignment | N | E | Degree counts | Last contacts | Score |
| --- | ---: | ---: | --- | --- | ---: |
| IncidenceSix177 | 20 | 20 | (6, 8, 6) | (2, 1, 5) | 232 |
| IncidenceSlack177 | 20¼ | 20 | (5½, 9½, 5¼) | (2¼, ½, 5¼) | 234 |
| Excess177 | 20 | 22 | (3, 12, 5) | (2, 2, 4) | 240 |
| ExcessSix177 | 20 | 22 | (4, 10, 6) | (1, 2, 5) | 240 |
| ExcessSlack177 | 20 | 24 | (2, 12, 6) | (1, 2, 5) | 248 |
| ExcessNext177 | 21 | 20 | (7, 8, 6) | (1, 2, 5) | 240 |
| ExcessHigh177 | 20 | 30 | (1, 8, 11) | (0, 2, 6) | 272 |

The five replacements each have integral weights on all live labels
and a single last host. Other weights include fractions. The first
assignment also meets the earlier sharp incidence inequality exactly.
The 21-vertex assignment shows that the weighted checker can meet the
new price with E = 20. These are arithmetic assignments. The minimum denominator for this model remains open.

[ExcessObstruction177.lean](lean/ExcessObstruction177.lean) proves the
obstruction for arbitrary fitted offers, independently of the search
shortlist, and lifts the order-178 cover. The assignment ExcessHigh177
gives a further limitation. Consider an extra price for

    aE + b(N − 20) ≥ c.

With signed integer coefficients the target is c + 19b and the
assignment pays 120a + 76b in numerator units. This covers the target
exactly when c ≤ 30a. [ExcessBarrier177.lean](lean/ExcessBarrier177.lean)
iterates the payment proof for any finite list of such lines, each
with an arbitrary nonnegative integer rate. Any refinement using only
these linear prices must exclude (20, 30) to close the cell. The proof
does not assume that a proposed line holds on graphs.

Run `python3 -B live177.py` for the solver-free replay. To repeat the
optional searches with SciPy and HiGHS, use fresh output paths.
The first search leaves the live histogram free. The four fixed
patterns require integral live multiplicities and a single last host.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B search_live177.py --excess --seconds 400 /tmp/excess177.json
for pattern in six slack next high
do
  python3 -B search_live177.py --excess-fixed "$pattern" --seconds 400 "/tmp/excess-$pattern.json"
done
```

## Components of degree-eight survivors

Work before the last deletion. Let S be the initially active vertices
that survive **after** it. Let U consist of the vertices in S with
initial active marked degree q = 8 that are no longer live **before**
the last deletion. Write g for marked degree into S. Put F = Σ_U (8 − g)
and let B bound the number of marked edges from U to S ∖ U. Let δ be
the total missed marked contacts, so slack₂ = 2δ. For a deletion with
live marked degree 8 + e, count max(0, 8 + e − M) towards O, including
the last deletion.

For any witness order floor L + 1 and integer 0 ≤ M ≤ L,
[component_bound](lean/ComponentBound.lean) proves

    LF ≤ M|U| + M(L − M)B + (L + M(L − M))δ + LO.

There is no peak restriction. With the intrinsic order floor 20 and
M = 14, `component14` gives

    19F ≤ 14|U| + 70B + 89δ + 19O.

### Why components pay for the cut

[ComponentLayers.lean](lean/ComponentLayers.lean) groups vertices by
the deletion that extinguishes them. A live vertex of U must have all
eight initial active marked neighbours live, by the minimum witness
degree. Each layer is therefore a union of whole components in U.
The layers partition U by telescoping. Every paid contact from the
selected vertex x into U reaches its layer, since removing x breaks
the degree-eight condition there. The remaining contacts into U are
missed and their sum is at most δ.

Write K for one layer, α for its contacts with x, b for its boundary
in S ∖ U, d for its contacts with other deleted vertices and o for
the overflow at x. Then α ≤ |K| and α ≤ M + o. If b + d = 0, a
nonempty K has at least L vertices. Indeed, an initial minimal witness
through K can only exit via x. If it also met the far side, colour
the two proper restrictions to K ∪ {x} and the complement of K
separately. They have no common edge and every triangle lies in one
piece. [ComponentExit.lean](lean/ComponentExit.lean) combines their
colourings, contradicting minimality.

Thus Lα ≤ M|K| + Lo on clean layers. Otherwise weight α ≤ |K| by M
and α ≤ M + o by L − M. Since b + d ≥ 1, this gives

    Lα ≤ M|K| + M(L − M)(b + d) + Lo.

[ComponentCharge.lean](lean/ComponentCharge.lean) charges overflow
only once per deletion even when several components disappear together.
Summing and adding at most Lδ for the missed contacts proves the claim.

### Prices on the original rows

[ComponentTrial.lean](lean/ComponentTrial.lean) recovers g from each
attached degree pair and its bare loss. Use zero boundary contribution
on U. Outside U use g for a nonlive survivor and g + J − 8 − e for a
live one. The latter subtracts its marked contacts with the other live
survivors. This bounds B without adding a component label.

[HostRule.lean](lean/HostRule.lean) permits rewards on the host, pair
sum and live label, plus separate early and last deletion terms.
[ComponentPrices.lean](lean/ComponentPrices.lean) accepts a finite list
of independently priced thresholds M = 0,…,19. Write c = M(19 − M).
At unit rate, add twice the survivor contribution
M·1_U + c·boundary − 19·1_U·(8 − g), and 38 times the overflow per
deletion. Reserve 19 + c units of the paid price for slack₂. Only the
remaining price funds the seven-neighbour penalty. The graph
[terminal estimate](lean/ComponentTerminal.lean) and the
[weighted profile proof](lean/ComponentDual.lean) use the same split.
The [generator](lean/ComponentGenerator.lean) checks the total reserve
and maximises over all admissible labels, including interior values of B
in the deletion rows (there B denotes remaining bare degree).

### The full cell at order 177

The following are numerator units with denominator four. The two
sides use M = 14 and the boundary upper bound. Lean checks the
[five exclusions](lean/ComponentProfiles.lean) and the
[three replacements](lean/Component177.lean) at (94, 35, −20).

| Profile | 19F | RHS | Result |
| --- | ---: | ---: | --- |
| Excess177 | 2869 | 2838 | Fails |
| ExcessSix177 | 2926 | 2184 | Fails |
| ExcessSlack177 | 2945 | 2749 | Fails |
| ExcessNext177 | 2888 | 2408 | Fails |
| ExcessHigh177 | 2926 | 2184 | Fails |
| Component177 | 2888 | 3122 | Passes |
| ComponentSix177 | 2907 | 3701 | Passes |
| ComponentHigh177 | 2926 | 3314 | Passes |

All three replacements satisfy the sharp incidence and excess tests
and all 20 component inequalities simultaneously. Their minimum
surpluses over M are respectively 19, 19 and 38 at M = 19. The
first profile has zero missed contacts. The other two have integral
live multiplicities, a single last host, and fractional weights
elsewhere. Their live degree counts (eights, nines, tens) are
(4, 10, 6) and (1, 8, 11). Their respective (N, E) are (20, 22)
and (20, 30). In both of these profiles every member of U has g = 7.
The first profile instead has 152 numerator units at g = 7 and one at g = 8.

[ComponentObstruction177.lean](lean/ComponentObstruction177.lean)
proves failure for **every** fitted offer and rejection of every
generated direction at this cell. The high profile also defeats any
finite list of extra linear prices on N and E whose inequalities hold
at (20, 30). Empty component lists lift the order-178 cover unchanged.
These assignments certify a limitation of the arithmetic model.

Run `python3 -B live177.py` from this directory for a solver-free
replay of the archived Lean rows. The optional proposal commands use
a shortlist. The obstruction proof quantifies over the full checker
domain independently of this shortlist.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B search_live177.py --component14 --seconds 480 component14.json
python3 -B search_live177.py --components --seconds 480 components.json
for pattern in six high
do
  python3 -B search_live177.py --components-fixed "$pattern" --seconds 480 "component-$pattern.json"
done
```

## Initial links and four crossings at 177

Keep U, F, B, δ and O as in the [component argument](#components-of-degree-eight-survivors).
The two new inequalities use the same attached degree pairs, losses
and live labels. Neither requires a low peak. The link inequality
works at every cap. The crossing proof uses a cap of at most 23.

### Three endpoints in an initial link

Take a layer K extinguished at x. Let A be the vertices of K marked
adjacent to x and let α = |A|. In particular, a vertex of U with g = 7
and no missed contact belongs to A for its unique deleted neighbour.
The proof allows other values of g and missing contacts as well.

For y in A, take an initial minimal witness through y. Split the link of y
by adjacency to x in the ambient graph. The class adjacent to x is
independent by K₄-freeness. The hard-link property forces two distinct
edges in the other class. Their at least three endpoints avoid x,
since x has no neighbour in that class.

[InitialLink.lean](lean/InitialLink.lean) shows that any i in K ∖ A
can supply endpoints to at most six centres y in A. If it supplied
seven, its eight initial active marked neighbours would leave room for
just one partner j outside A. All seven centres would be adjacent to
that same j. Splitting the link of i by adjacency to j would then leave
at most one possible endpoint, contradicting the preceding argument.

Each endpoint outside K costs a boundary edge or an edge to a different
deletion. With b and d as in the component argument,
[LinkLayers.lean](lean/LinkLayers.lean) gives 3α ≤ 6(|K| − α) + b + d.
Summing, using Σd ≤ δ and F = Σ(α + d), gives
[the initial-link bound](lean/InitialBound.lean)

    9F ≤ 6|U| + B + 10δ.

Allowing eight centres per endpoint instead yields 11F ≤ 8|U| + B + 12δ.

### Why four additional edges are necessary

An extra edge joins K to another initially active vertex outside K
other than x. Every initial witness through its endpoint in K contains
that edge, because the endpoint has exactly eight available neighbours.
The edge belongs to two distinct triangles in the witness.

Suppose there are at most three extra edges. If two are disjoint, both
must have a triangle through x. Otherwise the two triangles of one
edge would require two more extra edges incident with it. Now take a
triangle avoiding x on the first edge. Its third vertex either lies on
the second edge or supplies another edge disjoint from the second.
In either case all three triangle vertices are adjacent to x, giving
a K₄. Thus [no_matching](lean/ExtraEdges.lean) leaves only a star or
an empty set of extra edges.

[TwoExit.lean](lean/TwoExit.lean) proves confinement for two exits.
An initial minimal witness meeting the region cannot extend beyond the
region and the exits. Otherwise the two proper restrictions admit
colourings. They share at most one edge. Interchanging both colours in
one restriction if necessary makes the colours agree there, and every
triangle lies in one restriction. Gluing contradicts minimality.

* For an outside centre v the only exits are x and v. Confinement
  leaves v with at most four neighbours, so v cannot occur in the
  witness.
* For an inside centre v take a witness through K ∖ {v}, which is
  nonempty by degree eight. This region has only x and v as exits.
* With no extra edge, single-exit confinement suffices.

In each case the witness lies in K ∪ {x}. Only x can have positive
excess, at most 23 − 8 = 15. The intrinsic lower bound is 16.
Thus [four_exits](lean/FourExits.lean) gives b + d ≥ 4 for every
nonempty layer. For each nonnegative integer M, the
[layer estimate](lean/ComponentCharge.lean) is 4α ≤ M(b + d) + 4o.
[FourBound.lean](lean/FourBound.lean) sums this and also proves the
weaker three-crossing consequence.

    4F ≤ MB + (M + 4)δ + 4O
    3F ≤ MB + (M + 3)δ + 3O

### Simultaneous pricing and the full cell

[InitialPrices.lean](lean/InitialPrices.lean) reserves five units of
the slack₂ price per unit of the link rate. Its survivor reward is
6·1_U + boundary − 9·lost. For a crossing threshold M, reserve M + 4,
add 2(M·boundary − 4·lost) on each survivor and charge
8·max(0, 8 + e − M) on every deletion, including the last.
[InitialTerminal.lean](lean/InitialTerminal.lean) funds the combined
price on graph data. The old component charges and the seven-neighbour
test share the same budget. The checker allows finite lists of rates
for M = 0,…,23. At the supported caps all larger thresholds have zero
overflow and weakly increase the right side.

[InitialProfiles.lean](lean/InitialProfiles.lean) verifies the following
failures in numerator units with denominator four and M = 14.

| Previous profile | Initial links | Three crossings | Four crossings |
| --- | ---: | ---: | ---: |
| Component177 | 1368 > 932 | 456 > 196 | 608 > 196 |
| ComponentSix177 | 1377 > 949 | 459 > 311 | 612 > 312 |
| ComponentHigh177 | 1386 > 958 | 462 > 230 | 616 > 232 |

The [new assignments](lean/Exits177.lean) all pass the earlier component
checker including sharp incidence. The first passes the weaker 11F
test by four units. The second passes the stronger link test. The last
two pass **all** link and crossing tests simultaneously.

| Profile | (\|U\|, F, B, δ, O₁₄) | Initial links | Four crossings at 14 | Least crossing surplus |
| --- | --- | ---: | ---: | ---: |
| Outside177 | (155, 113, 7, 0, 0) | 1017 > 937 | 452 > 98 | −360 at 12 |
| EndpointSix177 | (153, 103, 21, 0, 0) | 927 ≤ 939 | 412 > 294 | −161 at 11 |
| Exit177 | (150, 97, 35, 0, 0) | 873 ≤ 935 | 388 ≤ 490 | 13 at 11 |
| ExitSix177 | (151, 99, 35, 0, 0) | 891 ≤ 941 | 396 ≤ 490 | 5 at 11 |

In ExitSix177 the live multiplicities are integral. The 20 live
vertices comprise four eights, ten nines and six tens with excess 22.
The last vertex is an eight with one, two and five contacts of those
degrees respectively. Other weights are fractional. In U there are
99 numerator units with g = 7 and 52 with g = 8.

[InitialDual.lean](lean/InitialDual.lean) turns any simultaneous
assignment into a payment for every funded combination.
[ExitObstruction177.lean](lean/ExitObstruction177.lean) uses ExitSix177
to exclude every fitted offer and every generated direction at
(94, 35, −20), for either incidence setting. Zero new rates preserve
the cover at 178. No conclusion about graph realisability at 177 follows.

Run `python3 -B live177.py` for the solver-free arithmetic replay.
These optional searches discard the multiplicities of the three
previous and two intermediate profiles and reweight their host and
label combinations. Omit `--reweight` to use the larger shortlist.
Only the proposals depend on the shortlist.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B search_live177.py --exits --reweight exit.json
python3 -B search_live177.py --exits-fixed six --reweight exit-six.json
```

## Five crossings at 177

### A cut in a minimal witness

[FiveExits.lean](lean/FiveExits.lean) proves `witness_five` directly
for any K₄-free minimal non-colourable witness Q. Remove any vertex x
and split the remaining vertices into L and R, each meeting the support
of Q. At least five edges of Q cross between L and R. All steps below
take place in one witness. This ensures that the triangles used in the
recolouring argument belong to Q.

Suppose at most four edges cross. If all used a single vertex v on
one side, apply [two-exit gluing](lean/TwoExit.lean) on the other side
with exits x and v. The first side could have at most one witness
vertex. Its degree would be at most five, contradicting minimum degree
eight. This argument also excludes an empty cut.

[CrossingShape.lean](lean/CrossingShape.lean) now excludes a vertex v
with three crossing neighbours. There must be a fourth edge wc off v.
The only possible thirds for wc are x and v. Both are required, so xv is
absent by K₄-freeness. Each of the two crossings from v avoiding c must
then have both other neighbours of v as thirds. This forces a K₄.

Some crossing endpoint c is nonadjacent to x. Otherwise a triangle
avoiding x on any crossing would form a K₄ with x. Orient the cut with
c on the left. For a crossing cb, the two thirds must lie on opposite
sides, since neither b nor c has three crossing neighbours. Write them
as a and d, giving the path a-b-c-d. Apply the same argument to cd to
obtain de. If e = a, the diagonals ac and bd give a K₄. The four edges
of a-b-c-d-e exhaust the cut. This [classification](lean/CrossingPath.lean)
also rules out a four-cycle and disconnected patterns.

### Recolouring the path

The only triangles on the crossings are xab, abc, bcd, cde and xde.
In particular ab and de require the two end triangles, so xb, bd and
dx form a triangle even after deleting the four crossings. Minimality
gives a good colouring of this proper subgraph. Set ab opposite to xb
and de opposite to dx. The [Boolean extension lemma](lean/ChainColour.lean)
checks that bc and cd can then be chosen for every colouring of ac
and ce whenever xb, bd and dx are not monochromatic. The lemma uses
no axioms. [ChainReduction.lean](lean/ChainReduction.lean) extends the
colouring symmetrically and checks all triangles, contradicting minimality.

### From the witness to the price

Take an initial witness through a nonempty extinction layer K. At caps
through 23 it must meet the complement of K ∪ {x}, by the earlier
[excess argument](lean/FourExits.lean). This is where the cap enters.
Apply `witness_five` after deleting the trigger x, with K on one side.
Every crossing of the witness is an extra marked edge of the layer.
With the [component notation](#components-of-degree-eight-survivors),
5α ≤ M(b + d) + 5o for every nonnegative integer M. Summing gives
[the new bound](lean/FiveBound.lean) at every peak.

    5F ≤ MB + (M + 5)δ + 5O

[FivePrices.lean](lean/FivePrices.lean) and
[FiveTerminal.lean](lean/FiveTerminal.lean) reserve M + 5 units of
the slack₂ price, add 2(M·boundary − 5·lost) per survivor and charge
10·max(0, 8 + e − M) at each deletion including the last. The original
four-crossing rates remain independently available.

### The strengthened cell

[FiveProfiles.lean](lean/FiveProfiles.lean) checks both exclusions at
M = 11. [Five177.lean](lean/Five177.lean) supplies the replacements.
All entries below are numerator units with denominator four.

| Profile | F | B | δ | O₁₁ | Five-crossing test at 11 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Exit177 | 97 | 35 | 0 | 4 | 485 > 405 |
| ExitSix177 | 99 | 35 | 0 | 4 | 495 > 405 |
| Five177 | 104 | 84 | 0 | 5 | 520 ≤ 949 |
| FiveSix177 | 103 | 49 | 0 | 5 | 515 ≤ 564 |

The minimum surpluses over M = 0,…,23 are 429 and 49 at M = 11.
Both assignments have N = 20 and E = 22. FiveSix177 has integral
live multiplicities with four eights, ten nines and six tens, and
a single last host. Other weights remain fractional. Five177 has
three eights, twelve nines and five tens, with fractional contact
multiplicities. The latter attains equality in the sharp incidence
and excess tests.

Changing just the crossing coefficient has limited effect.
`throughNine177` verifies that Five177 satisfies
kF ≤ MB + (M + k)δ + kO for every integer 0 ≤ k ≤ 9 and all 24 thresholds.
Its surplus at k = 9 is at least 33. At M = 11 it fails by 66 for
k = 10, while FiveSix177 already fails by 49 for k = 6. These are
arithmetic tests of hypothetical coefficients. The graph proof establishes five.

[FiveDual.lean](lean/FiveDual.lean) pays both lists of crossing
prices and all earlier rates on one assignment.
[FiveObstruction177.lean](lean/FiveObstruction177.lean) proves the
full fitted-offer obstruction at (94, 35, −20), rejection of every
generated direction there and preservation of the order-178 cover.

The solver-free replay is `python3 -B live177.py`. The optional
searches reweight the five earlier host and label pools used for the
four-crossing searches. Neither replacement is an input. The Lean
obstruction is independent of the search pool.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B search_live177.py --five --reweight five.json
python3 -B search_live177.py --five-fixed six --reweight five-six.json
```

## Degree-nine extinction layers at 177

### One charge per unit of initial excess

[ComponentLayers.lean](lean/ComponentLayers.lean) lets U be any subset
of the initially active vertices that survive all deletions and are
outside the live set just before the last deletion. Write q for initial
marked degree into the active set and g for marked degree into its
survivors. Let F = Σᵤ(q − g), S = Σᵤ(q − 8), and B bound the number of
marked edges from U to the other initially active survivors. As before,
δ is the total number of missed contacts, half of slack₂. For a deleted
vertex x let eₓ denote its excess at deletion. Sum O = Σₓ(8 + eₓ − M)₊
and P = Σₓ(eₓ − 11)₊ over all deletions, including the last one.

At deletion x, let K be the members of U that cease to be live, and A
those still live immediately afterwards. Sum the following quantities
over all steps.

| Symbol | Contribution at x |
| --- | --- |
| a | Marked contacts from x to K |
| D | Marked contacts from x to A |
| I | Marked edges from K to A |
| R | Total live excess on K just before deletion |
| J | Marked edges from K to strictly later deletions |

[EarlierLoss.lean](lean/EarlierLoss.lean) tracks the sum of live excess
on the members of U still live. The drop at each step includes the
excess removed with K, plus each neighbour in K or at x lost by A.
The sum starts at S and ends at zero. Hence **R + D + I ≤ S**.

[FutureContacts.lean](lean/FutureContacts.lean) instead counts contacts
from the still-live members of U to all remaining deletions. Its drop
is exactly the contacts paid at x plus the contacts of K to future
deletions. This gives **F = a + D + J** and **J ≤ δ**. In particular,
contacts paid before the recipient's extinction are already in D.

For nonempty K, [LiveCharge.lean](lean/LiveCharge.lean) takes a minimal
witness through a member of K at the current step. All its vertices
are live then. If confined to K ∪ {x}, intrinsic excess 16 implies
that the live excess on K plus (eₓ − 11)₊ is at least five. Otherwise
`witness_five` supplies five crossings to other live vertices besides x.
The destinations can be other survivors outside U, members of A, or
future deletions. An earlier layer is already off the live set.
Consequently each edge between layers is counted only once.

Since contacts to K at a step are bounded by 8 + eₓ, summing the
layer estimates gives

    5a ≤ M(B + I + J + R + P) + 5O.

Add 5D + 5J and use 5D ≤ MD for M ≥ 5. This proves

    5F ≤ MB + (M + 5)δ + 5O + MS + MP.

[SurvivorBound.lean](lean/SurvivorBound.lean) proves this inequality
and its 2MS corollary for every integer M ≥ 5 without a cap or peak
restriction. The saving over 2MS comes from using only live crossings
and separating future missed contacts from earlier paid contacts.

### Pricing on the attached rows

[NinePrices.lean](lean/NinePrices.lean) and
[NineTrial.lean](lean/NineTrial.lean) implement two choices for U.
The first selects nonlive rows with q ≤ 9. The second chooses the
smaller of M(q − 8) − 5(q − g) and Mg separately on every nonlive
row. The former contribution includes the row in U. Live rows remain
outside and contribute M(g + link − 8 − extra). These contributions
are doubled. Each deletion adds 10(8 + e − M)₊ + 2M(e − 11)₊.
Each unit of rate reserves M + 5 from the price of slack₂.

[NineTerminal.lean](lean/NineTerminal.lean) funds arbitrary lists of
rates for both choices and M = 5 through 23 together with all earlier
prices. Only the older crossing terms in the cumulative terminal
argument still require the cap bound of 23. No new label is needed.

### The order-177 cell

[NineProfiles.lean](lean/NineProfiles.lean) checks the two exclusions
and [Nine177.lean](lean/Nine177.lean) checks three replacement profiles.
The table gives numerator units for the q ≤ 9 selection at M = 11.
Each profile has δ = P = 0.

| Profile | Denominator | F | B | S | O | 5F vs RHS with MS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Five177 | 4 | 128 | 0 | 12 | 5 | 640 > 157 |
| FiveSix177 | 4 | 115 | 7 | 6 | 5 | 575 > 168 |
| Nine177 | 6 | 215 | 60 | 37 | 3 | 1075 ≤ 1082 |
| NineSix177 | 6 | 266 | 72 | 50 | 4 | 1330 ≤ 1362 |
| NineFifths177 | 5 | 163 | 60 | 13 | 3 | 815 ≤ 818 |

The 2MS right sides for the first two rows are 289 and 234. The 3MS
right sides are 421 and 300. Both tests also exclude those profiles.
For each replacement, the minimum surplus for each selection is attained
at M = 11, respectively 7, 32 and 3. All three have N = 20 and E = 22.
Their entire boundary allowance at q ≤ 9 comes from live rows.
NineSix177 and NineFifths177 have integral live multiplicities, with
four eights, ten nines and six tens including the last vertex. The
remaining weights can be fractional.

[NineDual.lean](lean/NineDual.lean) and
[NineObstruction177.lean](lean/NineObstruction177.lean) use NineFifths177
for both incidence targets. It defeats **every funded offer** at
(94, 35, −20) in this checker, including all generated directions.
The zero-rate extension still covers order 178. The minimum denominator for this model remains open.

Run `python3 -B live177.py` for an independent exact replay from the
Lean data. The optional searches use a shortlist. The denominator-six
runs augment five earlier pools with a linear program's support. The
denominator-five run uses eleven additional rows from exploratory
denominator-six and denominator-32 runs. Only the row types are reused.
The proof of obstruction is independent of how the proposals were found.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B search_nine177.py Nine177 nine.json
python3 -B search_nine177.py NineSix177 nine-six.json
python3 -B search_nine177.py NineFifths177 nine-fifths.json
```

## Live link bounds at 177

### Count endpoints immediately before deletion

Use the same U, F, S, B and δ as in the degree-nine bound.
[InitialLink.lean](lean/InitialLink.lean) now takes a witness through
a centre y in the current live set. If x is adjacent to y, split the
witness link of y by adjacency to x. The hard link property forces
at least two distinct monochromatic edges. K₄-freeness puts both edges
outside the neighbourhood of x, giving at least three distinct live
endpoints. The witness need not contain xy.

A live vertex i of current marked degree d can supply at most d − 2
centres adjacent to x. Otherwise at most one of its live marked
neighbours lies outside those centres. Each centre that uses i needs
a second endpoint j outside the neighbourhood of x. They must all use
the same j. Applying the three-endpoint result at i with neighbour j
then gives three live marked neighbours outside those centres, a
contradiction. At the initial step and degree eight this recovers
the earlier capacity of six.

[StageBound.lean](lean/StageBound.lean) counts `a` paid centres in an
extinction layer K. Each of the |K| − a unpaid positions can supply
six endpoints plus its current excess. Each external endpoint costs
one marked edge to another live vertex besides x. Sum over the layers
and write A for the sum of `a`. With the notation of the preceding
section the result is

    9A ≤ 6|U| + B + I + J + R.

The earlier-loss bound D + I + R ≤ S and the identities F = A + D + J
and J ≤ δ now give

    9F ≤ 6|U| + B + 9D + I + R + 10J ≤ 6|U| + B + 9S + 10δ.

This proof works for every eligible U independently of the cap and
terminal peak.

### Choosing the rows

[NineTrial.lean](lean/NineTrial.lean) exposes the size, excess, lost
contacts and boundary allowance for any selector of nonlive rows.
[StagePrices.lean](lean/StagePrices.lean) includes the q ≤ 9 choice and
the minimum on each row. Including a nonlive row contributes
6 + 9(q − 8) − 9(q − g) = 9g − 66. Excluding it contributes g. The
first is smaller precisely for integer g ≤ 8. A live row contributes
g + link − 8 − extra. The checker doubles all contributions and reserves
10 units of the slack₂ price per unit of rate, with no new deletion
charge. [StageTerminal.lean](lean/StageTerminal.lean) proves the payment
and combines both rates with the earlier funded prices. The cumulative
terminal estimate retains the earlier cap bound of 23.

### The strengthened cell

[StageProfiles.lean](lean/StageProfiles.lean) and
[Stage177.lean](lean/Stage177.lean) check the following numerator
counts. Every assignment has δ = 0. Both choices agree on the three
previous assignments.

| Profile | Denominator | Choice | Size of U | F | B | S | 9F vs RHS |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: |
| Nine177 | 6 | both | 234 | 215 | 60 | 37 | 1935 > 1797 |
| NineSix177 | 6 | both | 234 | 266 | 72 | 50 | 2394 > 1926 |
| NineFifths177 | 5 | both | 195 | 163 | 60 | 13 | 1467 > 1347 |
| Stage177 | 12 | q ≤ 9 | 464 | 324 | 164 | 0 | 2916 ≤ 2948 |
| Stage177 | 12 | g ≤ 8 | 468 | 364 | 132 | 40 | 3276 ≤ 3300 |
| StageWide177 | 32 | q ≤ 9 | 1233 | 857 | 467 | 0 | 7713 ≤ 7865 |
| StageWide177 | 32 | g ≤ 8 | 1248 | 992 | 352 | 130 | 8928 ≤ 9010 |

In Stage177 the rowwise choice picks up four numerator units with
q = 18 and g = 8, leaving a surplus of 24 numerator units. Both new
profiles have 20 live vertices including the last, with four eights,
ten nines and six tens. Their live multiplicities are integral.
Theorem `stageSupply177` checks exactly which rows supply the boundary
allowance under the rowwise choice. After division by the denominator,
one eight adjacent to the last vertex supplies three units and four
adjacent tens supply two each. The remaining rows contribute zero.

[StageDual.lean](lean/StageDual.lean) pays arbitrary lists of rates
from a single assignment. [StageObstruction177.lean](lean/StageObstruction177.lean)
uses Stage177 to rule out every funded offer at (94, 35, −20), for
either incidence target. Every generated direction fails there.
Setting the new rates to zero retains the cover at 178. The arithmetic
witnesses leave the minimum denominator open.

Run `python3 -B live177.py` for the exact replay from Lean data.
The optional search combines the earlier row pools with the support
of a linear program, then solves for denominator-32 weights. The second
run repeats that search and reweights its support at denominator 12
with live multiplicities fixed. Only the proposal search uses this
shortlist. The obstruction proof covers the full checker.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B search_nine177.py StageWide177 stage-wide.json
python3 -B search_nine177.py Stage177 stage.json
```

## Integer extinction layers at 177

### Bounds before eliminating the count

[LayerCount.lean](lean/LayerCount.lean) defines L as the cardinality
of the set of deletions whose extinction layer in U is nonempty.
For any eligible U, let d count contacts paid to members of U that
stay live after that deletion. Use S, F, B, δ, O and P as in the
degree-nine bound above. The overflow O depends on M. Then

    0 ≤ d ≤ S
    5L + d ≤ B + S + δ + P
    F ≤ ML + O + d + δ.

Indeed, summing the live witness bound only for nonempty layers gives
5L ≤ B + I + J + R + P. Substituting I + R ≤ S − d and J ≤ δ proves
the first count inequality. Contacts paid into the layer at its own
extinction cost at most M per nonempty layer plus the deletion overflow.
The identity F = A + d + J proves the other inequality. These bounds
have no cap or peak restriction.

### Conditional prices for q = 8

[SplitTrial.lean](lean/SplitTrial.lean) identifies the exact same U
on both branches. It consists of the initially degree-eight active
survivors outside the final live set. S = d = 0. With the usual
doubling, [SplitPrices.lean](lean/SplitPrices.lean) uses the following
price per unit of rate.

| Branch | Survivor sum | Deletion sum | Share of slack₂ | Target |
| --- | ---: | ---: | ---: | ---: |
| L ≤ 2 | −2F | 2O | 1 | −4M |
| L ≥ 3 | 2B | 2P | 1 | 30 |

At M = 11 the first target is −44. The choice of branch precedes
pricing. A cell can use its earlier scalar certificate or supply two
independent offers. [SplitTerminal.lean](lean/SplitTerminal.lean)
selects the offer for the actual count and proves the conditional
terminal estimate. The combined estimate retains the cap bound of 23
for the older crossing prices.

### Separate obstructions at (94, 35, −20)

[SplitProfiles.lean](lean/SplitProfiles.lean) checks the two exclusions.
[Split177.lean](lean/Split177.lean) supplies three replacements. The
comparisons below use numerator units at M = 11, with denominator D.
The left branch requires F ≤ 22D + O + δ and the right branch requires
B + P + δ ≥ 15D. Every row has P = 0.

| Profile | D | Size of U | δ | O | L ≤ 2 | L ≥ 3 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Stage177 | 12 | 464 | 0 | 3 | 324 > 267 | 164 < 180 |
| StageWide177 | 32 | 1233 | 0 | 12 | 857 > 716 | 467 < 480 |
| Split177 | 20 | 689 | 2 | 3 | 445 ≤ 445 | 819 ≥ 300 |
| SplitWide177 | 32 | 1095 | 0 | 3 | 701 ≤ 707 | 1359 ≥ 480 |
| SplitFive177 | 24 | 818 | 0 | 3 | 526 ≤ 531 | 1034 ≥ 360 |

Each replacement satisfies every earlier test, including the sharp
incidence option. Split177 and SplitWide177 have integral live counts
with four eights, ten nines and six tens. SplitFive177 has three eights,
twelve nines and five tens with some fractional live labels. All three
have 20 live vertices and excess 22.

Theorem `integerCounts177` checks both inequalities on Split177 with
L fixed at 2 and again at 3. Each count works for every natural M.
For M = 0 through 23 the proof checks the exact balances. For M ≥ 24
the bound already holds with all overflow credit discarded.
[SplitDual.lean](lean/SplitDual.lean) handles arbitrary finite lists
of funded rates. [SplitObstruction177.lean](lean/SplitObstruction177.lean)
proves `splitFew177` and `splitMany177` separately and retains the
order-178 cover. The obstruction uses a single assignment throughout.
The minimum denominator for this model remains open.

### A separate test retaining the delayed contacts

[Delayed177.lean](lean/Delayed177.lean) uses the same graph lemma on a
different set U, the nonlive survivors with g ≤ 8. Here d need not be
zero. For a given integer L the same d must satisfy

    max(0, F − 11LD − O − δ) ≤ d ≤ min(S, B + S + δ + P − 5LD).

| Profile | F | B | S | δ | O | P | Largest possible L from the crossing bound |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Split177 | 645 | 180 | 109 | 2 | 3 | 0 | 2 |
| SplitWide177 | 1036 | 288 | 182 | 0 | 3 | 0 | 2 |
| SplitFive177 | 797 | 208 | 153 | 0 | 3 | 0 | 3 |

The first two rows cannot supply enough paid contacts even at L = 2
and d = S. For SplitFive177, L ≤ 2 also fails. At L = 3 the contact
bound needs d ≥ 2 while the crossing bound permits d ≤ 1. The theorem
`delayedRejects177` rules out these three assignments. This additional
test is outside the q = 8 split checker. The following section treats
its effect on the cell using both sets.

Run `python3 -B live177.py` to replay all the counts directly from the
Lean rows. The optional searches below impose both branch tests
simultaneously. SplitWide177 uses an earlier row pool augmented with
the support of a linear program. Split177 repeats that search and
preserves the live multiplicities while reweighting at denominator
20. SplitFive177 leaves the live histogram free. The search pool does
not restrict either universal obstruction.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B search_nine177.py SplitWide177 split-wide.json
python3 -B search_nine177.py Split177 split.json
python3 -B search_nine177.py SplitFive177 split-five.json
```

## Using the general interface

[PairedModel.lean](lean/PairedModel.lean) and
[PairedGenerator.lean](lean/PairedGenerator.lean) use the cap and order
of the supplied model throughout. For each k the generator computes the
largest residual over all lines and degrees 0 through C. For each host
it takes the least cost of those lines. For each selected row it checks
all labels e and B, keeping score ties in both groups.
[PairedTerminal.lean](lean/PairedTerminal.lean) proves the terminal
inequality using the model's child floor at the remaining order.

The [bridge](lean/PairedBridge.lean) proves the existing cap-20 model
is an instance by definitional equality. For the packed 178 certificate
it adds 4f back to each active bound. There are s active rows, so the
total and the target both increase by 4sf. The terminal prices agree
because 179 − 1 − (k + 1) = 178 − 1 − k. Thus the original fit and
the translated fit are equivalent whenever k + 1 ≤ s.

[TrialInterface.lean](lean/TrialInterface.lean) defines `Trial`, indexed
by the graph order. `Trial.route` takes a parameterised price model, the
order and excess floors for witnesses, and a proof that the original graph
is not colourable. It extracts the ledger from the adaptive walk.
`Trial.ready` derives the integer trial conditions from the actual series
and its terminal colouring. The proof of the degree bound applies the
terminal load identity to a singleton.

`Trial.Solves` permits a checker to inspect the complete trial as well as
the support size, deletion count and peak. `Trial.reduce` gives the proof
consuming the checker the same series and terminal colouring. The current
[order-179 application](lean/Gate179.lean) uses a uniform fitted bid per
cell. A more selective checker can use the per-vertex labels and degree
pairs, provided its proof discharges that same interface.

For a K₄-free graph, `Trial.reduceSeven` supplies both the original
`Trial.Ready` hypotheses and `t.seven.Fits` on the same trial.
`Trial.seven_marked_record` gives the pointwise graph conclusion when
the marked slack is zero.

## Coupled integer counts at 177

### Eliminating one delayed mass for all thresholds

For fixed L and nonnegative S, [projection_iff](lean/LayerProjection.lean)
proves the equivalence of the original ledger with

    5L ≤ B + S + δ + P
    F ≤ ML + O(M) + S + δ
    F ≤ (M−5)L + O(M) + B + S + P + 2δ.

The last two inequalities hold for every natural M. In the reverse
direction choose d = min(S, B + S + δ + P − 5L). This single d works
for every M. On weighted rows multiply L by the denominator before
the calculation. The checker doubles the inequalities and uses the
original marked slack 2δ.

Use two subsets of the initially active survivors outside the last
live set. Set Q selects q = 8 and set G selects g ≤ 8. Here q is the
initial marked degree into the support and g the remaining degree into
surviving support. [LayerTrial](lean/LayerTrial.lean) uses g ≤ q to
prove Q ⊆ G on the same graph record. Every nonempty Q layer is also a
nonempty G layer at that deletion, so i = L(Q) and j = L(G) satisfy
0 ≤ i ≤ j ≤ k+1. The two sets may have different delayed masses.

[LayerPrices](lean/LayerPrices.lean) allows finite lists of fees with
independent nonnegative integer rates. Each fee selects one set and
one test. The table uses L for that set's count, B for the existing
rowwise upper bound on its marked boundary, and sums over survivors
or deletions as appropriate.

| Test | Survivor sum | Deletion sum | Share of slack₂ | Target |
| --- | ---: | ---: | ---: | ---: |
| Crossings | 2(B+S) | 2P | 1 | 10L |
| Contacts | 2(S−F) | 2O(M) | 1 | −2ML |
| Combined | 2(B+S−F) | 2(O(M)+P) | 2 | (10−2M)L |

The combined target uses signed subtraction, including for M below
five. [LayerTerminal](lean/LayerTerminal.lean) selects the offer for
the actual pair. The graph ledger is independent of cap and peak.
The complete estimate retains the earlier cap restriction C ≤ 23.
The executable check tries scalar prices before enumerating the pairs.
[LayerDual](lean/LayerDual.lean) proves simultaneous payment for
arbitrary funded lists.

### The residual cell (94, 35, −20)

[The three previous assignments](lean/LayerDiagnostics177.lean)
fail for every pair already at M = 11. On SplitFive177 at j = 3 the
first two tests have nonnegative balances, while the combined test
gives −866 against −864.

[Three smaller examples](lean/Layers177.lean) pass every earlier
constraint including sharp incidence and have integral live labels.
These are numerator counts at M = 11. P vanishes in every example.

| Profile | D | (i,j) | F(Q) | B(Q) | F(G) | B(G) | S(G) | δ | O | Allowed d(G) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Layers177 | 10 | (3,3) | 264 | 202 | 288 | 154 | 24 | 0 | 3 | 0–24 |
| Nested177 | 12 | (3,4) | 317 | 283 | 343 | 219 | 26 | 0 | 3 | 0–5 |
| Delay177 | 64 | (2,2) | 1412 | 700 | 1432 | 684 | 20 | 3 | 3 | 18–20 |

In particular, setting d to zero would lose the last assignment.
Theorem `delayRequired177` proves the displayed interval and that
j must equal two. The denominator-10 live histogram is three eights,
twelve nines and five tens. No minimality of the denominator is claimed.

[LayerBands177](lean/LayerBands177.lean) supplies three further
assignments, one per interval [0,18], [1,25], [2,32]. An assignment
works whenever both i and j are in its interval and i ≤ j. Each
[finite certificate](lean/LayerProfiles.lean) checks the largest
target of each test on that interval. At M ≥ 22, both contact targets
are nonincreasing for a fixed count and even discarding the deletion
credits at 22 suffices. Thus each pair uses one assignment at every
threshold, including when the interval contains many other counts.

[LayerObstruction177](lean/LayerObstruction177.lean) proves that the
enumeration is duplicate-free and that these intervals witness 540 of
703 pairs, exactly the region j ≤ min(32, 18 + 7i). Every funded offer
fails on each of these pairs, even with independent prices across the
branches. The theorem `layersCell177` uses only the denominator-10
assignment. `layersCovered178` preserves the original scalar route.

### Full-domain arithmetic replay

[search_exact177.py](search_exact177.py) checks all 703 pairs. It
retains the sharp weighted profile model, including the convention
that an idle row repeats its degree on both sides. The positive replay
reads the Lean rows directly and checks parity, both comparison sums,
a maximum-score first deletion, and every earlier cut. It recovers
the feasible interval for d separately on Q and G, and compares it
with the three projected tests at each count. At cap 21 every deletion
has 8+e ≤ 21, so the overflow is zero from M = 21 onwards.

For negative tests the program drops first-step presence, parity and
separate side comparisons, retaining their total comparison credit.
For a fixed active row and sum of terminal degrees it maximises this
credit over every ordered pair in [0,21]² with that sum. All other
active tests in this relaxation depend on the pair through its sum.
The resulting domain contains 135,744 labelled survivor columns,
23,387 pre-deletions, 5,253 last deletions and 82,995 idle columns.

The [three sparse integer multipliers](layer_cuts177.json) index
the rows of `exact_matrix`. The first 90 rows are the two sets of
45 tests, each starting with crossings and followed by contact and
combined rows for M = 0 through 21. The remaining rows come from
the earlier live model. The replay checks multiplier signs, bounds
the integer dot products against overflow, and computes a maximum
in each of the four groups. The sum of these maxima weighted by
58, 35, 1 and 83 falls strictly below the combined target on 163
pairs. No solver status enters this calculation. This exclusion is
a Python integer check for the sharp profile model. It supplies no
Lean claim of graph coverage on those pairs.

### A separate size test

[LayerSize](lean/LayerSize.lean) proves L(U) ≤ |U|, L(U) = 0 iff
U is empty, and j − i ≤ |G| − |Q|. Each additional nonempty layer
needs at least one vertex in G outside Q. These conditions are
outside the projected checker. In the three interval assignments
the two sets have equal positive mass, forcing i = j > 0 under
the extra test. In Nested177 at (3,4) the extra numerator mass is
457 − 449 = 8, below the required 12. The same test accepts
Layers177 at (3,3) and Delay177 at (2,2). [LayerDiagnostics177](lean/LayerDiagnostics177.lean)
verifies these statements. The 540-pair count pertains to the
projection alone.

### Reproduction

From Cap21Research, run the solver-free replay with NumPy. The
optional reconstruction commands also use SciPy 1.17.0 and SymPy
1.14.0. Supply a fresh output path.

```sh
python3 -B search_exact177.py
OPENBLAS_NUM_THREADS=1 python3 -B search_exact177.py --regenerate new-cuts.json
cmp layer_cuts177.json new-cuts.json
OPENBLAS_NUM_THREADS=1 python3 -B search_exact177.py --small
```

The first search uses the previous assignments only to initialise
column generation. It prices against the full domain and reconstructs
the rational basis of each interval assignment exactly. The optional
small integer search reweights a shortlist with fixed first score six.
Both searches check the resulting rows against the archived data.
Solver versions and time limits can affect proposal reproducibility.

## Shared extinction layers at 177

### The trigger and its layer

Let Q and G be the two selections above. If i = j then the two sets of
deletions with nonempty layers coincide by inclusion and cardinality.
Every intermediate selection Q ⊆ W ⊆ G has precisely those triggers.
[SharedLayers](lean/SharedLayers.lean) proves equality of the filtered
sets themselves. [SharedTrial.intermediate](lean/SharedTrial.lean)
gives all three earlier tests and the new inequality simultaneously at
that one count for each W.

The new local fact is an eight-edge lower bound across **any** cut
meeting both sides of a K₄-free minimal witness. Suppose there are at
most seven crossings. A side containing only one witness vertex already
gives eight by minimum degree. Otherwise remove any vertex and apply
[witness_five](lean/FiveExits.lean). At least five edges still cross, so
each vertex has crossing degree at most two. Each crossing lies in two
triangles, giving two distinct further crossing edges incident to its
ends. Thus both ends have crossing degree two. Removing a positive
endpoint now shows there were at least seven crossings. Summing on
one side gives an even total. [EightCut](lean/EightCut.lean) proves
the contradiction without a new census.

For a nonempty layer K and its trigger x let a count contacts from x to
K, c count contacts from K to the other live vertices excluding x, and
Rₖ sum the remaining live excess in K. The cut with **K ∪ {x}** on one
side has c + 8 + eₓ − a crossings. A witness through K just before this
deletion either crosses that cut or lies inside K ∪ {x}. In the latter
case the intrinsic excess floor gives Rₖ + eₓ ≥ 16. Both cases give

    8 + a ≤ c + 8 + eₓ + Rₖ + max(0,eₓ−8).

Summing this bound uses the same earlier-loss ledger as the five-edge
test. Write A for paid contacts at extinction, d for delayed contacts,
I for later-layer crossings, J for future-deletion crossings and R for
the sum of Rₖ. Then F = A + d + J, d + I + R ≤ S and J ≤ δ.
For L layers let P₈ = Σ_deleted max(0,e−8) and
O(M) = Σ_deleted max(0,8+e−M). Bounding the trigger degrees by
ML + O(M) gives

    F ≤ (M−8)L + O(M) + B + S + P₈ + 2δ.

This holds for any selection, including either endpoint on unequal
branches. The old five-edge bound remains available. The new test
charges twice B + S − F on the survivor rows, twice O(M) + P₈ on
the deletions, and two units of the slack₂ price. Its signed target
is (16−2M)L. The crossing bound with the trigger excluded still uses
P₁₁. For this latter test we also choose each intermediate row to pay
the smaller of q−8 and g, with target 10i in doubled units. Its count
is at least i on every branch. On the diagonal the intermediate
count is exactly i. The contact and combined survivor expressions
are already minimised on G because g ≤ 8 on the optional rows.

[SharedPrices](lean/SharedPrices.lean) also prices the two mass lower
bounds, the zero-count implications and the size difference. All
the previous fees, selector counts, host fits and the scalar shortcut
are retained. [SharedTerminal](lean/SharedTerminal.lean) integrates
the graph payments with the earlier cap assumption C ≤ 23. The new
trigger argument itself uses neither the cap nor the peak.

### The residual cell and its 703 count pairs

At M = 11 use G and the original numerator units. Both P₈ values are
zero. The former crossing test forces j ≤ 3 for Layers177 and j ≤ 2
for Delay177. The allowances below use those maximum counts.

| Assignment | Denominator | F | 3jD | O | B | S | 2δ | Allowance | Shortfall |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Layers177 | 10 | 288 | 90 | 3 | 154 | 24 | 0 | 271 | 17 |
| Delay177 | 64 | 1432 | 384 | 3 | 684 | 20 | 6 | 1097 | 335 |

[SharedDiagnostics177](lean/SharedDiagnostics177.lean) rejects both
assignments for every pair, even allowing either sharpness setting.
The [Nested177 rows](lean/Layers177.lean) fail the size difference at
(3,4) but pass every test at **(3,3) and (4,4)** without reweighting.
Their denominator is 12, with whole live labels and one last vertex.
This alone proves [sharedCell177](lean/SharedObstruction177.lean).
Arbitrary lists of scalar and branch prices fail at (94,35,−20).

For the wider result [SharedCorners177](lean/SharedCorners177.lean)
checks eight assignments, using BandOne177 at (1,1) and seven new
rational profiles. Their count pairs trace the polygon

    (1,1), (1,16), (2,18), (3,19), (13,24), (20,27), (23,28), (28,28).

[SharedDual](lean/SharedDual.lean) proves payment for any funded prices.
On strictly positive counts all zero-count fees vanish. Only the
affine target depends on the pair. [SharedHull](lean/SharedHull.lean)
moves any successful fit to a vertex with at least as large a target
while preserving all its other bounds. Consequently Lean rules out
every offer on **289** integer pairs, including (i,i) for 1 ≤ i ≤ 28.

[search_shared177.py](search_shared177.py) independently constructs
integer-scaled mixtures of the vertices and checks every one of those
289 assignments. It uses the same full domain of 247,379 columns as
the earlier count search. [Ten integer multipliers](shared_cuts177.json)
exclude the remaining **414** pairs from the sharp profile model.
Rows 0–89 use the previous projection. Rows 90–133 price the new
trigger test at M = 0 through 21 for Q then G. Row 134 uses the
intermediate selection and rows 135–139 implement the size conditions.
The remaining rows are the previous live model. The program checks
multiplier signs and bounds every dot product before integer evaluation.
The 414 exclusions are an arithmetic replay only. No graph coverage
claim at 177 follows from these exclusions.

Run the first command for the independent replay. The optional
regeneration uses SciPy and SymPy, checks the seven new profiles and
writes the multipliers to a fresh path.

```sh
python3 -B search_shared177.py
OPENBLAS_NUM_THREADS=1 python3 -B search_shared177.py --regenerate new-shared.json
cmp shared_cuts177.json new-shared.json
```

## Support counts and the outside cut at 177

### Keep the trigger outside the layer

Let K be the selected survivors that cease to be live when x is
deleted. A witness through any vertex of K, supported in the current
live set, must contain x. Otherwise that witness remains after the
deletion. [OuterCut](lean/OuterCut.lean) applies `witness_eight` to
K and its complement, with x on the second side. This works at every
cap and peak.

Write A for paid contacts to the triggers, B for the remaining
boundary, I for crossings to later layers and J for crossings to
future deletions. Let d count the earlier paid contacts to vertices
that remain live, and let R sum their remaining excess at extinction
over all selected survivors. For L nonempty layers, initial excess S
and total lost contacts F, the earlier ledger gives

    8L ≤ A + B + I + J
    F = A + d + J
    d + I + R ≤ S.

Thus J cancels and `outer_ledger` gives

    8L + 2d + R ≤ F + B + S.

The outside fee uses just 8L ≤ F + B + S. It requires no overflow
or missed-contact credit. Dropping R and combining the result with
F ≤ ML + O(M) + d + δ gives the additional fee

    F ≤ (2M − 8)L + 2O(M) + B + S + 2δ.

Here O(M) sums max(0,8+e−M) over deletions, and 2δ is the original
slack₂. Each use of the second fee reserves one unit of its price.
For M ≥ 21 the overflow vanishes at this cell. Lean validates M from
0 to 21 and proves the tail from a lower bound at 22.

The two counted selections Q and G consist of nonlive initially
active survivors with q = 8 and g ≤ 8 respectively. The outside fee
can enlarge either one without decreasing its layer count. An optional
nonlive row contributes g outside or 2q−g−8 inside. Including it
exactly when g > q−4 minimises the charge. [ForkTrial](lean/ForkTrial.lean)
proves both versions and the delayed-contact fee on the same trial.
The [terminal estimate](lean/ForkTerminal.lean) retains the earlier
cap and peak hypotheses for the older fees.

### Two integer supports

Let H count G ∖ Q and Z count deletion roots with e ≥ 12, including
the last deletion. An actual trial chooses one of the four branches
according to whether each count is zero or positive. On a profile of
denominator D each numerator must be zero or at least D. At zero a
negative indicator with target zero removes the forbidden rows from
profile feasibility. The positive branch pays for a lower target of
one. [ForkPrices](lean/ForkPrices.lean) admits arbitrary nonnegative
rates and preserves the scalar and shared checker shortcuts.

[ForkDiagnostics177](lean/ForkDiagnostics177.lean) verifies that
Nested177 has H = 8/12 and Z = 0. Each old polygon corner has
0 < 2Z = P₁₁ < 1 in unscaled units. Thus none of these assignments
can use any support branch, regardless of the layer counts.
Independently, at their named pairs the plain and enlarged outside
fees each leave only the old (1,1) corner.

In the sharp profile search the first deletion attains the maximum
initial score. When Z = 0 its excess is at most 11. Since m+b ≤ 21
and q ≤ m, the score 3(q−8)+2b−26 at this first row is at most
q−8 ≤ 11. The lemma `initial_ceiling` justifies using 37 as the
unshifted ceiling on every initial active row of such a profile.
This uses the existing first-step requirement. The full search
does not fix the maximizing row or require that the ceiling is attained.

### The residual cell (94, 35, −20)

[Fringe177 and BareFork177](lean/ForkSmall177.lean) have integral live
label weights and a single last vertex. They were found by reweighting
a shortlist with the live labels of Nested177 fixed. The following
table lists every pair surviving the arithmetic tests on each fixed
assignment. Lean checks every listed acceptance of a profile.

| Assignment | D | H | Z | Count pairs |
| --- | ---: | ---: | ---: | --- |
| Fringe177 | 16 | 1 | 0 | (3,4), (4,4) |
| BareFork177 | 64 | 0 | 0 | (3,3), (4,4), (5,5) |

Both assignments put exactly one numerator unit on deletions with
e ≥ 4. Each uses a fractional first deletion. Their support totals
are integral, but the host rows need not be. They are arithmetic
obstructions to the price checker.

The [dual proof](lean/ForkDual.lean) handles arbitrary price lists,
both sharpness choices and all natural thresholds. In each fixed
support branch with positive counts, the combined target is affine
in the two counts. [ForkHull](lean/ForkHull.lean) moves a putative
fit to a vertex of that branch while keeping every column bound.
The vertex assignments are kernel-checked in four files.

| H | Z | Vertices | Support tests alone | With outside and delayed fees |
| --- | --- | --- | ---: | ---: |
| 0 | 0 | [ (1,1), (14,14) ](lean/Fork00_177.lean) | 27 | 14 |
| 0 | ≥ 1 | [ (1,1), (11,11) ](lean/Fork01_177.lean) | 21 | 11 |
| ≥ 1 | 0 | [ (1,1), (14,14), (14,15), (7,15), (2,14), (1,12) ](lean/Fork10_177.lean) | 235 | 111 |
| ≥ 1 | ≥ 1 | [ (1,1), (11,11), (11,12), (9,12), (3,11), (1,10) ](lean/Fork11_177.lean) | 126 | 67 |
| **Distinct pairs** | | | **236** | **111** |

[ForkObstruction177](lean/ForkObstruction177.lean) proves that all
203 final branches obstruct every funded fit. The single Fringe177
assignment at (3,4) suffices for `forkCell177`, `forkCheck177` and
`forkNotCovered177`. The last of these concerns the extended checker.

### Full-domain replay

[search_fork177.py](search_fork177.py) reuses the 414 exclusions and
tests all four choices on the remaining 289 count pairs. It checks
247,379 columns with the previous degree-pair reduction. The first
pass adds the H, Z and ceiling rows. The second inserts the plain and
enlarged outside rows and 22 delayed rows per selector immediately
before those three rows. The [archive](fork_cuts177.json) contains
14 multiplier lists for the first pass and 23 for the second. Integer
replay checks all signs, overflow bounds and strict gaps across the
full domain. It independently reconstructs and checks each positive
assignment by integer scaling within its own branch. This restores
the separate side checks, parity and first-step presence.

The two passes leave 409 and 203 of the 1,156 branches respectively.
The second excludes 953 branches, removing 178 more count pairs
entirely. The 592 excluded pairs concern the sharp profile model.
These exclusions use separate exact arithmetic and do not certify
coverage in Lean.

The default replay reads the small witnesses and the final vertices
from Lean. Optional regeneration uses SciPy and SymPy, reproduces
the two searches and compares the final vertex weights to Lean.

```sh
python3 -B search_fork177.py
OPENBLAS_NUM_THREADS=1 python3 -B search_fork177.py --regenerate new-forks.json
cmp fork_cuts177.json new-forks.json
```

## First deletion at 177

### What the new test requires

At (94, 35, −20) both small assignments from the previous stage
have exactly one numerator unit at the maximizing preliminary state.
Its host (m,b,a,q) is (14,7,2,14), with e = 6, B = 7 and shifted
initial score 6. [The kernel checks](lean/FirstDiagnostics177.lean)
that neither assignment has any maximizer of mass one. Fringe177
has 1/16 and BareFork177 has 1/64. Of the 16 earlier polygon
vertices only the four at (1,1) pass this test.

For a positive preliminary count, [firstUnit](lean/FirstProfiles.lean)
chooses one active host x. Every active row has initial score at most
3(qₓ−8)+2bₓ−26. At least D numerator units have to be preliminary
copies of x with e = qₓ−8 and B = bₓ. Repeated identical records add.
Two different hosts tied for first cannot pool their weights. One unit
is then assigned to the first deletion. Subsequent deletions may use
the same type. The test leaves other host weights rational.

[The graph selection proof](lean/FirstTrial.lean) uses Trial.Ready.first.
It erases the chosen vertex once from the preliminary sum, so a price
credit for the exact first state is paid once even when there are ties.
[FirstTerminal](lean/FirstTerminal.lean) specializes this argument to a
graph series and reuses the previous terminal and funding bounds.
[FirstPrices](lean/FirstPrices.lean) lets a bid depend on the entire
first host, both layer counts and both support flags. When k = 0 it uses
the previous checker. The [generator](lean/FirstGenerator.lean) bounds
all subsequent columns under the initial ceiling, retains every
permitted integer B and credits the difference between the general
preliminary maximum and the value at the first state.

### Results for all 203 branches

Here H counts nonlive broad-only survivors and Z counts deletions
with excess at least 12. A flag of 1 means at least one whole unit.
The coordinates i and j count light and broad extinction layers.

| H flag | Z flag | Previous | Retained | Excluded | Further vertices beyond (1,1) and (10,10) |
| ---: | ---: | ---: | ---: | ---: | --- |
| 0 | 0 | 14 | 10 | 4 | [diagonal](lean/First00_177.lean) |
| 0 | 1 | 11 | 10 | 1 | [diagonal](lean/First01_177.lean) |
| 1 | 0 | 111 | 51 | 60 | [(4,10), (2,9), (1,8)](lean/First10_177.lean) |
| 1 | 1 | 67 | 52 | 15 | [(4,10), (1,9)](lean/First11_177.lean) |
| Total | | 203 | 123 | 80 | |

The union has **52 distinct count pairs**. The first host is
(18,3,0,18) with score 10 throughout each Z = 0 polygon, and
(21,0,0,21) with score 13 throughout each Z ≥ 1 polygon. These
choices suffice to construct replacements. The exclusion tests
allow all first hosts.

[FirstDual](lean/FirstDual.lean) proves weak duality with the full
first mass. [FirstHull](lean/FirstHull.lean) uses the affine dependence
of the target on the two counts within a fixed support fork. A fitted
price at an interior point would fit at some vertex with exactly the
same first host. Thus the 13 checked sharp and non-sharp assignments
[rule out every funded fit](lean/FirstObstruction177.lean) on the
123 indicated branches at their displayed first hosts. In particular
`firstCell177`, `firstCheck177` and `firstNotCovered177` are unconditional
Lean theorems. The earlier proof at 178 gives `firstCovered178`.

### Smaller replacements

[FirstSmall177](lean/FirstSmall177.lean) checks three more examples.
Each has exactly one copy of (18,3,0,18) at its initial deletion
state, one last vertex and no high deletion. The first two examples
have some fractional live labels. FirstLive177 has whole live labels,
19 live survivors and 22 units of survivor excess. Its broad-only
survivor count is 65/64, allowed by the H ≥ 1 test. These are weighted
profiles. They do not supply graphs or establish minimum denominators.

| Profile | Denominator | H | Lean-checked pair |
| --- | ---: | ---: | --- |
| FirstBare177 | 16 | 0 | (3,3) |
| FirstFringe177 | 8 | 11/8 | (3,4) |
| FirstLive177 | 64 | 65/64 | (3,4) |

Replaying every pair on the fixed data also accepts (2,2) on
FirstBare177 and (2,2), (2,3), (3,3), (4,4) on the other two.
The regression theorem `firstTie177` checks a tie between two different
hosts, and the case of two identical half-copies.

### Full-domain replay and verification boundary

[The replay](search_first177.py) reads all 13 Lean assignments and
constructs every retained point by integer combinations within a single
polygon. It rechecks the original arithmetic on both terminal sides,
parity, both supports, all layer tests and one common whole first state.

For exclusions it uses the full sharp domain from search_exact177.py.
The 247,379 compressed columns split into 135,744 surviving, 23,387
preliminary, 5,253 last and 82,995 inactive states. For a fixed
surviving degree sum the aggregate comparison credit is maximized
over every ordered split. The sharp profile model uses a repeated
degree on an inactive host. The separate terminal sides and parity
can be relaxed for an upper bound. In particular these exclusions do
not assert that a fitted bid exists on any excluded branch.

There are 2,267 possible first types in 34 score classes from −20 to 13.
At Z = 0 scores 12 and 13 force a forbidden high deletion. For each
of the [nine integer prices](first_cuts177.json) and each score z,
maximize the exact first value among all first types at z. Use the
three other active maxima at initial scores ≤ z and the unrestricted
inactive maximum. The resulting bound per denominator unit is

    first + 58 stay + 34 pre + last + 83 idle.

The nine multipliers are lists of matrix row indices and integer
coefficients. Equality rows can use either sign. The replay checks
the signs, bounds all matrix products before using int64 and uses
Python integers for the final sums. It checks that each price target
is affine on the entire count grid. On each rejected branch at every
eligible score at least one target exceeds the bound. The minimum of
the best gaps is 8,386,285 in the archived integer scales.

[FirstProjection](lean/FirstProjection.lean) proves the first-score
range and the aggregation rule. [FirstScreen177](lean/FirstScreen177.lean)
checks the 203 decisions from the [34 × 9 table](lean/FirstBounds177.lean)
in the kernel. The theorem `restrict177` takes the individual price
bounds as hypotheses. The external integer replay computes the column
maxima and compares the entire table byte for byte. Hence the 80
sharp-profile exclusions rely on that replay. The universal price
obstruction and the two small-profile rejections have no such dependency.

Run the first command for the solver-free check. The optional regeneration
uses SciPy to propose bases and prices, reconstructs exact weights with
SymPy and checks all 13 vertices against their Lean source. Use a fresh
output path.

```sh
python3 -B search_first177.py
OPENBLAS_NUM_THREADS=1 python3 -B search_first177.py --regenerate new-first.json
cmp first_cuts177.json new-first.json
```

The optional small searches use a shortlist of earlier rows and
the new vertices. The first two use SciPy HiGHS, and the integral
live labels use OR-Tools CP-SAT 9.15.6755. The solver-free replay
checks the archived examples without the shortlist. Proposal
choices and runtimes can depend on solver versions.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B search_first177.py --small --integral-live
```

## Integral broad-only counts at 177

Fix the cell (94, 35, −20). Among the initially active survivors that
are no longer live, let H count those selected by g ≤ 8 and omitted
by q = 8. The flags for H and the number Z of high deletions retain
their earlier meanings. Each [jointFringe](lean/FringeProfiles.lean)
assignment satisfies `jointFirst` and also has broad-only numerator
exactly D·H for a single natural number H and its own denominator D.

### A two-unit repair of FirstLive177

[Lean rejects](lean/FringeDiagnostics177.lean) FirstLive177 at 65/64
and FirstFringe177 at 11/8 for every integer H. FirstBare177 still
passes at H = 0 on (3,3).

[Swap177](lean/FringeRepair177.lean) reuses FirstLive177Hosts unchanged.
Exchange the left degrees on one numerator unit from each of two
nonlive rows, both with zero bare loss.

| Host (m,b,a,q) | Old pair | New pair | Change in g | Change in broad-only numerator |
| --- | --- | --- | --- | ---: |
| (8,13,2,8) | (17,17) | (16,17) | 8 → 7 | 0 |
| (9,12,2,9) | (16,16) | (17,16) | 8 → 9 | −1 |

The first unit remains in both selections. The second leaves the broad
selection, taking H to 64/64. The terminal degree histogram on each
side is unchanged. All live entries are identical, preserving the 19
whole live survivors and their excess 22. The first and last deletion
states are unchanged as well. Lean checks the repaired assignment on
(2,2), (2,3), (3,3), (3,4) and (4,4) in both modes. Thus even retaining
those histograms and whole live labels permits an obstruction.

### Minimum over the full host domain

Let i and j count light and broad layers and let u be the H flag
(0 or 1). The shared difference inequality requires the broad mass
minus the light mass to be at least j − i. On each row, the broad
indicator minus the light indicator is at most the broad-only
indicator. This holds even for labels for which the selections are
not nested. Summing and using D > 0 proves **H ≥ max(u, j − i)**.
[The lower bound](lean/FringeDual.lean) allows arbitrary host weights
and any first deletion permitted by the profile.

[FringeObstruction177](lean/FringeObstruction177.lean) proves equality
is attainable on every branch of the previous first-deletion region.
The theorem `fringeMinimum177` is an `IsLeast` statement in each of the
sharp and non-sharp models. There are 52 distinct pairs. The four
(H flag, Z flag) cases 00, 01, 10 and 11 retain 10, 10, 51 and 52
branches respectively.

| Minimum H | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Branches | 20 | 38 | 16 | 14 | 12 | 10 | 8 | 4 | 1 | 123 |

The 33 assignments use the same two first hosts as before, chosen
by the Z flag. Each block fixes one H and one assignment. Lean
checks the profile at each listed pair by kernel reduction and
compares the union of the blocks with the previous region over all
703 pairs and all four flag choices. No interpolation is used.
Attaining the universal lower bound settles the minimum without
searching larger H or ruling out other possible first hosts.

### Checker and scope

[FringeTrial](lean/FringeTrial.lean) takes H from the graph trial
that supplies the first host and layer counts. It proves H ≤ s − (k+1),
so the [generator](lean/FringeGenerator.lean) can enumerate compatible
integers up to 58 here. With k = 0 the previous checker applies.
The [signed price](lean/FringePrices.lean) adds a rate times the
broad-only indicator to each attached row and the rate times H to
the target. The two terms cancel after summation for either sign.
Rate zero recovers the earlier fits.

For each surviving branch at its minimum H and displayed first host,
`fringeObstruction177` rules out every funded fit, including ones chosen
after seeing both H and the full first host. The repair alone suffices
for `fringeCell177`, `fringeCheck177` and `fringeNotCovered177`.
These Lean results are independent of the external column bounds
used to exclude 80 other branches in the earlier screen. The weights
can still be fractional. The profiles do not establish graph
realizability. Coverage at 178 is preserved by `fringeCovered178`.

### Reproduction

The default [integer replay](search_fringe177.py) checks the swap,
row membership, constraints, minimum and branch inventory directly
from the Lean data. It is part of `verify.py --arithmetic-only`.
Optional regeneration uses SciPy to propose full-domain bases,
reconstructs exact weights with SymPy and compares the eleven
generated Lean files byte for byte. The search groups pairs sharing
one H and splits a group if no improving column is found. A stalled
proposal gives no exclusion. Use a fresh directory for the second command.

```sh
python3 -B search_fringe177.py
OPENBLAS_NUM_THREADS=1 python3 -B search_fringe177.py --regenerate new-fringe
```

## Integral degree-eight counts at 177

### Two disjoint counts on one assignment

Fix (s, k, m) = (94, 35, −20). Among the 58 initially active survivors,
let A count the nonlive rows with q = 8. Let H count the nonlive rows
with g ≤ 8 and q ≠ 8. The support flags record whether H is positive
and whether at least one deletion has excess ≥ 12 (Z positive).

[EightTrial](lean/EightTrial.lean) takes A and H from the same graph
trial as the first host, labels and layer counts. With i light layers,
i ≤ A, i = 0 iff A = 0, and A + H ≤ s − (k+1). The last inequality
uses disjointness of the row indicators. [EightGenerator](lean/EightGenerator.lean)
enumerates these integer choices after the previous checker has failed.
It retains the earlier test for k = 0. [EightPrices](lean/EightPrices.lean)
adds an independent signed rate on A to the earlier rate on H.
The graph summation and [profile dual](lean/EightDual.lean) both cancel
each rate against its exact count. A zero rate lifts the earlier fits.

### What happens to Swap177

In units of 1/64, the two numerators in Swap177 are 2365 and 64.
[swap_rejects](lean/EightDiagnostics177.lean) excludes this assignment
for any integers A and H, on every branch in either mode.

[Whole177](lean/EightRepair177.lean) moves three survivor units from
host (9,12,1,9) to (8,13,2,8) and one preliminary deletion unit from
(15,6,1,15) with (e,B) = (1,6) to (14,7,2,14) with (e,B) = (0,7).
Reattaching nonlive pairs increases the bare loss numerator from 14 to 15.
Both terminal degree histograms, all five live entries representing 19
surviving vertices of total excess 22, the inactive rows, the last row
and the full first host are preserved. The new A = 37 and H = 1 work
at every original pair (2,2), (2,3), (3,3), (3,4) and (4,4).
The remaining host weights can still be fractional.

### Full-domain classification

[eightClassification177](lean/EightObstruction177.lean) is an equivalence
for every valid pair and flag choice in the previous 123-branch region.
It quantifies over both incidence modes. There is no denominator bound,
prescribed first host or restricted list of allowable hosts.

| H | Z | Previous branches | With A integral | Excluded |
| --- | --- | ---: | ---: | ---: |
| 0 | 0 | 10 | 10 | 0 |
| 0 | positive | 10 | 10 | 0 |
| positive | 0 | 51 | 51 | 0 |
| positive | positive | 52 | 51 | 1 |
| Total | | 123 | 122 | 1 |

The pair (4,10) still works with Z = 0. All 52 distinct layer pairs remain.
For every retained branch, one of 34 exact assignments realizes both modes.
The kernel checks their union against the region on all 703 pairs and
all four flag choices. Each uses A = 38 − H. The value 38 is a construction
choice. The checker ranges over all compatible counts. The earlier
lower bound on H still applies, so `eightMinimum177` gives the minimum
H even with A integral. No minimality of A is asserted.

| Minimum H | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Branches | 20 | 38 | 16 | 14 | 12 | 10 | 7 | 4 | 1 | 122 |

### Why (4,10) fails when both flags are positive

[forcedBand177](lean/EightExclusion177.lean) starts from `jointFirst`,
before enforcing integrality of either A or H. For every possible
first host it proves translated initial score 13 and

    457/12 < A + H < 116/3.

Thus integrality of the sum alone excludes this branch. The previous
minimum-H assignment had H = 6 and A + H approximately 38.461.

Here is the arithmetic in [EightScreen](lean/EightScreen.lean).
Let D be the denominator, C the combined numerator and r the common
signed rate on A and H. For a plan with base target t, column upper
bound u and first credit c, any assignment satisfies

    r C < D (u − t − c + 1).

Otherwise the two count terms fund a target one unit above u after the
first credit. The weighted column upper bound gives a contradiction.
The extra unit lets the proof work directly in integers even when
C/D is fractional. The table gives the exact gaps t + r x + c − u at
the indicated integer test values x.

| First score | x | r | c | Gap |
| --- | ---: | ---: | ---: | ---: |
| ≤ 12 | 38 | −730714564 | 0 | 680400155 |
| ≤ 12 | 39 | 1411659016 | 0 | 1503069451 |
| 13 | 38 | −2077017400 | 35943867801 | 178556665 |
| 13 | 39 | 3286278825 | 26477887975 | 1215645811 |

The first two bounds are incompatible even over the rationals.
The last two use the full first deletion at score 13 and imply the
displayed interval. The cap bounds the first score by 13.

The four [plans](lean/EightPlan.lean) check inactive rows, deletion
states, attached labels and surviving hosts separately. The
[packed tables](lean/EightCaps.lean) store 43 bounds on sums of terminal
degrees and 560 bounds indexed by initial active marked degree, exterior
marked degree and remaining bare degree per plan. Kernel reduction
checks the inequalities at every index. [EightRows](lean/EightRows.lean)
transfers them to arbitrary valid columns. [EightBound](lean/EightBound.lean)
pairs the two inactive line charges with the original host and proves
the transfer sums to zero. This uses the repeated inactive degree in
the joint profile definition. The exclusion concerns those profiles.
It supplies neither a fitted graph price for this branch nor a reason
to impose equal inactive degrees on an actual graph.

For each of the 122 retained branches, `eightObstruction177` excludes
every funded fit at the displayed first host and counts. Whole177 alone
proves the cell obstruction. The strengthened checker fails at 177
and inherits coverage at 178. This classification needs no external
column hypotheses for the 123 branches. It leaves the status of the
earlier 80 exclusions unchanged.

### Reproduction

[search_eight177.py](search_eight177.py) reads the checked profiles and
[integer plans](eight_cuts177.json). It replays the 122 branches and
recomputes the four gaps directly over 135,744 survivor columns, 23,387
preliminary deletions, 5,253 last deletions and 82,995 inactive columns.
It also reconstructs the packed bounds. This default check is part of
`verify.py --arithmetic-only`. The optional search proposes columns
with SciPy and reconstructs rational weights with SymPy. It compares
the twelve generated profile modules and four plans byte for byte.
Use a fresh output directory.

```sh
python3 -B search_eight177.py
OPENBLAS_NUM_THREADS=1 python3 -B search_eight177.py --regenerate new-eight
```

## Integral bare crossings at 177

### What X counts

Let K contain the k preliminary deletions and the last deletion.
Let S contain the initially active vertices outside K. In the graph
trial X is the number of bare edges between K and S. At the residual
cell (94, 35, −20) the two sets have sizes 36 and 58.

There are two ways to evaluate X. Write b for initial bare degree,
h for bare degree outside the initial support, B for remaining bare
degree at deletion and loss for the bare edges lost by a survivor.
With denominator D and integer row weights w, the identities are

    D X = Σ_deleted w (2B − b − h) = Σ_survivors w loss.

A bare edge within K contributes once with each sign. A bare edge
to an initially inactive vertex contributes zero. A crossing contributes
once. Individual deletion summands may be negative.
[BareProfiles](lean/BareProfiles.lean) defines the new equality on the
deletion side and derives the survivor equality from the existing
live budget. This fixes X for each host list even when tags are reassigned.

[BareTrial](lean/BareTrial.lean) obtains the integer count and both
formulas from the actual graph trial. Each deletion has at least
eight initial active marked neighbours, so b ≤ C − 8. Since
2B − b − h ≤ b, the search bound is X ≤ (k+1)(C−8), here 468.
[BareGenerator](lean/BareGenerator.lean) enumerates 0 through this
bound for each admissible H, A and pair of layer counts. It reuses
previous successful cells and keeps the old k = 0 case.
[BarePrices](lean/BarePrices.lean) adds a signed rate times loss to
each survivor reward and the rate times X to the target. The
[dual proof](lean/BareDual.lean) cancels the two charges using the
same weighted assignment. Rate zero preserves all earlier fits.

### Whole177 and two alternatives

In [Whole177](lean/EightRepair177.lean), seven numerator units lose
two bare edges each and one loses a single edge. The deletion rows
independently give 15. At denominator 64, [whole_rejects](lean/BareRepair177.lean)
rules out every relabelling of these hosts for every integer X.

Both replacements keep A = 37, H = 1, the support flags (positive, zero)
and a full first copy of (18,3,0,18). They work simultaneously at
(2,2), (2,3), (3,3), (3,4) and (4,4).

| Assignment | D | X | Checked feature |
| --- | ---: | ---: | --- |
| [Dry177](lean/BareRepair177.lean) | 64 | 0 | Every survivor has loss zero |
| [Single177](lean/BareOne177.lean) | 14343884739087666377046264 | 1 | One full unit loses one bare edge |

Dry177 reassigns 13 numerator units of nonlive survivor rows and four
preliminary deletion units. It keeps the weight at every **ordered**
terminal degree pair, all live entries with their hosts, all inactive
rows and the last deletion. Single177 uses a separate assignment.
Its unique positive-loss entry has host (8,13,2,8), terminal degrees
(16,16) and weight D. Thus ruling out X = 0 alone would still leave
an obstruction at each of these five pairs.

### Full-domain result

The previous 34 assignment proofs now expose the concrete data checked
before existential quantification. [BareBlocks177](lean/BareBlocks177.lean)
checks the deletion sum on each of those exact lists and reuses the
kernel-checked grid comparison. No new price search is necessary
to certify the minimum of a nonnegative count attained at zero.

| H | Deletions of excess ≥ 12 | Previous branches | With integral X |
| --- | --- | ---: | ---: |
| 0 | None | 10 | 10 |
| 0 | Present | 10 | 10 |
| Positive | None | 51 | 51 |
| Positive | Present | 51 | 51 |
| Total | | 122 | 122 |

[bareClassification177](lean/BareObstruction177.lean) proves an
equivalence on the 123 first-deletion branches in each incidence mode.
The earlier excluded (4,10) branch with both flags positive remains
excluded. All 52 distinct layer pairs are still represented.
[bareMinimum177](lean/BareObstruction177.lean) proves the coordinatewise
least (H,X) is (max(flag for H, j−i), 0), using natural subtraction.
The same assignment takes A = 38 − H. These are existence and minimum
statements over arbitrary hosts, first choices and positive denominators.
They do not classify all positive values of X.

For each retained branch, bareObstruction177 rules out every funded
fit at the stated counts and first host. The singleObstruction177
theorem gives the analogous conclusion at X = 1 on the five pairs above.
Fractional host weights need not be
realizable by graphs.

### Reproduction

Run `python3 -B search_bare177.py` from Cap21Research. The
[replay](search_bare177.py) checks the two independent crossing sums,
the three denominator tests, the preserved data and the previous 34
assignments on the full matrix. It uses Python integers for the weighted
sums and requires no solver. The previous optional regeneration command
also checks the revised degree-eight modules byte for byte.
Both the arithmetic replay and the Lean build are included in
[verify.py](verify.py).

## Positive integral bare crossings at 177

The question at (94,35,−20) is whether any whole positive X works.
The [classification](lean/PositiveObstruction177.lean) quantifies over
all host weights, denominators, first hosts and integral counts H, A
and X in the existing `jointBare` model. It holds in both incidence
modes. Here i counts light extinction layers, j counts broad layers,
H counts broad-only nonlive survivors, A counts degree-eight nonlive
survivors and Z counts deletions with excess at least 12.

| H | Z | Retained | X ≥ 1 | Pairs forcing X = 0 |
| --- | --- | ---: | ---: | --- |
| 0 | 0 | 10 | 9 | (10,10) |
| 0 | positive | 10 | 10 | |
| positive | 0 | 51 | 49 | (1,8), (4,10) |
| positive | positive | 51 | 51 | |
| Total | | 122 | 119 | |

The earlier X = 0 assignments still work on all 122 branches.
With a positive crossing required, (4,10) loses its last branch.
Both (1,8) and (10,10) have alternatives, leaving 51 distinct pairs.

### Existence and minimum

[positiveGrid177](lean/PositiveBlocks177.lean) checks membership of
36 blocks over all 703 ordered pairs with 0 ≤ i ≤ j ≤ 36 and all
four support choices. Each positive assignment has X = 1, the
minimum H = max(j−i, indicator of positive H), and A = 38−H.
The same assignment works in both incidence modes.
[positiveMinimum177](lean/PositiveObstruction177.lean) proves the
coordinatewise minimum (H,X) among profiles with positive integral X.
The choice A + H = 38 is sufficient for this construction.
It is never imposed on a candidate for exclusion.

The witness data retain all tagged terminal degrees and a whole first
copy. For every positive branch, `positiveObstruction177` uses the
funding theorem to rule out every signed bare-crossing price at these
counts and the indicated first host. The arithmetic assignments need
not be realizable by graphs.

### Excluding all positive counts on the other three branches

Since Z = 0 on all three, the [initial score bound](lean/ForkDiagnostics177.lean)
puts the first score z in [−20,11]. Each plan covers an interval of
scores. All active hosts are tested up to the upper endpoint. Only
preliminary deletions with both initial labels and score at least the
lower endpoint receive first credit. A whole first copy is therefore
guaranteed to receive the credit, including at a tie.

| Pair | First scores with one plan per interval | First scores split at A + H = 37 or 38 | Plans |
| --- | --- | --- | ---: |
| (10,10) | [−20,8], [8,9], 11 | 10 | 5 |
| (1,8) | [−20,6], [6,9] | 10, 11 | 6 |
| (4,10) | [−20,7], [6,9], 10, 11 | none | 4 |

The [case proof](lean/PositiveCases.lean) uses integrality only to
choose A + H ≤ 37 or A + H ≥ 38 in the indicated score cases, and
to infer X ≥ 1 from a positive natural count. For a plan let r be
its signed rate on A + H, c its nonnegative price on X, and C its
first credit. [Certified.bound](lean/PositiveScreen.lean) proves

    target + r(A + H) + cX + C ≤ 58 stay + 35 pre + last + 83 idle.

The four terms on the right use the certified upper bounds for the
four roles. When r is negative use 37, when positive use 38, and
when zero ignore this count. Substituting X = 1 gives a strict
contradiction in each case. Larger X only increases the left side.
The least gap in the stored integer scales is 54,738,343.

[PositiveRows](lean/PositiveRows.lean) first maximises the two terminal
line prices for each degree sum, then checks all valid tags at fixed
initial q, exterior marked degree and surviving bare degree. The
loss is charged with the original crossing price minus c. The idle
bound keeps both charges on the same inactive host.
[PositiveGone](lean/PositiveGone.lean) maximises the part depending
on the initial marked degree, then checks every permitted excess and
bare label. [PositiveExclusion177](lean/PositiveExclusion177.lean)
assembles the kernel-checked tables and proves `forcedZero`.

### Reproduction

Run `python3 -B search_positive177.py` from Cap21Research. This
[replay](search_positive177.py) checks the two formulas for X, the
full matrix, the exact witness weights and the [15 sparse
prices](positive_cuts177.json). Each price records the flags, pair,
inclusive score endpoints, signed split and indexed weights.
The replay reconstructs the Lean plan, line bounds and tag table.
The solver-free replay is included in [verify.py](verify.py).

To regenerate the positive assignments with SciPy, supply
`--regenerate /tmp/positive177` with a fresh output path. The search
first tries to reuse the old blocks, then revisits uncovered points
individually. The exclusion proof is independent of these search
choices. This classifies existence of a positive integer X. The next
section determines the largest feasible X in each retained branch.

## Maximum integral bare crossings at 177

Fix support 94, deletion index 35 and peak −20. In the table, the first
bit is 1 when the broad-only count H is positive. The second bit is 1
when the count Z of deletions of excess at least 12 is positive.
Rows give the two nested layer counts. Each numerical entry m represents
the full interval **0 through m**, by the [interval theorem](#exact-integral-bare-crossing-counts-at-177).
**Zero** means a retained branch
that forces X = 0. A dash means the branch lies outside the 122 retained
by the preceding tests.

| Light | Broad | 00 | 01 | 10 | 11 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 25 | 29 | 23 | 27 |
| 1 | 2 | — | — | 22 | 27 |
| 1 | 3 | — | — | 21 | 25 |
| 1 | 4 | — | — | 18 | 22 |
| 1 | 5 | — | — | 14 | 19 |
| 1 | 6 | — | — | 10 | 16 |
| 1 | 7 | — | — | 6 | 12 |
| 1 | 8 | — | — | 0 | 7 |
| 1 | 9 | — | — | — | 1 |
| 2 | 2 | 34 | 35 | 32 | 33 |
| 2 | 3 | — | — | 31 | 31 |
| 2 | 4 | — | — | 29 | 28 |
| 2 | 5 | — | — | 25 | 25 |
| 2 | 6 | — | — | 21 | 20 |
| 2 | 7 | — | — | 16 | 16 |
| 2 | 8 | — | — | 10 | 11 |
| 2 | 9 | — | — | 4 | 5 |
| 3 | 3 | 33 | 33 | 31 | 31 |
| 3 | 4 | — | — | 30 | 30 |
| 3 | 5 | — | — | 27 | 26 |
| 3 | 6 | — | — | 22 | 22 |
| 3 | 7 | — | — | 17 | 18 |
| 3 | 8 | — | — | 12 | 13 |
| 3 | 9 | — | — | 6 | 6 |
| 4 | 4 | 32 | 32 | 30 | 30 |
| 4 | 5 | — | — | 28 | 28 |
| 4 | 6 | — | — | 23 | 24 |
| 4 | 7 | — | — | 18 | 19 |
| 4 | 8 | — | — | 13 | 14 |
| 4 | 9 | — | — | 7 | 8 |
| 4 | 10 | — | — | 0 | — |
| 5 | 5 | 29 | 29 | 28 | 28 |
| 5 | 6 | — | — | 24 | 25 |
| 5 | 7 | — | — | 19 | 21 |
| 5 | 8 | — | — | 15 | 15 |
| 5 | 9 | — | — | 8 | 9 |
| 5 | 10 | — | — | 1 | 1 |
| 6 | 6 | 25 | 27 | 24 | 25 |
| 6 | 7 | — | — | 21 | 22 |
| 6 | 8 | — | — | 16 | 16 |
| 6 | 9 | — | — | 9 | 10 |
| 6 | 10 | — | — | 2 | 2 |
| 7 | 7 | 22 | 23 | 21 | 22 |
| 7 | 8 | — | — | 16 | 17 |
| 7 | 9 | — | — | 10 | 11 |
| 7 | 10 | — | — | 3 | 3 |
| 8 | 8 | 17 | 17 | 16 | 17 |
| 8 | 9 | — | — | 11 | 11 |
| 8 | 10 | — | — | 4 | 4 |
| 9 | 9 | 11 | 11 | 10 | 10 |
| 9 | 10 | — | — | 5 | 5 |
| 10 | 10 | 0 | 3 | 2 | 3 |

The [CSV](maximum177.csv) adds the H and A counts of one maximiser, its
exact denominator D and a Lean reference. A counts initially degree-eight
nonlive survivors. For a positive maximum, point number k is in module
`MaxBlockNN_177` with NN equal to ⌈k/3⌉ written with two digits. The
three zero rows use [bareProfile177](lean/BareBlocks177.lean) and
[forcedZero](lean/PositiveExclusion177.lean). Read D as an exact integer
when importing the CSV.

### Statement and scope

[Maximum177](lean/Maximum177.lean) proves `maximum177` as an
`IsGreatest` theorem for all retained flags and layer pairs, in either
incidence mode. The set quantifies over every H, A, D, host list and
attached assignment accepted by `jointBare`. The first host can be any
admissible one. [MaxLookup](lean/MaxLookup.lean) defines `maxCrossing`
with a default of zero for missing entries. Only the theorem's domain
gives that lookup a maximum interpretation.

* `maximumWitness177` gives one assignment per branch working in both
  modes. [MaxValid](lean/MaxValid.lean) derives legal H and A from the
  profile constraints, using disjointness and the terminal count 58D.
  `maximumObstruction177` excludes every price at the exhibited counts
  and first host.
* `maximumClassification177` also handles the excluded branch of the
  preceding 123-branch first-host region. Its set of counts is empty.
* `forkMaximum177` and `forkBound177` show that each flag choice peaks
  only at (2,2), with value 34 + [Z > 0] − 2[H > 0].
  `crossing35_iff` identifies the unique branch attaining 35.
* `maximumSpectrum177` gives the union over all retained branches.
  Each integer 0 through 35 occurs as a maximum. The branchwise
  interval theorem below fills in all smaller values.

The maximisers have H+A equal to 37, 38 or 39 in 11, 98 or 13 branches
respectively. The chosen maximisers at 10 (1,5), (1,6) and (1,7) have
H one above its elementary minimum. Neither H nor the total was fixed
in the upper proof. No graph realisation is asserted.

### Upper and lower certificates

For the 119 positive branches, [MaxProfile](lean/MaxProfile.lean)
checks exact rational assignments by clearing denominators. All
multiplicities are natural numbers. The chosen first host has at least
D copies at its initial labels. [MaxTail](lean/MaxTail.lean) retains
the constant parts of the overflow at thresholds from 22 onward,
including twice the sums of (e−8)₊ and (e−11)₊ in their respective
contracts. This sharper sufficient check is used in the two blocks
containing (1,1) with Z positive. It proves the original predicates.

For an upper certificate let x be the proposed maximum, s = H+A and
h₀ = max([H > 0], broad − light). [MaxScreen](lean/MaxScreen.lean)
translates a certified price into an affine inequality. For X ≥ x+1
the following expression must be nonpositive, where i and j denote the
two layer counts.

```text
constant + light·i + broad·j + fringe·h₀ + rate·s + bare·(x+1)
```

The nonnegative bare price uses the identity between X and total bare
loss on survivors. A negative fringe rate is allowed here only at H = 0.
A positive price on Z requires the positive Z flag. The constant includes
the credit for one complete first deletion. The score range is −20
through 11 for Z = 0 and −20 through 13 otherwise.

[MaxSchedule](lean/MaxSchedule.lean) tests strict positivity on each side
of an integer split. Below or at the cut, use s = 0 for a nonnegative
slope and s equal to the cut for a negative slope. Above the cut, use a
nonnegative slope and s equal to the cut plus one. The two plans can
coincide. The only nontrivial splits in [MaxRegions](lean/MaxRegions.lean)
are after 37 or 38. All scores through 6 share one band. The arithmetic
replay checks 3,930 individual branch and first-score combinations.
The smallest scaled gap is 41,634 across the selected inequalities.

[MaxVectors](lean/MaxVectors.lean) reuses the certified columns for order
179. On an active host the change to 177 adds 8 times the active price.
[MaxColumns](lean/MaxColumns.lean) proves the translation and restricts
first credit to the initial labels. [MaxCaps](lean/MaxCaps.lean) checks
both terminal degrees through a bound for their sum, then tests all
admissible live labels. [MaxStay](lean/MaxStay.lean) splits each
trajectory cut into terms depending on (q,h) and (q,b), where h here
is exterior bare degree. Two 105-entry tables per plan suffice.
[MaxCertificates](lean/MaxCertificates.lean) assembles all 53 plans.

### Reproduction

Run `python3 -B search_maximum177.py` in Cap21Research for the exact
[replay](search_maximum177.py). It reads the Lean assignments,
cross-checks the CSV and evaluates the [integer prices](maximum_cuts177.json)
on the full domain. Each price records its inclusive score endpoints
and sparse weights. There are 135,744 survivor columns, 23,387 earlier
deletion columns, 5,253 last columns and 82,995 idle columns. At each
survivor degree sum the matrix retains the best comparison credit over
all ordered pairs. The Lean proof checks the bound for each ordered
pair directly. The idle degree is repeated as required by `jointBare`.

The search used linear programming to propose prices and rational
reconstruction for attaining assignments. The replay uses integers
with overflow checks and needs no optimisation solver. The standard
[verification script](verify.py) includes this replay and all new Lean
modules.

## Exact integral bare crossing counts at 177

The [spectrum table](spectrum177.csv) gives one inclusive interval per
branch. For every retained pair of support flags and extinction counts,
`spectrum177` proves that the attainable natural numbers are exactly
`Set.Icc 0 (maxCrossing f b)`. The upper implication uses the full-domain
[maximum theorem](lean/Maximum177.lean). The reverse implication constructs
a single assignment for both values of the incidence flag at each X.

| H | Z | Branches | Distinct branch/count pairs |
| --- | --- | ---: | ---: |
| 0 | 0 | 10 | 238 |
| 0 | ≥ 1 | 10 | 249 |
| ≥ 1 | 0 | 51 | 862 |
| ≥ 1 | ≥ 1 | 51 | 922 |
| Total | | 122 | 2,271 |

The zero-only branches are 00 at (10,10) and 10 at (1,8) and (4,10).
[SpectrumGrid](lean/SpectrumGrid.lean) proves the length and uniqueness
of the enumeration. [Spectrum177](lean/Spectrum177.lean) identifies its
membership predicate with feasibility. `spectrumClassification177` also
handles the empty branch discarded before the 122-branch calculation.

### Compatible endpoints

The arithmetic profiles have rational weights. Mixing arbitrary feasible
profiles could change an integer survivor count or remove the required
unit of first-host mass. [SpectrumEnds](lean/SpectrumEnds.lean) pairs
profiles at zero and at the maximum with the same H, degree-eight count A
and first host. Of the 119 positive maxima, 93 match the old zero profiles.
The other 26 use new assignments in `SpectrumZero01` through `SpectrumZero09`.
The old zero profiles also handle the three singleton intervals.

[SpectrumAttach](lean/SpectrumAttach.lean) shifts the tag indices of the
second profile by the length of the first surviving host list. This
preserves the attachment of each tag even when a host splits between tags.
[SpectrumHosts](lean/SpectrumHosts.lean) verifies host sums and the first
deletion. [SpectrumLive](lean/SpectrumLive.lean) adds the terminal budgets,
including the gap rounded separately on each tag. [SpectrumCuts](lean/SpectrumCuts.lean)
carries all thresholds, layer counts and support tests through addition.

### One denominator per interval

Let the endpoints at 0 and m have positive denominators d and e. For
m > 0 and any integer X between them, take e(m−X) copies of the first
and dX copies of the second. Omit a summand of multiplicity zero. The
combined denominator is dem and the bare mass is demX. When m = 0,
the original zero assignment suffices. [SpectrumInterval](lean/SpectrumInterval.lean)
proves the construction for any two compatible endpoints.
`spectrumWitness177` fixes H, A, the first host and the denominator before
quantifying over X. `spectrumObstruction177` rules out every fitted price of
the current checker at these counts, even when chosen separately for each X.

Run `python3 -B search_spectrum177.py` to read back the Lean rows, check
both formulas for X, replay all 2,271 assignments with integer arithmetic
and compare the resulting intervals to the CSV. The denominators describe
weighted profiles. These assignments do not establish graph realisability.

## Integral high-excess deletion counts at 177

Fix support 94, deletion index 35 and peak −20. Let Z count **all**
deletions of excess at least 12, including the last. The two support
bits specify whether the broad-only survivor count H and Z are positive.
The [CSV](z177.csv) records one row per branch/X pair. Its denominator
column contains large exact integers and should be imported as text.

| H | High flag | Branches | Branch/X pairs | Minimum Z | Excluded by integrality |
| --- | --- | ---: | ---: | ---: | ---: |
| 0 | off | 10 | 238 | 0 | 0 |
| 0 | on | 10 | 249 | 1 | 0 |
| positive | off | 51 | 862 | 0 | 0 |
| positive | on | 51 | 922 | 1 | 0 |

### What changed in the witnesses

The old assignments for the 61 branches with the flag off already
had Z = 0. In all 61 branches with the flag on, both old endpoint
assignments had 1 < Z < 2. Every intermediate mixture also lay strictly
between these integers. Requiring integrality discards those particular
assignments on 1,171 pairs.

The search reweighted the hosts with Z = 1 imposed as an equality.
It succeeded at both X = 0 and the old maximum on every positive-flag
branch, keeping the old maximum's H, degree-eight count A and first host.
[ZEnds177](lean/ZEnds177.lean) combines these 122 replacement certificates.
The 31 ZBlock modules use the existing finite threshold tests and
`decide +kernel`. All local and global tests are on the same tagged rows.

[ZProfile177](lean/ZProfile177.lean) adds the exact equality
`highMass L = D * Z` to `jointBare`. [ZInterval177](lean/ZInterval177.lean)
derives the support and the bound Z ≤ 36 directly from this definition.
The equality is additive on profiles with fixed Z. Consequently the
[interpolation theorem](lean/SpectrumInterval.lean) preserves it, including
at the endpoints. The common denominator in the CSV works for every X
in that branch. As before, the old upper bounds apply by forgetting the
additional equality. This implication allows arbitrary host weights,
first host, denominator, H, A and integral Z.

### Scope of the Lean results

* [zSpectrum177](lean/Z177.lean) gives the exact interval on each retained
  branch in either incidence mode. `zTable177` identifies its membership
  with the previously verified duplicate-free enumeration.
  [zGrid177](lean/ZGrid177.lean) counts the two groups.
* `zMinimum177` gives the least feasible Z at every listed X. The result
  does not classify larger feasible values of Z.
* `zConcentration177` gives witnesses in which any high row must be a
  preliminary deletion matching the designated first host. When the flag
  is on this host has q = 21, bare degree zero and excess 13. The required
  first unit exhausts the entire high mass. This leaves no excess-12 row.
  The concentration conclusion uses this choice of first host.
* [ZPrices](lean/ZPrices.lean) adds an independent signed rate on the
  high-deletion indicator, charged to each deletion and balanced by the
  same rate times Z in the target. [ZTrial](lean/ZTrial.lean) identifies
  Z with the cardinality of the corresponding filter of the deleted set
  and proves the selection and terminal accounting on a graph trial.
  [ZGenerator](lean/ZGenerator.lean) enumerates compatible counts and
  inherits the previous checker when it succeeds.
* [ZDual](lean/ZDual.lean) proves exact cancellation on a weighted
  assignment. `zObstruction177` therefore excludes every fitted price
  at the exhibited counts, even with a separate choice for each X.
  `zCheck177` proves the new checker fails on this cell for any lists
  of directions. `zCovered178` preserves the earlier coverage at 178.

Run `python3 -B search_z177.py` in Cap21Research. The [replay](search_z177.py)
reads the Lean data, checks the fractional values in the old witnesses,
reconstructs the 31 new modules and verifies every integer mixture and
the CSV. It uses no solver. The full-domain upper bounds remain those
verified by `search_maximum177.py`. These are weighted profiles and do
not settle whether all K₄-free graphs at order 177 have a safe 22-set.

## Sorted immediate losses at 177

At (94, 35, −20) the [six-deletion table](sixth177.csv) had 1,848
pairs on 107 branches. H counts the broad-only nonlive survivors, A the
degree-eight nonlive survivors, X the bare crossings and Z the deletions
with excess at least 12. A branch records the positivity of H and Z and
the two layer counts. The same classification holds for each value of
the incidence flag.

| H positive | Z positive | Prior branches | Remaining branches | Prior pairs | Remaining pairs |
| --- | --- | ---: | ---: | ---: | ---: |
| No | No | 9 | 7 | 208 | 101 |
| No | Yes | 9 | 6 | 211 | 42 |
| Yes | No | 43 | 24 | 694 | 246 |
| Yes | Yes | 46 | 11 | 735 | 55 |
| Total | | 107 | 48 | 1,848 | 444 |

Every previous branch loses at least one X. Of the 48 nonempty
branches, five allow only X = 0. The maximum is 20, attained only at
three light and three broad layers with H = Z = 0.

### One chronology for all fees

[SortedProfile177](lean/SortedProfile177.lean) uses the same six whole
preliminary deletions as the preceding model. At each prefix of length
j from 0 through 6, h is the next unshifted score. After six roots the
model uses the maximum of the remaining preliminary mass. This requires
positive mass there and zero mass strictly above, without requiring a
seventh whole copy. The final vertex is pending for the fee and separate
from the preliminary maximum.

For each pending deletion y put r(y) = max(0, ⌈(initial(y) − h)/3⌉).
Sort the j root capacities c in increasing order. The capacity is
8 + e + a − (b − B) for a root with initial bare degree b, initial
bare degree into the support a and remaining bare degree B.
For every ℓ from 0 to j the required inequality is

    Σ_pending max(0, r(y) − j + ℓ) ≤ δ + Σ_{i=1}^ℓ cᵢ.

The sum uses profile weights in vertex units. δ is half the marked
slack. [ImmediateProjection](lean/ImmediateProjection.lean) gives the
equivalence with all subset-capacity tests. [ImmediateFee](lean/ImmediateFee.lean)
uses twice the numerator and subtracts each distinguished copy, including
repetitions. [SortedBridge](lean/SortedBridge.lean) proves that for any
prefix length shorter than the preliminary series, one chronological
list of distinct vertices funds all prefix tests and gives the residual
maximum. Its hypotheses specify the scaled deleted rows, marked slack
and preliminary score histogram. It makes no claim that the full
profile model follows from these hypotheses.

### Attainable intervals

All 1,848 archived assignments fail the j = 1, ℓ = 0 test. That failure
is specific to their weights. New assignments in the 24 SortedBlock
modules certify [91 endpoints](lean/SortedEnds177.lean). Within each
branch the two endpoints fix the same six states, next height, H, A and
least Z. [SortedInterval](lean/SortedInterval.lean) combines them using
exact integer numerators. Every bill is additive for that fixed history,
so all 28 tests hold simultaneously throughout the interval.

The [pair table](sorted177.csv) lists both endpoint proofs and a
denominator for each attainable X. States are in the order (m, b, a, q,
e, B). The next height is unshifted. [Branch ranges](sorted_ranges177.csv)
give the first excluded X and leave both endpoints blank on an empty
branch.

### Full-domain exclusions

[SortedBand](lean/SortedBand.lean) keeps just the j = 1, ℓ = 0 fee at
the actual second score. For each shifted score threshold from −1 to
10, the preliminary mass above or at the threshold, clipped at six
units, is an integer. This follows from the ordered whole copies.
If at most one unit lies above a proposed second score, that score
bounds the actual second score from above. Raising the score weakens
the bill after cancelling the first copy. At shifted height 10 the
initial cap of 13 already limits every demand to one.

The [plan](lean/SortedPlan.lean) reserves a share of the marked slack
for the fee. The [dual proof](lean/SortedDebit.lean) and
[signed count bounds](lean/SortedFee.lean) allow both positive and
negative prices on counts below the clipping threshold. The separate
signed price for the exact H + A replaces its lower-bound target.
[SortedScreen](lean/SortedScreen.lean) splits the ordered counts and,
where necessary, H and H + A. The bare-crossing coefficient is
nonnegative. A strict gap at the first excluded X therefore excludes
every larger X in the branch. No endpoint hosts, denominator or
chronological tuple are fixed in these upper bounds.

[SortedExclusions](lean/SortedExclusions.lean) validates a catalogue
of 483 new prices and three earlier prices. [SortedDecision](lean/SortedDecision.lean)
checks the trees for 752 first-score bands across the 107 branches.
The independent [integer replay](search_sorted177.py) reconstructs
the price bounds over 247,379 columns from [integer weights](sorted_cuts177.json)
and partitions 18,564 explicit count vectors per band. It checks
13,960,128 score/count cases, with minimum scaled gap 18,900.

In [Sorted177](lean/Sorted177.lean), theorems sortedCensus177 and
sortedRange177 give the exact table and intervals, sortedMinimum177
attains the least Z and sortedMaximum177 gives the unique maximizing
branch. Theorem sortedSingle177 gives the same table under the single
fee. This equivalence concerns existence after projecting to the branch
and X. The other fees may still distinguish individual assignments.

## Ordered sixth deletion at 177

At the cell (94, 35, −20) the [new table](sixth177.csv) classifies all
1,867 branch/X pairs from the five-deletion table. H counts the
broad-only nonlive survivors, A the degree-eight nonlive survivors,
X the bare crossing edges and Z the deletions of excess at least 12.
A branch fixes the positivity flags of H and Z and the two extinction
layer counts. H, A, X and Z are integers. The remaining host and
attached row weights may still be rational.

| H positive | Z positive | Prior branches | Remaining branches | Prior pairs | Remaining pairs |
| --- | --- | ---: | ---: | ---: | ---: |
| No | No | 9 | 9 | 209 | 208 |
| No | Yes | 10 | 9 | 213 | 211 |
| Yes | No | 43 | 43 | 705 | 694 |
| Yes | Yes | 47 | 46 | 740 | 735 |
| Total | | 109 | 107 | 1,867 | 1,848 |

[Sixth177](lean/Sixth177.lean) proves the equivalence for each incidence
mode in `sixthProjection177`. The [interval table](sixth_ranges177.csv)
gives every upper endpoint. Every nonempty interval starts at X = 0.
Ninety branches retain their maximum. Seventeen lose exactly one unit.
The two branches with positive Z and layer counts (10, 10) lose X = 0
and become empty. The minimum Z stays at the flag value on every
surviving pair.

### Six distinct deletions

[SixthTrial](lean/SixthTrial.lean) extracts the first six preliminary
vertices from any series with at least six preliminary deletions. The
vertices are distinct even when their states coincide. Each selected
state consumes a whole unit. For a sixth state y the mass at scores
strictly above its score equals the number of earlier states strictly
above it, times the denominator. Ties may have further unreserved
mass. [SixthBand](lean/SixthBand.lean) proves simultaneous reservation.

[SixthProfile177](lean/SixthProfile177.lean) enumerates six binary
contacts among the first five vertices. Their bare degree losses
determine the other four contacts. Each earlier vertex can spend at
most one remaining unit on vertex six. [SixthContacts](lean/SixthContacts.lean)
proves equivalence with the existence of a simple bare graph on all
six positions, with all fifteen edges subject to both endpoint budgets
and the later endpoint's loss equation. The arithmetic replay tests
the fifteen edge bits directly.

Of the 1,867 previous assignments, 901 extend with their recorded
prefix and 966 fail. In 351 cases the mass above or at shifted score
1 lies strictly between 5D and 6D. These counts concern fixed weights.
The new 211 endpoint proofs allow reweighting over the entire domain.
[SixthEnds177](lean/SixthEnds177.lean) matches each endpoint to its
branch. [SixthInterval](lean/SixthInterval.lean) preserves the ordered
states, H, A and Z under addition and gives a common denominator for
all X in each interval. The same assignment works for both incidence
modes.

### Full-domain exclusions

The six cumulative preliminary counts at shifted scores 1 through 6
are clipped at six. They form a nonincreasing vector with 924 possible
values. A clipped count below six gives an equality. At six only a
lower bound is available, so a negative price there is forbidden.
[SixthGap](lean/SixthGap.lean) proves that excluding the six open
intervals (5D, 6D) in the fifth model suffices to produce this vector.
The theorem `sixthGaps177` gives the same existential projection on
the previous table. It permits different weights on the two sides.

[SixthScreen](lean/SixthScreen.lean) splits the count vectors and
bounds the two ranges of H + A at each leaf. The 19 first excluded
values use 128 bands for the initial score, 819 splits and 947 leaves.
The [60 prices](lean/SixthQuotes.lean) reuse three existing bounds
and include 57 new ones. [SixthExclusions](lean/SixthExclusions.lean)
excludes every profile at or above the named X in its branch, without
fixing a prefix or denominator. The independent integer replay covers
247,379 columns and 574,728 score/count cases. Its smallest scaled gap
is 25,772.

[SixthPrices](lean/SixthPrices.lean) gives a premium for a sixth whole
state and a signed price on mass strictly above it.
[SixthBridge](lean/SixthBridge.lean) funds the price on the graph
trial. [SixthDual](lean/SixthDual.lean) proves that the surviving
profiles obstruct every such fitted price. The [generator](lean/SixthGenerator.lean)
inherits the earlier checks for smaller k. At 177 the checker still
fails on this cell. Coverage at 178 is inherited.

### Immediate losses and subset capacities

After j preliminary deletions let R be their roots and Y the pending
deletions, including the final vertex. Let h be the next unshifted
score. Set r(y) = max(0, ⌈(initial(y) − h)/3⌉). The capacity of root
x is 8 + e(x) + B(x) − (b(x) − a(x)), its live marked degree plus
its remaining bare degree into the original support. Write δ for the
sum of missed contacts, which is half the marked slack.

[ImmediateLoss](lean/ImmediateLoss.lean) shows that any marked neighbour
already nonlive but still present is a survivor. It remains nonlive and
is counted in the missed contacts when y is deleted. Each earlier root
can account for at most one edge at y, whether bare or marked. For
each subset S of the previous roots this gives

    Σ over y in Y of max(0, r(y) − j + |S|) ≤ δ + Σ over x in S of c(x).

[ImmediateProjection](lean/ImmediateProjection.lean) proves that using
the cheapest subset at each of the j + 1 cardinalities is equivalent
to testing every subset A of pending vertices against

    Σ over y in A of r(y) ≤ δ + Σ over x in R of min(|A|, c(x)).

[ImmediateFee](lean/ImmediateFee.lean) computes the linear row fees by
subtracting a whole copy for each previous root. [ImmediateBridge](lean/ImmediateBridge.lean)
proves the executable test for any scaled representation of the deleted
rows and marked slack of the trial.

At j = 1 and |S| = 0, the second shifted height is 4 for every archived
prefix. All [214 fourth](lean/ImmediateFourth.lean),
[214 fifth](lean/ImmediateFifth.lean) and [211 sixth](lean/ImmediateSixth.lean)
endpoint assignments violate the test. Strict violation is additive for
a common prefix, so all 1,867, 1,867 and 1,848 respective mixtures fail.

[Immediate177](lean/Immediate177.lean) supplies two reweighted assignments
at (5, 5) with H = Z = X = 0 and A = 38. Both keep the ordered states,
attain a remaining maximum shifted preliminary score of zero and
pass all 28 fees for j from 0 through 6. With denominator 40, the
first assignment spends exactly 28/40 missed contacts. The second
uses denominator 128 and no missed contacts. Thus imposing integer
missed contacts still leaves this cell feasible. The full projection with these additional
fees is open. No profile here asserts graph realizability.

Run `python3 -B search_sixth177.py` and `python3 -B immediate177.py`
from Cap21Research to repeat the exact arithmetic checks.

## Ordered fifth deletion at 177

At (94, 35, −20), the fifth deletion leaves every previously attainable
bare crossing count X attainable. The [classification](lean/Fifth177.lean)
allows the full host domain and arbitrary positive denominators. It holds
in each incidence mode. A branch records the light and broad layer
counts and the signs of the broad-only survivor count H and the count Z
of deletions with excess at least 12. A counts the degree-eight nonlive
survivors.

| H | Z | Branches | Pairs | Old mixtures extending | Old mixtures failing | Pairs after reweighting |
|---|---|---:|---:|---:|---:|---:|
| Zero | Zero | 9 | 209 | 189 | 20 | 209 |
| Zero | Positive | 10 | 213 | 206 | 7 | 213 |
| Positive | Zero | 43 | 705 | 662 | 43 | 705 |
| Positive | Positive | 47 | 740 | 727 | 13 | 740 |
| Total | | 109 | 1,867 | 1,784 | 83 | 1,867 |

The [branch summary](fifth_ranges177.csv) gives every interval, including
four singletons at X = 0. The [pair table](fifth177.csv) gives the
ordered states, denominator, endpoint proof names and the outcome on
the previous mixture. The minimum Z is 0 for 914 pairs and 1 for 953.

### What a fifth state must satisfy

A state (m,b,a,q,e,B) gives the initial marked and bare degrees, the
initial bare and marked degrees into the initial support, the excess
in the live marked graph at deletion and the remaining bare degree.
Its shifted score is 3e + 2B − 26. [FifthTrial](lean/FifthTrial.lean)
extracts five distinct preliminary vertices from any qualifying series
of length at least five. At each stage the selected score dominates
the recorded scores of all remaining preliminary vertices.

Write dᵢ = bᵢ − Bᵢ for the number of earlier bare neighbours of vertex i.
There is only one possible earlier neighbour for vertex 2. For vertex 3
choose the bit for its edge to vertex 1. For vertex 4 choose the bits
for its edges to vertices 1 and 2. The remaining two bits are determined
by d₃ and d₄. Discard choices outside the binary range or with negative
residual capacities. If rᵢ is aᵢ less all bare contacts within the first
four vertices, the remaining condition on vertex 5 is

    d₅ ≤ min(1,r₁) + min(1,r₂) + min(1,r₃) + min(1,r₄).

[The profile test](lean/FifthProfile177.lean) enumerates the eight
choices. [FifthContacts](lean/FifthContacts.lean) proves that together
with the individual degree bounds this is exactly the existence of
ten binary edge indicators with the specified losses and capacities.
The replay independently tests the simple bare graphs on five vertices.

The denominator D represents one whole vertex. Every occurrence of a
state reserves D units, including repetitions. Each state must be a
maximum after the preceding copies are removed. In particular, the
mass strictly above the fifth score is exactly D times the number of
earlier states strictly above it. Additional ties are permitted.
[FifthBand](lean/FifthBand.lean) proves simultaneous reservation for
every subset of states and equality for subsets strictly above the
fifth score.

### Why 83 old mixtures fail

The old weights pass the score-only test at every integer threshold.
No cumulative mass lies strictly between 4D and 5D. The loss of
integrality occurs within ties.

[FifthPartition](lean/FifthPartition.lean) gives a general test. At any
shifted threshold g, suppose the mass at or above g is at least 5D.
All five selected vertices must then be above or at g. Otherwise the
exact mass above the fifth score would allow at most four units at g
or higher. For any finite partition of the high rows, write Wᵢ for
the numerator mass in class i. A whole copy belongs to a single class,
so necessarily

    ∑ᵢ ⌊Wᵢ / D⌋ ≥ 5.

Take g = 1. Separate the rows at score 1 with a = 4, the rows at
score 1 with a = 5, and all remaining high rows. These three groups
suffice to detect every fixed-weight failure in the replay.
[FifthDiagnostics177](lean/FifthDiagnostics177.lean) evaluates the
83 distinct mixtures on 16 branches from the old Lean endpoint data.
It checks the four original states and proves that no ordered five
states work on those weights. The exact replay separately confirms
extensions for the other 1,784 previous mixtures.

### Why every pair survives

The 214 positive certificates in the FifthBlock modules cover the
zero and maximum endpoints of the 109 intervals. Each singleton uses
one certificate. [FifthEnds177](lean/FifthEnds177.lean) matches the
first four labels and H, A and Z against the previous endpoint proofs.
For every branch one fifth label works at both ends. It can be
(9,12,4,9,1,12) or (9,12,3,9,1,12). All five selected vertices have
their initial bare degrees and initial marked excesses at deletion.

For an interval [0,u] with u positive, let d and e be the two endpoint
denominators. At x take e(u−x) copies of the zero endpoint and dx copies
of the upper endpoint. The denominator is deu. The host and attached
row weights move together. [FifthInterval](lean/FifthInterval.lean)
proves that the order, multiplicities, exact masses above the selected
scores and the other integer counts survive this combination.

Dropping the fifth state recovers the fourth-deletion constraints.
Consequently all previous full-domain exclusions remain valid.
The converse on branch/X pairs follows from the new witnesses.
The theorem `fifthProjection177` gives the size and membership
equivalence, `fifthRange177` gives the intervals and `fifthMinimum177`
gives the least Z. The theorem `fifthRecovery177` connects the
fixed-weight failures to feasible replacements on those same pairs.

[FifthPrices](lean/FifthPrices.lean) conditions prices on the fifth
state with a nonnegative copy premium and a signed coefficient for
the exact mass strictly above its score. [FifthBridge](lean/FifthBridge.lean)
funds them on actual trials. [FifthDual](lean/FifthDual.lean) and the
[generator](lean/FifthGenerator.lean) give the obstruction to any such
price list at 177. Coverage at 178 is inherited.

Run `python3 -B search_fifth177.py` from Cap21Research to reconstruct
the certificates and replay both tables using integer arithmetic.
No optimization software is needed for verification.

## Ordered fourth deletion at 177

The [order-177 classification](lean/Fourth177.lean) concerns the cell
with support 94, 35 preliminary deletions and peak −20. A branch fixes
the signs of H and Z and the light and broad layer counts. H counts the
broad-only survivors. Z counts deletions of excess at least 12.
X counts bare crossings. The table below applies separately to each
incidence mode.

| H | Z | Prior pairs | Excluded | Retained | Retained branches |
|---|---|---:|---:|---:|---:|
| Zero | Zero | 223 | 14 | 209 | 9 |
| Zero | Positive | 246 | 33 | 213 | 10 |
| Positive | Zero | 764 | 59 | 705 | 43 |
| Positive | Positive | 894 | 154 | 740 | 47 |
| Total | | 2,127 | 260 | 1,867 | 109 |

The only branch to disappear has H and Z positive and layer counts
(7,10). Its previous range consisted of X = 0 alone. Another 91
branches lose an upper interval and 18 keep their old range.
[FourthGrid177](lean/FourthGrid177.lean) checks the table counts and
[FourthRanges177](lean/FourthRanges177.lean) proves the exact intervals.
The [summary](fourth_ranges177.csv) includes all 110 input branches.
Blank endpoints indicate the empty range.

### Reserving the fourth state

A state (m,b,a,q,e,B) records the initial marked and bare degrees,
the initial bare and marked degrees into the initial support, the
live marked excess and the bare degree at selection. Its shifted
score is 3e + 2B − 26. [FourthTrial](lean/FourthTrial.lean) takes four
distinct preliminary vertices from the adaptive series. Each selected
score dominates all preliminary scores still to come.

Let u = b₂ − B₂ and v = b₃ − B₃. The bare edge between the first
two vertices has indicator u. Write i and j for the bare edges
from the first and second vertices to the third. These are bits
with i+j = v. The three residual budgets are nonnegative, and

    b₄ − B₄ ≤ min(1, a₁ − u − i) + min(1, a₂ − u − j) + min(1, a₃ − v).

[FourthProfile177](lean/FourthProfile177.lean) checks the two possible
values of i. With common denominator D, each chosen state must have
at least D times its multiplicity among the four. Only identical
states pool their mass. The mass strictly above the fourth score
equals D times the number of earlier states strictly above it.
Additional ties at the fourth score are allowed.

[FourthPrices](lean/FourthPrices.lean) adds a nonnegative premium
for the fourth state and a signed price on the strictly higher mass.
[FourthBridge](lean/FourthBridge.lean) proves their funding on the
actual graph. [FourthGenerator](lean/FourthGenerator.lean) enumerates
compatible states and proves soundness, retaining the previous checker
for shorter series. [FourthDual](lean/FourthDual.lean) turns any
matching rational profile into an obstruction to every fitted price
for these states.

### Five cumulative score tests

Let W(g) be the preliminary numerator mass with shifted score at least
g. For each g in {2,3,4,5,6} impose

    W(g) ≤ 3D   or   W(g) ≥ 4D.

The theorem `fourthGaps177` proves that adding these five tests to the
three-deletion relaxation gives exactly the fourth-deletion projection
on the prior table. This equivalence allows the host and tag weights
to change. It concerns existence at a given branch and X.

Here is why the additional row information in the price proof follows
from these tests. [FourthBand](lean/FourthBand.lean) proves that the
selected prefix reserves its multiplicity in every subset of preliminary
states. If a subset has exactly its reserved mass, every further
restriction of it does too. The proof subtracts the lower bound on
the complementary subset. All rows strictly above the last selected
score have exactly their reserved mass.

[FourthGap](lean/FourthGap.lean) applies this to a three-state prefix.
If W(g) ≤ 3D and the third score is below g, the contributing rows
lie strictly above it. If the third score is at least g, the three
reserved units already exhaust the upper bound. In either case every
subcount in this band is integral in units of D. In particular, when
W(4) < 4D, the mass at score at least 4 with a ≥ 4 is an integral
multiple of D. This is the extra count used in one branch of the
price proof. The theorem `fourthBand177` gives the equivalent test
using the bare-crossing model, five clipped counts and this subcount.

### Full-domain exclusions and attainments

For each [first excluded X](lean/FourthBounds177.lean), the proof
allows the first host, remaining rows, denominator and integral
counts to vary. It uses six previous affine prices and 137 new
[price certificates](fourth_cuts177.json). The 247,379 candidate
rows comprise 135,744 survivor choices, 23,387 preliminary choices,
5,253 final choices and 82,995 inactive choices. [FourthVector](lean/FourthVector.lean)
checks the signed prices on preliminary rows. [FourthFee](lean/FourthFee.lean)
proves the lower bound for every count interval. A negative weight
on W(g) requires an upper endpoint below four. The tagged price
vanishes whenever the clipped count at four could be four.

The [decision trees](lean/FourthQuotes.lean) use 668 first-score bands,
1,022 count splits and 1,693 pairs of affine bounds. At each leaf the
two bounds cover complementary integer ranges of H+A. Three leaves
also split on H. [FourthScreen](lean/FourthScreen.lean) proves the
tree checker sound. A positive coefficient on X extends each strict
exclusion to every larger X. Independent integer replay checks
1,156,680 combinations of first score and ordered clipped counts.
The minimum scaled strict gap is 26,066.

Only 142 of the 2,127 previous assignments admit a whole fourth
state with the designated first three states held fixed. All 1,985
failures have 3D < W(2) < 4D. Of those, 470 also fail at 3 alone
among the remaining thresholds, and 1,465 fail at both 3 and 4.
Reweighting recovers 1,725 of the failed pairs.

The 214 [endpoint certificates](lean/FourthEnds177.lean) use a common
ordered quadruple, H, A and minimum Z at both ends of each nonempty
range. Four ranges are singletons. [FourthInterval](lean/FourthInterval.lean)
proves that scaling and concatenating profiles preserves the reserved
states and attains every intermediate X. The resulting profiles work
in both incidence modes. They obstruct the full four-deletion checker
at 177.

Run `python3 -B search_fifth177.py` for the five-deletion table and the fixed-weight tests.
Run `python3 -B search_fourth177.py` in Cap21Research. It reconstructs
the [complete table](fourth177.csv) from Lean, checks the mixtures and
recomputes the column maxima and price trees using integer arithmetic.
No optimization software is required for the replay.

## Ordered third deletion at 177

The [classification](lean/Third177.lean) is for the cell (94, 35, −20).
The input consists of all 2,266 branch/X pairs from the second-deletion
table. A branch specifies the two support flags and the light and broad
layer counts. The flags indicate whether H and Z are positive. X is
the integral bare crossing count.

| H | Z | Previous pairs | Excluded | Surviving | Surviving branches |
|---|---|---:|---:|---:|---:|
| Zero | Zero | 237 | 14 | 223 | 9 |
| Zero | Positive | 247 | 1 | 246 | 10 |
| Positive | Zero | 861 | 97 | 764 | 43 |
| Positive | Positive | 921 | 27 | 894 | 48 |
| Total | | 2,266 | 139 | 2,127 | 110 |

The [first excluded values](lean/ThirdBounds177.lean) give all 56
changes. Eleven branches lose even X = 0. With H positive and Z zero
these are (1,8), (2,9), (4,10), (5,10), (6,10), (7,10), (8,10) and
(10,10). With both positive they are (1,9), (5,10) and (6,10). The
other 45 lose a nonempty upper interval. The remaining 65 branches
are unchanged. [ThirdRanges177](lean/ThirdRanges177.lean) proves
that the endpoints have distinct branch keys and specify the complete
intervals. The [branch summary](third_ranges177.csv) compares each
new interval with its previous maximum. Blank endpoints mean that
the branch is empty.

### Three consecutive selections

Write the six coordinates of a preliminary state as (m,b,a,q,e,B).
The first four are the initial marked degree, bare degree, bare
degree into the initial support and marked degree into that support. The
last two are the live marked excess and bare degree at selection.
The shifted score is 3e + 2B − 26.

[ThirdTrial](lean/ThirdTrial.lean) extracts the first three distinct
vertices from a deletion series. Their scores are weakly decreasing.
The gain in bare losses at the second step is u = b₂ − B₂, the
indicator of the bare edge between the first two vertices. Each of
these vertices has already spent u contacts from its active bare
degree. Consequently

    b₃ − B₃ ≤ min(1, a₁ − u) + min(1, a₂ − u).

The third score dominates every remaining preliminary score.
[thirdUnit](lean/ThirdProfile177.lean) expresses this in terms of
weighted rows. If the first and second rows have been reserved, the
third state must have at least one whole unit remaining. With a common
denominator D, a state equal to both previous ones needs mass at least
3D. States with equal scores and different labels do not pool their
mass. The total mass strictly above the third score must equal D times
the number of earlier states strictly above it.

[ThirdPrices](lean/ThirdPrices.lean) and the [generator](lean/ThirdGenerator.lean)
allow prices conditional on the ordered triple. A nonnegative premium
pays for the required copies of the third state. A signed rate prices
the exact mass above it. The [graph bridge](lean/ThirdBridge.lean)
proves the corresponding aggregate bound by removing each designated
vertex from the sum once. The terminal accounting and the ordinary
column obligations are preserved.

### Exact projection using score counts

Let W(t) be the mass of preliminary rows with shifted score at least t.
The previous second-deletion condition implies W(4) ≤ D or W(4) ≥ 2D.
[ThirdBand](lean/ThirdBand.lean) gives these additional alternatives
according to the third score.

| Third score | Required inequalities |
|---|---|
| At most 1 | W(2) ≤ 2D |
| 2 | W(2) ≥ 3D and W(3) ≤ 2D |
| 3 | W(3) ≥ 3D and W(4) ≤ 2D |
| At least 4 | W(4) ≥ 3D |

The theorem `thirdBand177` proves a converse **after projection**. On
the prior table, existence of a `jointBare` assignment satisfying
the second split and one of these four lines is equivalent to
existence of a full `jointThird` assignment. The latter can change the
denominator, host types, weights and counts. It always permits the
least Z allowed by the flag, zero or one. The two assignments need
not agree row by row.

The [schedule](lean/ThirdQuotes.lean) uses eight earlier prices and
65 [new prices](third_cuts177.json). For each new price the
[vector check](lean/ThirdVector.lean) imposes the preliminary row
bound with the signed score terms. [ThirdFee](lean/ThirdFee.lean)
funds a positive third-score price at three units and a negative one
at two, with a uniform adjustment on all 35 preliminary rows. The
[screen](lean/ThirdScreen.lean) splits at integer H+A. Two branches
also split on H. With H positive and Z zero, (1,7) uses H ≤ 7 or
H ≥ 8. With both positive, (1,6) uses H ≤ 5 or H ≥ 6. Each upper
certificate has a nonnegative coefficient on X, so the first
excluded value also rules out every larger one in that branch.
[ThirdExclusions](lean/ThirdExclusions.lean) leaves the first host,
remaining rows, integer counts and denominator free.

### Witnesses and verification

After fixing the first two designated states in the old assignments,
2,158 lack an eligible whole third state at the highest remaining
score. Reweighting recovers 2,019 of those failed assignments at the
same branch and X. In particular, when Z is zero, both branches at
(1,1) keep their previous maxima using a first score of 11.

The 218 [endpoint proofs](lean/ThirdEnds177.lean) give the same
triple, H, A and least Z at both ends of each nonempty interval.
[ThirdInterval](lean/ThirdInterval.lean) scales and concatenates
profiles to attain every intermediate X with one common denominator
per branch. Both incidence modes work with the same assignments.
[ThirdGrid177](lean/ThirdGrid177.lean) checks the duplicate-free table.
The [dual proof](lean/ThirdDual.lean) and `thirdObstruction177` rule
out every permitted separating price for each retained pair. In
particular `thirdCheck177` rules out coverage of this cell by any
direction lists. These rational profiles need not come from graphs.

Run `python3 -B search_third177.py` in Cap21Research. The
[replay](search_third177.py) reconstructs all mixtures from Lean and
checks the [CSV](third177.csv) in input order. State fields use the
six coordinates above. A blank witness on an excluded row refers to
its branch's first excluded X. The replay checks the price bounds
over all 247,379 domain columns and 15,168 score and count cases.
The minimum scaled gap of the selected inequalities is 24,242.
Optimisation only proposed certificates. The replay uses integer
arithmetic and the Lean proofs use kernel reduction.

## Ordered second deletion at 177

The [exact classification](lean/Second177.lean) concerns the cell
`(94,35,−20)` with the earlier integer constraints on H, A, X and Z.
The first two preliminary deletions must each occupy a whole unit.
Of the 2,271 previously feasible pairs, **2,266 survive**. The same
answer holds in each incidence mode.

| H positive | Z positive | Light layers | Broad layers | Excluded X | Remaining X | Score threshold |
| --- | --- | ---: | ---: | ---: | --- | ---: |
| no | no | 10 | 10 | 0 | none | 4 |
| no | yes | 1 | 1 | 29 | 0–28 | 5 |
| no | yes | 4 | 4 | 32 | 0–31 | 5 |
| yes | no | 10 | 10 | 2 | 0–1 | 4 |
| yes | yes | 2 | 5 | 25 | 0–24 | 5 |

All other branches keep their entire interval. The four flag combinations
in the order 00, 01, 10, 11 retain 237, 247, 861 and 921 pairs respectively.
The [complete CSV](second177.csv) uses one row per original pair.
Read its denominator as an integer or as text. A blank witness field
on an excluded row is intentional.

### Which deletion is second

At a preliminary deletion let the shifted score be `3e + 2B − 26`.
The initial score uses the original excess and bare degree. The second
deletion maximizes the score **after** removing the first vertex. Each
later recorded preliminary score can only be smaller or equal by
`score_mono`. The initial scores need not have this order. Removing the
first vertex can reduce the second vertex's bare degree by at most one,
and a loss requires a bare contact into the active set at the first
vertex. Several marked neighbours may cease to be live at once.
[SecondTrial](lean/SecondTrial.lean) proves these facts from `Series`.

For denominator D, [secondUnit](lean/SecondProfile177.lean) reserves
D units of an eligible first row. At the largest remaining recorded
preliminary score, require D units matching one complete second state
`(m,b,a,q,live,e,B)`. Pool repeated copies of that exact state. If the two
states coincide, require at least 2D. When the first score is strictly
larger, exactly D mass lies above the second score. In a tie this mass
is zero. This test leaves the other host weights rational.

### Why five pairs disappear

For a threshold t, let W count preliminary weight at shifted score at
least t. Either the second score is below t and W ≤ D, or both selected
states reach t and W ≥ 2D. [SecondBand](lean/SecondBand.lean) proves
this disjunction, including the case of a repeated state. It uses no
assumption that the other rows have integral weights.

A signed price on W pays once at a negative rate on the first side
and twice at a positive rate on the second. The [vector proof](lean/SecondVector.lean)
checks each preliminary column. [SecondFee](lean/SecondFee.lean) sums
these charges, including the change in the common limit on all 35
preliminary rows. The [schedule](lean/SecondQuotes.lean) uses six
previous prices and eleven new ones. It splits the integer H+A where
needed. An affine bound with nonnegative slope checks the whole upper
range. [SecondExclusions](lean/SecondExclusions.lean) rules out the five
points for arbitrary H, A, Z, denominators, hosts and selected states.

There is a shorter way to reproduce the classification.
[forcedGap](lean/SecondExclusions.lean) proves that **every** earlier
profile at one of these five points has D < W < 2D, even with Z only
constrained by its support flag. Use t = 4 when the high flag is off
and t = 5 when it is on. [secondBand177](lean/Second177.lean) proves
that adding the single split W ≤ D or W ≥ 2D to the earlier bare
crossing model gives exactly the same feasible branch/X pairs as the
full second-deletion test with integral Z. This equivalence concerns
existence after reweighting. It does not give a second unit in each
individual profile that passes the split.

### How the remaining pairs are attained

After the designated first unit is removed, 1,882 archived assignments
lack a qualifying second unit. Reweighting recovers all but the five
points above. The 240 [endpoint certificates](lean/SecondEnds177.lean)
use the previous first host and a second state with m = q = 12,
b = B = 9, e = 4, and active bare degree either 3 or 4. Its shifted
score is 4. These choices are only used for attainment.
[SecondInterval](lean/SecondInterval.lean) preserves the two units and
the higher-score mass under addition. Mixing the endpoints gives
every intermediate X with one denominator and one pair of states per
branch, in both modes at once. The minimum Z is zero on 1,098 pairs
and one on 1,168.

[secondTable177](lean/Second177.lean) proves membership equivalent
to feasibility and [secondSize177](lean/SecondGrid177.lean) verifies
the duplicate-free count. [SecondPrices](lean/SecondPrices.lean)
and [SecondGenerator](lean/SecondGenerator.lean) allow direction
choices conditional on both states and on all four counts.
[SecondBridge](lean/SecondBridge.lean) proves the premium bound and
terminal accounting on graph trials. [SecondDual](lean/SecondDual.lean)
shows that a surviving profile obstructs all fitted prices of this
form. Thus `secondCheck177` still fails for every direction list and
`secondCovered178` inherits the previous coverage. The profiles do
not establish existence of a graph at 177.

Run `python3 -B search_second177.py` from Cap21Research. The
[replay](search_second177.py) checks all mixtures and the CSV with
integer arithmetic, reconstructs the [sparse prices](second_cuts177.json)
against 247,379 columns, and checks both sides of every first-score
case. The 332 tests have minimum scaled gap 179,785. The search used
linear programming to propose columns and weights. Neither the replay
nor Lean uses the optimizer to justify a conclusion.

## Repeating the tests

Run `python3 -B check_profiles.py` here for a solver-free replay of the
archived and new Lean data. This independently checks both sides of the
eight cuts, all three fixed-host bounds and the first eight joint
profiles. It checks the marked crossings and payment identity for
each of those profiles. The full Lean build also checks every theorem
without calling a solver.

For the order-178 denominator results, run `python3 -B denominators178.py`.
It reads the four denominator-one and denominator-two Lean witnesses
and the proof tree. It recomputes the terminal bounds by direct
enumeration at each archived width, checks the side sums, verifies all
26 contradictions with Python integers and replays the marked-edge
and payment tests on the earlier and current assignments.
Run `python3 -B seven.py` to attach the original pairs and check
the three seven-neighbour inequalities. It enumerates the crossing
requirement for each tag independently of Lean's ceiling formula.
It also reads the linear certificate, enumerates the full host domain
and all 1,151,920 ordered pairs on active survivors, then recomputes
the group maxima and the gap of 106,345 per denominator unit.
Both replays are part of `verify.py --arithmetic-only`.

The optional searches below concern the earlier assignments and use
fresh output paths. The first keeps
the host counts and inactive degrees fixed. The second reweights only
host types present at the given order. Neither requires a price search.

```sh
for n in 160 173 174 175 177
do
  OPENBLAS_NUM_THREADS=1 python3 -B paired_search.py "$n" "/tmp/fixed$n.json"
done
for n in 161 176 178
do
  OPENBLAS_NUM_THREADS=1 python3 -B paired_search.py "$n" "/tmp/reweighted$n.json" \
    --hosts reweight --restrict-degrees
done
```

The default fixed search enumerates every possible ordered active pair
within the two bounds. The optional `--restrict-degrees` flag limits the
proposal ranges for the reweighting experiments. Omitting it allows all
ordered pairs for both groups. At 178, the original counts are in units
of one quarter and the reweighting search defaults to thirds. The
integral witness above requires new host labels.
Only `--hosts shortlist` runs a new LP to propose other host types.

Each JSON row contains a multiplicity, one of the four host roles and
eight integers `[marked, bare, bare into support, marked into support,
e, B, left, right]`. Erased rows have zero degree placeholders. The
integer solver receives both degrees together on one column. The exact
replay expands a surviving row into one host and one degree on each
side. No free-standing terminal samples can be proposed.

The searches use SciPy 1.17.0 and NumPy 2.3.5. The fixed searches and
the reweighting at 161 use HiGHS. The reweightings at 176 and 178 use
PySCIPOpt 6.4.0. Use `--solver highs` for SciPy alone or `--solver cp`
for OR-Tools 9.15.6755. Solver versions and time limits may affect which
assignment is returned. Failure to find one gives no infeasibility proof.
