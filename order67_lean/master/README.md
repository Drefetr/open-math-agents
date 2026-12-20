# The order-67 master theorem

[Master.lean](Master.lean) proves the **conditional** order-67 instance of
`erdos_151.variants.cliqueFree_four`. The Ramsey upper bound is proved.
Six groups of hypotheses remain open. They are listed below.
The result makes no claim about other orders.

```lean
import order67_lean.master.Master
open Erdos151.Order67

#check Master.upper67
#check Master.master67
#check Master.master67_of_reduced
#check Master.master67_of_safe25
#print axioms Master.master67
```

The [consumer](Consumer.lean) checks the six-argument application
`master67 catalogues lower local28 h33 h34 h35to39` and both variants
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

## The lower bound through 26 highs

The proof first passes to a completed graph with no admissible signing.
The high count in this section belongs to that graph. For each count
through 26 the same retained links are used in the comparison and price.
The payment proof now covers every support size. Its graph and numerical
inputs are specified in `Local` and `Lower 0`.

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

## Contact inequalities on the completed graph

[Lower.lean](Lower.lean) constructs the price inputs in `contact_inputs`.
It uses the same `ContactRows` at every high count through 31.

* [ContactFloor.lean](ContactFloor.lean) proves the basic bound 186 at
  degree 13 by charging missed contacts to anchors. The basic bound is
  zero through degree 5. The remaining basic estimates concern degrees
  6–12 with bare degree at most 8.
* [ActiveFive.lean](ActiveFive.lean) uses the small link census and
  saturation to bound the marked contribution at an active vertex of
  bare degree five by 112. With only two high bare neighbours the bare
  contribution would be at most 72, leaving a total below 186.
* [Heavy.lean](Heavy.lean) proves that a marked degree of at most four
  forces purity. Otherwise the triangle-free link is bipartite and its
  spokes can be signed. Thus at bare degree at least nine, all remaining
  raw and clipped estimates in `PureFloors` are independent of the
  retained links.
* [NoPure.lean](NoPure.lean) excludes a pure degree-12 vertex with exactly
  six high bare neighbours. [PureTwelve.lean](PureTwelve.lean) proves
  private contact at least 168 when three outsiders have zero contact.
  It also derives the clipped row at degree 13. The exceptional degree-11
  lifts reduce to excluding the two exact contact values 146 and 148
  under the respective conditions of `PureEleven`.

## How the graph arguments fit together

1. [Core.lean](Core.lean) reduces an obstruction to a completed graph
   with no admissible signing. `master67` uses the lower-endpoint proof
   above. Alternatively, `master67_of_reduced` accepts a direct exclusion
   through 25 highs, and `master67_of_safe25` uses the historical safe-set
   theorem. Both apply their endpoint to the completed graph and need
   only `Lower 26`. In each route the two empty reduction paths let the
   completed graph serve as its own predecessor. The proof makes no
   inference that the original graph already had 33 highs.
2. [ReducedFloors.lean](../selection32/ReducedFloors.lean) removes the
   cap-nine order-35 premise. The nine remaining floors suffice at both
   26 and 32. [Ceiling.lean](Ceiling.lean) supplies a checked price
   shared by 30 and 31 highs, using the contact inputs at those counts.
   The full excess is at most 102 and 101 respectively. The comparisons
   and prices at 27–31 must use the same links and losses. The proof
   establishes the ceiling of 40 before applying the late inputs that
   give witness order at least 28 and the ceiling of 39.
3. [Reduced.lean](Reduced.lean) splits the reduced range. At 33, excess
   18 forces every witness to equal the induced marked graph on the active
   set. At 34, membership in the repaired 140-cell table implies excess
   at most 22 and hence spanning. The table proof uses the actual internal
   bare count throughout.
4. For 35–39, [History.lean](History.lean) constructs a legal greedy
   deletion sequence of length `j`, maximizing current degree plus bare
   degree among live vertices. It proves `1 ≤ j`, `j + 27 ≤ a` and
   `18 + 8*(j - 1) ≤ E`. The proof allows critical edges between surviving
   vertices to disappear. `realize` identifies the exact graph coordinates
   and proves `18 ≤ E ≤ e ≤ D` and `D = e + c + u`, with union excess
   `E`, induced excess `e`, active debt `D`, marked crossing count `c`
   and active degree shortfall `u`. The five checked ledgers comprise
   9,734 keys and 88,877 key–X pairs. H40 is already excluded.
5. `coreReduced` and `noObstruction` combine these cases. For a colourable marked graph,
   the comparison yields a safe set of size `H 67` directly. Otherwise,
   exclusion of a capped obstruction gives a safe set of size at least 14.
   The proved upper bound now gives the symbolic conclusion. The separate
   theorem `bound53` uses the opposite inequality `14 ≤ H 67`.

## Open proof obligations

| Argument | Required proof or data |
|---|---|
| [Local](Lower.lean) | Supply [Review.Early](../review/Order67Review.lean) for private groups, prescriptions and the Round 13 catalogue, plus the density and prescribed-path local tables. |
| [Lower 0](Lower.lean) | Supply [Nine34 and Ten](../selection32/README.md) and the remaining contact estimates through 31, including `Pay.FuelSplit`. Use common links and losses for the payment and price inequalities at 27–31. H32 needs four graph inequalities and signed price bounds. |
| [Local28](Core.lean) | Establish [Review.Late](../review/Order67Review.lean) on completed obstructions with no admissible signing in the 33–40 range. This includes order-27 enumeration and geometry, Hall tests and histogram bounds. |
| [At33](Reduced.lean) | Prove transport to the stated shape, then derive the simultaneous omission contradiction using witness equality. |
| [At34](Reduced.lean) | Prove membership after trimming, the initial bare bound and realization of each applicable price step on that cell. |
| [Terminal](Reduced.lean) | Prove that each real placement enters the ledger at its actual key and pure excess, then prove the [removal obligations](../partition/Table.lean) for each of the five slices. An empty residual ledger alone proves only the finite accounting. |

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
python3 -B order67_lean/master/check.py --formal "$FORMAL" --mathlib "$MATHLIB" --jobs 2
```

The default builds into a fresh temporary directory. It uses the
[threshold checker's focused imports](../threshold/check.py) with the
upstream definition of `H` and five intact pivot proofs. It verifies the
lower-price and H34 generated sources, builds the transitive dependencies
of the consumer, and checks each public master theorem's axiom report against
`propext`, `Classical.choice` and `Quot.sound`. This focused check does
not build the entire historical project or import an open conjecture.

For a faster integration check, append `--reuse /path/to/object-root`.
This trusts prebuilt non-master project objects from the same checkout,
including the generated price modules. It still regenerates the inputs,
rebuilds the six focused prerequisites and all Lean files in this directory,
and checks the consumer. An axiom report concerns the proof under its
stated hypotheses. It does not discharge those hypotheses.
