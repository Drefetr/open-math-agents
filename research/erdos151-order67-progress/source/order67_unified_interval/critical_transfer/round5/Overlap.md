# All witnesses span a critical support of order 26

Use the historical order-67 assumptions with 33–43 highs, K₄-freeness,
maximum degree thirteen and no safe fourteen. A high has at least six
bare neighbours. Bare means in no ambient triangle. Retain these labels
under restriction. A safe set contains neither a triangle nor a bare
edge. A good colouring of marked edges has no monochromatic triangle.

**Extra vertex lemma.** Let C be any 25-set with at least 109 internal
marked edges and internal marked minimum degree at least eight. There
is no low x outside C with at least eight neighbours in C, counting
both bare and marked edges.

This computer-assisted consequence of the historical inputs needs
neither signing nor a condition that every exterior vertex be high.

## From the support definition to the record key

As in [Selection](../../simultaneous_selection/Selection.md), R is
the union of the edge sets of **all** edge-minimal obstructions Q to
a good colouring. A is its positive-degree support. Each Q lies in R
after discarding isolates. Every vertex of Q has degree at least eight
**in Q** by restoration in [RoundTwo](../RoundTwo.md). Thus every vertex
of A has degree at least eight in R by choosing a witness containing an
incident edge. All these vertices are lows. Signing and completion
preserve the witnesses and R by [MiddleAudit](../../integration/MiddleAudit.md).

Suppose a = |A| = 26. Every Q has order at least 25 by RoundTwo.
If Q has order 25 and vertex set C, it has at least 109 edges by
[round four](../round4/README.md). For the remaining x in A, at
least eight distinct R-edges at x are outside Q. Consequently

    104 + E/2 = |E(R)| ≥ 109 + 8 = 117.

This proves the proposed split at E = 26. It alone does not remove
a record. For the stronger result take a witness through x, possibly
spanning A, possibly on another 25-set. All its neighbours of x
belong to C and there are at least eight. This violates the
extra vertex lemma even when the two witnesses use different edges
on their intersection. Thus **every Q spans A at every E**.

Any one active deletion leaves a good colouring on the remaining
host. A minimal obstruction after deletion would already be one
before deletion, avoiding that vertex. With the greedy length j of
[Proof](../../integration/Proof.md) and [JointProof](../../integration/JointProof.md)
this forces j = 1 since the branch starts noncolourable. For the full
key (H,a,E,D,e,j) reject every a = 26 record with j > 1 independently
of H in the stated range, D, induced e and every finer variable. This
separate greedy rule excludes 1,389 of 6,480 reduced a = 26 records at the
comparison revision, including 417 of 1,805 at H = 41. Of the 1,389,
581 are at E = 24 and 808 at E ≥ 26. Count overlaps
with other tests only once. A verified order-26 witness floor F also
requires 104 + E/2 ≥ F on **all** these records. No equality of
witness, union and induced marked graphs follows.

## A comparison containing every edge through x

Suppose C,x violate the lemma. Write Y for the 42 vertices outside C.
All members of C are lows by the marked degree floor. The vertex x
is a low by hypothesis. For any
set P of at most two members of C, the inherited marked edges on Y ∪ P
have a good colouring in which **every marked spoke at x is red**.

Indeed, remove x and prescribe blue on all marked edges among its
marked neighbours there. This is a triangle-free set of at most seven
vertices by K₄-freeness and the degree cap. Indeed at least eight
neighbours of x of either label lie in C, leaving at most five in Y,
and P adds at most two more. A failure would
have an inclusion-minimal set of additional vertices outside the
prescription. Each additional vertex has marked degree at least eight
in the failure by restoration with the prescription fixed. Hence each
is a low. But at most 67−33−25+2−1 = 10 other lows occur. The
[ten-position extension](../round3/Local.md) rules out this failure.
Restoring the red spokes now works.

Take all bare edges and all red edges as comparison F on Y ∪ P.
Then F contains all ambient edges through x on this set. It is
triangle-free since any triangle would be all marked and red.
Every F-independent set is safe since an ambient triangle there would
be all marked and blue. We can choose F anew for each test. Use the
same F throughout a private-group comparison.

## The small bare counts

Write e_C for twice the induced marked edge count on C minus 200.
By the [25-set ceiling](../round3/README.md) we have 18 ≤ e_C ≤ 22.
Let B count internal bare edges on C and u sum ambient degree
deficits from thirteen there. Let k(y) count contacts with C of either
label. Then

    Σ k(y) = 125−e_C−2B−u,
    Σ min(k(y),4) ≤ 103−2B.

The second inequality uses k(x) ≥ 8. Apply the triangle-free
[weight recursion](../../active_contacts/round3/Weighted.md) on Y.
Each F-independent set is safe and each F-degree is at most 13−k.
The four floors below bound ordinary contact sums of independent
sets of sizes five through eight. Only weights zero to three enter
the recursive independent-set tests.

| B | e_C | Floors | Clipped limit | Profiles | Profiles having some k ≥ 4 |
|---:|:---|:---|---:|---:|---:|
| 0 | 18–22 | 7,12,15,18 | 103 | 0 | 0 |
| 1 | 18–22 | 6,11,15,18 | 101 | 0 | 0 |
| 2 | 18–22 | 6,11,14,18 | 99 | 0 | 0 |
| 3 | 18 | 4,11,14,17 | 97 | 7 | 0 |

For B ≤ 1 use Weighted including its B = 0 strict test. For B = 2
use the restored eight in [Saturation](../../integration/round4/Saturation.md)
and the other floors in [Recursion110](../../integration/round4/Recursion110.md).
They use e_C ≤ 22 and the internal degree and neighbour bounds in
[Local](../round3/Local.md). At B = 3 use the five floor from
Recursion110, the [six](../../hall/edge110/round4/three_bare/PureSix.md),
[seven](../../hall/edge110/round4/three_bare/Seven.md) and
[eight](../../hall/edge110/round4/four_bare/Restore.md) restorations.
The six and eight results apply to safe exterior sets regardless of
marked degrees there. For seven, the only use of internal degree
sum 226 is the **upper** mask budget 8·12+26 less the base degree
sum in the six-pair enumeration. Here the sum is 224, so the same
budget is valid. Its earlier two-bare subsystem test allows excess up
to 30. Neither the later purity argument nor the all-high peeling rule
is used. The seven surviving profiles all have clipped total 97 and
counts (0,i,29−2i,13+i,0) for i = 7 through 13 in classes 0,1,2,3,≥4.
They miss x.

## Modified score with other marked exterior vertices present

For a safe set of d anchors in C, 8 ≤ d ≤ 13, use the score of
[round three](../round3/README.md). Each exterior vertex contributes
0 for no hits, 60 for a bare singleton, 48 for a marked singleton and
90 for multiple hits. Change only x. If its hits are nonempty, all
marked and independent in the host, give x score 30. This extends the
[sole positive vertex calculation](../../hall/edge110/round4/four_bare/Mixed.md).
Adding an anchor increases the score by at most 60 per new incidence,
including when x ceases to qualify.

We check the [private bounds](../../integration/round3/Private.md)
and all [payments](../round3/Bare.md) used here. Put qualifying x with
the unhit vertices in W and ignore its 30 for lower bounds. At each
anchor split the remaining marked singles into two independent parts,
first deleting one vertex in the five-cycle case. Put the larger part
in W and the smaller into that anchor's private group with its bare
singles. This works since the marked singles at one anchor induce a
triangle-free graph on at most five vertices. In an F-independent
selection from W and any i groups one may append the remaining d−i
anchors. Without x the retained singleton hits at each retained
anchor are independent and marked. If x was placed in W and chosen,
it has no ambient edge to any other selected comparison vertex by
the red-spoke property. Its retained hits are marked and independent.
This proves safety and the required independence cap 13−d+i.

In detail, let c be the number hit after ignoring qualifying x, l
the remaining marked singles, p the bare singles, and j',h the part
totals put into W and the groups. Write q = c−j'. Then 5j' ≥ 2l,
2j'+h−l ≥ [l>0], and p+h is at most the private cap at |W| = 42−q.
The score divided by 30 is at least

    c − 2l/5 + (2c−l−p) ≥ q + max(q, 2q−cap) + [l>0].

The resulting floors f(d) are 52,63,75,84,96,113. At a centre v use
its full internal neighbourhood as anchors. At an exterior position y
of two or three contacts with at most one marked contact, these contacts
are mutually nonadjacent. For each contact v take the best of zero
and the following gains over f(d), in units of 30, where d is its
internal degree and a partner is another contact at y.

* Put all partners missing the anchors into W and recompute the cap
  with this enlarged size. These additions use the comparison with
  up to two extra positions.
* Add any partners meeting at most one anchor, with that edge marked
  if present, to the anchors. They preserve safety. Use the new floor
  less twice their total exterior capacity.
* At d = 9 or 10, a partner seeing one anchor, or two with internal
  bare degree at most one, earns one unit. If l > 0 the score already
  pays it. Otherwise add the partner to a common anchor's private
  group, choosing the bare edge if present. It misses the old members
  by bareness. Dropping that anchor leaves at most one marked hit and
  no bare hit. Qualifying x in W cannot be selected with an adjacent
  partner. Hence the comparison still works and the enlarged group
  has size at most 14−d ≤ 5. Subtracting one from the private cap
  raises the floor by one at both degrees.

As in [Prices110](../../integration/round4/Prices110.md), divide by
13−d for the incidence payment, so the sum at v fits its score above
30f(d). At x itself no payment is needed.

## Exact charge

Let d,b be full and bare degrees in C at a centre. By Local and the
marked minimum, 8 ≤ d ≤ 12 and 0 ≤ b ≤ d−8. Use the endpoint price

    P(d,b) = (30,60,60,45,−200)[d−8] − 38b/(13−d).

For each y define loss by summing, over the 25 centres, 60 times its
hit multiplicity in the centre's neighbourhood less its modified
score contribution there. Charge y its loss plus payments plus 60
less the prices of its contacts. For each ambient deficit σ check

    (13−d−σ)(60d−P) + 660(d−8) − 38b + 450σ ≤ 690 + 30f(d).

Summing cancels payments against score surplus. Since Σb = 2B, total
charge is at most 19770+76B−660(e_C+2B)−450u.

The smaller bare coefficient uses the [no double block](../../hall/edge110/round4/four_bare/Pure.md)
at a unit intersection. If both spokes to a common anchor were bare,
the two neighbourhoods would miss that anchor's neighbourhood.
Their intersection would have size at least 9+9+10−25 = 3. This
argument uses internal degrees alone. For the independent contact
test of Prices110, allow every block pattern except such double
blocks. With no possible triple intersection, distinct blocks at
one partner cost distinct bare edges there. Otherwise allow all
subsets at positive bare degree. The sum of pair intersections is
the multiplicity loss in units of 30 before marked-single deductions.
At seven or more, loss plus 60 less three prices already gives 90.
The exact tests below this threshold cover 985 pairs and 3,202 triples.
For two or more marked contacts use the ordinary union loss bound
`raw` of Prices110. Together the charge floors at k = 0,1,2,3 are
60,0,0,78. At k ≥ 4, the neighbourhood union has size at most 25
and 30d−P ≥ 210, giving at least 210k−690 ≥ 78.

At x the sum of ordinary score contributions is at most 25·90.
At each contact v the modified contribution is **at most 30**.
It is zero for no hits, in particular whenever xv is bare. Otherwise
the common neighbours of x and v all have marked spokes to x, as xv
is an ambient edge, and are independent by K₄-freeness. Thus x
qualifies. Since 60d−P ≥ 450, the charge at x is at least

    450·8 − 25·90 + 8·60 + 60 = 1890.

For B ≤ 4, the safe-eight restoration and R(3,8) = 28 imply at least
15 positions with k ≥ 3 in the exterior comparison. Thus at least
14 besides x pay 78. The remaining cases all fail.

| B | Minimum e_C | Upper budget | Lower charge |
|---:|---:|---:|---:|
| 3 | 20 | 2,838 | 2,982 |
| 4 | 18 | 2,914 | 2,982 |
| ≥5 | 18 | 1,670 | 1,890 |

## A further induced degree restriction

At a = 26 let d be the degree of x in the induced marked graph on A.
Whenever d ≤ (e−10)/2, x must have a neighbour of induced marked
degree exactly eight. Otherwise C = A without x has marked minimum
degree at least eight and e_C = e+8−2d ≥ 18. A witness through x
supplies the forbidden spokes. Thus induced eights have no isolate
among themselves at e ≥ 26. At e ≥ 28 even induced nines must see
an eight. Apply this only to refinements tracking the induced degrees.

## Corollary for larger overlaps

Under the same historical hypotheses a 25-witness is also impossible
when 27 ≤ a ≤ 29. This corollary supplies no claim that every witness
then spans, and no record cut is applied here for those orders.

Indeed let C be such a witness support and U = A outside C, of order
t = 2,3,4. Each member of U has at least 9−t marked contacts in C by
the degree floor in R. Together they waste at least t(5−t) ≥ 4 units
above clipping at four. Thus the small-bare-count recursion above
applies unchanged. In the remaining cases the budget is at most 2914
at B ≤ 4, with 78(15−t) reserved outside U, and at most 1670 at B ≥ 5.

Ordinary charge is at least 390 for k = 5 and 570 for k = 6 by the
same union loss calculation, using the smallest internal degrees for
the marked contacts at fixed degree multiset. At k ≥ 7 it is at least
450k−2190 ≥ 960. The modified comparison and payments can still be
used at any one chosen member x of U. It is a low and has at least
five contacts in C, so its prescribed link on the enlarged exterior
has size at most ten, within the range of Local. The change only
decreases its score. In particular a chosen member with k ≥ 6 pays
at least 450·6−2190+60·6 = 870 by the same bound of 30 per contact.

* At t = 2 each k ≥ 7, giving at least 1920.
* At t = 3 each k ≥ 6. Distinguishing one gives at least
  870+2·570 = 2010.
* At t = 4 each k ≥ 5. Existence of a k ≥ 7 gives at least
  960+3·390 = 2130. With k ≤ 6 the sum is at least 32−2·5 = 22
  since R[U] lacks a four-clique. At least two sixes then give
  at least 870+570+2·390 = 2220.

With the reservation the lower bounds become 2934, 2946, 2988
in order. Both budget comparisons fail throughout.

## Replay and verification boundary

From `order67_unified_interval` run
`python3 -B critical_transfer/round5/Overlap.py` with Python 3.11+,
GNU C++17 and assertions enabled. At comparison revision
`96ac27ea986b23e75eeb0a1afb66978af37bc26c` the script pins the three
source hashes, recompiles the integer recursions in temporary storage,
checks every surviving clipped profile, and verifies all local prices
by exact rationals. The cited Ramsey bounds, restoration enumerations,
order and degree inputs, private tables and colouring results are
imports. No new Lean coverage is claimed.
