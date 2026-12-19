# Order 28 requires at least 125 witness edges

Use the hypotheses and notation of [Floor28](Floor28.md). It suffices
to rule out M=124, so Σw=24. Use the same forced losses and now allow
at most 59 lost edges after a closed-star prescription. Since
e(R) ≤ 124−6d−s/2, full closure remains impossible at d ≥ 10.
Consequently the degree-thirteen exclusion and all the large-centre
restrictions in Floor28 still hold.

## Two preliminary bounds

* **Triangle strictness.** The [Rank26 argument](../../critical_transfer/round5/Rank26.md)
  applies unchanged up to substitution of order and excess. In the
  equality case T=M the matching minimising the number u of two-cycle
  stars has 5(28+u)+ℓ cycle positions. Thus the double count is
  16+5u+ℓ+Z. Use the same charge and gain bounds, with no degree-thirteen
  exceptions. If m counts one-cycle stars of degree at least nine and G
  sums degree minus nine on them, then
  48+5u ≤ m+G+min(G,10u), while m+G ≤ 24−2u.
  The right side is at most 48−4u for u positive and at most 24 for
  u zero. Thus T ≥ 125.
* **Exterior.** Use the [Round 5 private bounds](../../critical_transfer/round5/Exterior.md)
  with 39 exterior vertices. At most one exterior vertex is low, so its
  inherited marked exterior graph is colourable as in Floor28. For
  d=8 through 12 respectively, s ≤ (17,17,17,16,8). Indeed minimise
  max(q,2q−P) with q=39−z and P the private upper bound. At eight,
  z=17 gives 23 and smaller z gives q≥23. At nine, z=13,12 give
  34,28 and otherwise q≥28. At ten, z=8,7 give 38,34 and otherwise
  q≥33. At eleven, z=5,4 give 46,44 and otherwise P≤33 gives at
  least 39. At twelve use P≤22 for z=2 by the common-neighbour
  refinement and P≤24 otherwise to get at least 52. Subtract from
  5d for the stated caps.

## Star compatibility

At degree eight, full closure for all starts is still impossible.
The Floor28 seed bound gives e(R)=65+b with b≤2 on 19 vertices.
As in Floor28, degrees four through seven can be removed for some
start, which is too expensive. Positive degrees and a deficit of at
least 18 force two vertices of degree ≤3. Remove both for every start.
Their degree sum is at most b+1 and hence at most b+1 incidences with L
are missing at this pair. By [the path lemma](../../critical_transfer/round3/Local.md),
at least four prescribed positions must remain after removal on 17
vertices, as in [Floor29](Floor29.md). Thus
47−b ≤ Σ|X| = 56+s−2t = 46−s−2b, impossible.

At d ≥ 10 write h for the heavy count in L. Starting at a light
position removes its entire light component. Starting at a heavy
position removes every touching light component.

**Two heavies.** At d=12 also, both must have degree at least eleven.
Suppose one, z, has degree ≤10 and start at the other v. As in
Floor28 at least two lights disappear. If three or more disappear, x
cannot survive by the eight-link test. If exactly two disappear,
z loses at least two neighbours. Indeed if v sees both lights then
they are independent and both must see z. If v sees only one it
also sees z and the second light needs z as another neighbour.
Hence the surviving x would have degree nine with all positions
forced light. This too is impossible. To justify the nine-link test,
minimise edges of the induced failure, retaining the prescription on
the remaining edges as in Round 11 (`critical_transfer/round11/Proof.md` at Round 17).
The centre cannot become isolated since removal of x admits a prescribed
colouring. If its degree drops to eight all its remaining neighbours
are unprescribed lights, impossible. Otherwise use the nine-seeds
of Round 11, which all require a heavy neighbour. Therefore x
disappears, and z loses x and at least two link neighbours. This
would force full closure.

**Few heavies of small total weight.** For h=3, and for h=4 at d=10,
the heavy degrees cannot be all nines with at most one upgraded to ten.
Indeed if a start removes x, the nonempty surviving subset in L consists
of heavies. Each surviving nine retains all its link neighbours, at
least two. A surviving ten loses at most one link neighbour. A singleton
is impossible and two or three positions cannot work by triangle-freeness.
At four positions the three nines require a four-cycle and the whole set
has at most one edge to the remaining six lights. A cut leaving at most
one uncut edge on those six extends across the four-cycle, including the
possible joining edge in the cut. This contradicts strength.

Thus no start removes x in these cases. Light components have size at
most d−8 and each heavy touches components totalling at most d−9 positions.
A component touching no heavy would need size at least four by minimum
link degree two. This would be an isolated four-cycle at d=12. Starting
at a heavy would leave this bipartite component and at most seven other
positions, contradicting the cut test. Consequently d−h ≤ h(d−9),
which fails except for d=12 and h=3 at equality. Each light component
then touches just one heavy and the group at each heavy has three lights.
These groups including their own heavy are bipartite on four vertices.
The graph on the three heavies is bipartite too, so the link is bipartite,
impossible.

**Remaining cases at h ≤ 3.** Enumerate every triangle-free graph on
the heavies and each heavy's light neighbour count c within its codegree
bounds. Starting at heavy v forces x out if c(v)>d−9 or if c(v)=d−9 and
fewer than two other heavies can stay heavy after loss of v. In either
case, remove v and all lights and propagate losses among the other
heavies, rejecting full closure. These are necessary conditions with no
assumption that different starts have the same retained vertices.

## Prices with two triangle bounds

In [Raise28.py](Raise28.py) small means degree eight or nine and large
means degree at least ten. Begin with A−Bw−3d(C+D) using A=852473,
B=1000000, C=20926 and D=2199. Pair prices cancel as in Floor28.
Add C times the codegree total bounded as in Floor28, using exact
large-position link degrees when h≤3. At h≥4 the large-position sum
can also be bounded by the number of edges from large positions to
other positions outside that class plus twice the internal edge count
in that class, with bounds as below.

For D use the same terms at small centres and additionally count each
incidence from a small to a large vertex once per **large** common
neighbour. These additional counts pay both orientations of each
large-large edge for every small common neighbour, since each such
triangle has two mixed edges. At a large centre with r large
neighbours, pay 2⌊r²/4⌋ to cover the remaining large-large incidences
by Mantel in the link.

At a large centre of degree d add the three nonnegative RATES[d]
multipliers on link edge counts between classes (8,9), (8,large)
and (9,large). These counts are enumerated at h≤3. Otherwise, writing
l=d−h, upper bounds are respectively

    min(5,l)(h−r),  Σ over large positions j of min(d−4,d(j)−4,l),  r(h−r).

Deduct these charges at the opposite small positions. At degree eight,
for each large neighbour of degree d, deduct the first and second rate
per common nine and common large neighbour respectively. At degree nine
deduct the third rate per common large neighbour. Each actual charge is
thus covered exactly once before the upper bounds.

The aggregate score is at least 28A−24B+6(C+D)=7994 by strictness.
The large degrees give 3773, 7649 and 3429 rows with maximum scores
−77, −77 and −71. At eight and nine, split the heavy mask into nines
and large positions before using the suffix maximum as in Floor28.
The 57,407 and 63,597 nonnegative candidates are all eliminated by
closure. A separate C++ loop over all small degree assignments confirmed
the exclusion. The price is checked with integer arithmetic. Run
`python3 -B Raise28.py` or supply the seeds file as the argument.
This result remains outside Lean.
