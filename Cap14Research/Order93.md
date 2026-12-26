# Witness research at host order 93

[General93Witness.lean](../General93Witness.lean) proves the supported order floor 23.
Everything below concerns the **next** gate. The new deductions here are on paper,
with a [finite replay](../ReplayWitness93.py). They are outside the proof of the
order floor. A [second research calculation](Order93Links.md) adds
link constraints that remove the 23-vertex rows on paper. Neither
calculation establishes marked colourability at 93.

Take a K₄-free graph on 93 labels with `graphCap G 15` and a witness `Q`.
Put $q=\operatorname{order}(Q)$, $e=|E(Q)|$ and $E=2e-8q$.
Only supported vertices count. The minimum degree is eight and the maximum
is at most fifteen by `cap_witness_top`. Degree limits and all link counts
below refer to the witness. Exterior contacts use the original host.

| q | Consequence of existing individual Lean lemmas | With the arguments below |
|---|---:|---:|
| 23 | 18 | 24 |
| 24 | 18 | 24 |
| 25 | 20 | 22 |
| 26 | 18 | 20 |
| 27 | 20 | 20 |
| 28–31 | 16 | 16 |

The middle column follows from individual Lean lemmas. There is no
combined order-93 excess theorem here.

* [SmallDensity](../WitnessOrder/SmallDensity.lean) gives $2q<3E$ through
  order 27. Thus $E\ge16$ at 23, at least 18 at 24–26, and at least 20 at
  27. At 23, a putative $E\le16$ has at most 100 edges. Relabel onto 67
  positions as in [General94Profile](../General94Profile.lean), using
  `small_copy_cap`. The `Thin` and 109-edge hypotheses of
  [ratio_eleven](../WitnessOrder/SharpDensity.lean) hold, but
  $8\cdot23>11\cdot16$. At 24 this test fails to improve 18 since
  $192\le198$. Use `twenty_at_25` and `twenty_at_27` at their stated orders.
* [witness_excess_sixteen](../GeneralWitness16.lean) holds for every $q\ge27$.
  At 28 the candidate $E=16$ has 120 edges. Both parts of
  [Thin](../WitnessOrder/Survival.lean) fail, since $120>117$ and
  $240>28+207$. The arguments below do not raise that uniform floor.
  For larger supports also retain $14q\le48E$ from
  [Critical.excess_density](../Order67G11CoreEight.lean), since the
  witness degree cap is below 40.

## Getting maximum degree eleven at 23 and 24

Apply [envelope94](../WitnessOrder/Exterior94.lean) with $r=q-22$.
The first clause gives the following upper bounds on the sum of
$d(y)-8$ over neighbours of a vertex of degree $d$.

| q | exterior | r | d=8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|23|70|1|15|13|10|6|1|0|
|24|69|2|17|15|12|8|3|2|

A ten touching a vertex of degree at least ten has the stronger bounds 9
and 11. Neither is the order-22 ceiling of seven. In particular
`ten_light_limit` needs `Envelope Q 0`, and the new cut proof cannot be
applied verbatim.

Write $Y$ for the exterior and $h=15-d$. The proof of
[cap13_on_small](../General94Profile.lean) works even for 69 exterior
positions. For $d=14,15$ the pool in
[exterior_family_seven](../GeneralCap15Witness.lean) has size at most
2 or 0 by [small_charge_seven](../WitnessOrder/Small.lean). The doubled
exterior inequality gives respectively
$138\le98+4+28$ or $138\le105+0+15$, both false.

Let $n_i$ count degree $i$. Reverse the link loads by
[reverse_load](../WitnessOrder/Local.lean) and subtract the degree times
the weight at each position. The table gives
$$
 11E+3n_{10}+9n_{11}+18n_{12}+25n_{13}\le(2q-31)q.
$$
In particular $e\le107$ at 23 and $e\le114$ at 24. Both meet
`Thin` (at most 117 edges and $2e\le q+207$). In the relabelled witness [responds67](../WitnessOrder/Response.lean)
and [twelve_thirteen](../WitnessOrder/Payers.lean) force at least two
nonlights in any link of size 12 or 13. This already contradicts the
first row. For the second row the following two arguments are needed.

### A thirteen at order 24

The load must be exactly two. The clipped cost is at most $7\cdot13-2=89$.
With $h=2$, pool size $z\le5$, and private credit three per group,
the doubled inequality forces equality in $138\le89+2z+39$.
Now $z=5$, where the existing `core2` floor is five edges.
[Family.total and Family.full](../WitnessOrder/Charge.lean) force total
charge zero and prohibit a full private group of size three. In the
construction of `exterior_family_seven` the selected marked subsets are
disjoint in the pool, so at least one of the 13 groups has no selected
vertex. Its marked fibre is empty by [selection](../WitnessOrder/Singles.lean).
Its entire single-contact fibre therefore has size at most two, strictly
below its credit of three. Summing the fibre inequalities now gives a
strict inequality where equality was required.

### A twelve at order 24

Let $H$ be its link. At least nine positions are light. Every selection
retains the centre. Otherwise [bill_of_missing](../WitnessOrder/Bridge.lean)
on the lights and their internal degree bound four (as in `small_top`)
give $2e\ge120+24+10\cdot9=234>228$.
By [twelve_retained](../WitnessOrder/TwelveRetained.lean) there are
exactly three heavy positions and nine lights.

For each heavy $b$, choose its retained response and write $B_b$ for
the lights in its gone set. Each has size at most three. As in the proof
of `twelve_retained`, the uncovered lights form a closed set in $H$
by `Kept.spread`. If nonempty, select a vertex there and intersect that
response's gone set with the uncovered set. The intersection is closed,
nonempty and has size at most four, hence exactly four by
[small_part](../WitnessOrder/Reach.lean). In the firm eleven-position
link $H\setminus\{b\}$ this gives a zero cut of size four against seven,
contrary to [Firm.exit_bound](../WitnessOrder/Cuts.lean).

Thus the three $B_b$ partition the lights into triples. A light in
$B_b$ can have neighbours only in that triple and at $b$, by spread
in each heavy selection. All light neighbours of $b$ are in its triple.
Remove a different heavy $c$. The four-set $B_b\cup\{b\}$ can meet the
rest only via the edge from $b$ to the last heavy. This again violates
`Firm.exit_bound`.

## The load at the smallest remaining support

With maximum degree eleven, the two alternatives in
[ratio_thirteen](../WitnessOrder/SharpDensity.lean) are
$24q\le26E$ or $69q+40\le77E$. At $q=24,E\le22$ there are
at most 107 edges and both inequalities fail. At $q=23$ this gives
only $E\ge22$. At equality both tests pass, $552\le572$ and
$1627\le1694$.

The following short calculation improves the latter bound on paper.
Write $L,N,T,B$ for counts at degrees 8 through 11. At $q=23,E=22$
there are 103 edges. Consider any light vertex and its eight-position
link. Use the [same seven charts](../order67_lean/lowerdensity/SmallData.lean)
as [FourTens](../WitnessOrder/FourTens.lean), justified by the small
census and the numbering argument in [SharpReceipts](../WitnessOrder/SharpReceipts.lean).

1. Suppose the set $S$ of [sources](../WitnessOrder/Recipients.lean)
   has size at most three. For each of the eight possible selections,
   `Responds.outcomes` gives [Lost](../WitnessOrder/Drop.lean), since
   `Kept.few` would require more than eight positions.
2. Let $Z$ be the missing set. It includes the selected position.
   Every survivor loses at most two link neighbours by `Stable.pay`.
   Only a source can lose any by `Stable.boundary`. Every missing
   source has weight at least two. The necessary loss inequality is
   $$
   136+14|Z|+4|Z\cap S|-\operatorname{mass}(Z)\le2e.
   $$
   Here 136 is the residual lower bound 120 plus twice eight, and
   internal edges in the mass count twice.
3. `light_masks()` checks all
   $7(1+8+28+56)=651$ chart/source pairs, trying all 255 nonempty
   missing masks. A pair must cover all eight selections, possibly
   with different masks. None works at 103 or 104 edges. Six work
   at 105, so this test alone cannot force four sources there.
4. Thus every light has at least four sources. Reverse the incidences
   by `total_price` with value one. [ten_four_clients](../WitnessOrder/ClientFive.lean)
   and [middle_clients](../WitnessOrder/SharpDebits.lean) imply
   $4L\le4T+6B$. But $L=T+2B+1$, a contradiction.

This gives a research floor of 24 at **both** orders. The argument at
23 still allows equality. For instance $(5,12,6,0)$ has $E=24$
and passes $4L\le4T$ and $4L+3N\le10T$. It is an arithmetic
profile, with no assertion that a graph realizes it.

### What the census retains

`python -B ReplayWitness93.py` prints every surviving degree vector
of the stated relaxation in the order $(L,N,T,B)$. In addition
to parity, the pooled envelope and the preceding tests, it uses these
necessary conditions.

* Through 107 edges, `sharp_eight_charge` gives at least 23 per
  light, or 24 if $N<5$. The total available is at most $28T+54B$.
* At 23, an eleven sees at least five lights by its load ceiling six.
  If it sees at least seven, apply the missing bill to seven lights.
  Mantel gives ordered mass at most 24, so the bill is at least
  $120+22+14\cdot7-24=216>214$. This forces retention and `eleven_heavy` gives at least
  five nonlights. With six or fewer lights this conclusion already
  holds. Thus such a vertex has at least four nines, at most one ten
  and no neighbouring eleven. A nine with no eleven neighbour has
  at least three tens by [nine_tens](../WitnessOrder/TightCuts.lean)
  through 105 edges. Its proof uses the degree bound only inside that
  link. At most $6B$ nines see an eleven.
* At 24, an eleven sees at least three lights by its load ceiling eight.
  Through 109 edges use `strong_receipt`, `ten_clients` and
  `middle_clients` to get $4L\le6T+12B$.
  [nine_loss](../WitnessOrder/Nine.lean) supplies a proper surviving
  set at every nine. It cannot be empty as the bill would be at least
  $120+18+14\cdot9-40=224$ by Mantel on the triangle-free link.
  Its cut is at least two by `fine_cut` or minimum link degree two
  for a singleton side. By `Stable.pay` the nine therefore sees at
  least two units, one per ten and two per eleven. Counting the
  ten and eleven incidences gives $4L+2N\le10T+22B$.

| Support | Excess in increasing order | Number of vectors at each excess |
|---|---|---|
| 23 | 24, 26, 28 | 18, 34, 11 |
| 24 | 24, 26, 28, 30, 32, 34 | 52, 61, 67, 65, 34, 2 |

At the smallest boundary $q=23,E=24$ the exact projected vectors have
$L=T+2B-1$ and $N=24-2T-3B$. For $B=0,1,2$, respectively, the
integer ranges for $T$ are 6–12, 4–8 and 2–7. These are necessary
counts. The projection does not solve the joint realization of the links.

## Further pointwise bounds on paper

The following two refinements use the same relabelling and actual
responses. `transfers()` checks only the per-degree transfer inequalities.
Here $t,u$ count sources at a light of degrees ten and at least eleven,
respectively. In both cases `Thin` gives `eight_survives`, so
`strong_receipt` gives $t+2u\ge4$. Count charges between sources and
clients using `total_price`.

**Order 25.** Assume $E\le20$, hence $e\le110$. A ten has at most
five clients. Repeat `ten_four_clients` starting with six clients.
For a heavy selection that loses the centre, `matching_charge` bounds
the mass of the clients and the selected heavy by twice the client count.
The bill is at least $120+20+14(c+1)+2-2c\ge228>220$. The retained
case gives the same contradiction as in that proof. The analogous
bounds for seven clients at an eleven and ten clients at a twelve
in `clients_force_keep` are 226 and 254. Thus `middle_clients` still
works here. The client caps for degrees 10–15 are $5,6,9,11,14,15$,
using `twelve_thirteen` for degree thirteen.

A light cannot have $(t,u)=(0,2)$. Select each source in turn. Each
actual survivor set is nonempty since an empty response costs at least
$136+112-24=224$. By `eight_cut` the set must contain the other
source, the only possible boundary vertex. A singleton also costs at
least 224. Indeed, for $h$ heavy positions the other seven positions
have load at least $h+1$, and ordered mass at most $12+2h$ by
[eight_load](../WitnessOrder/EightLoad.lean) and minimum link degree two.
All survivors except the one source are nines with no exits. Thus
each set has at least four vertices by minimum degree two and triangle
freeness. The intersection misses both sources and is closed, so it is
empty by `eight_cut`. The two sets partition the link with at most
one crossing edge, again impossible.

Pay 12 per ten client and 17 per higher client. Each light receives
at least 40. At degree $d\ge9$ the payment plus 40 is at most
$50(d-8)$, strictly less except possibly at a ten. Hence
$40q\le50E$. Equality would require only tens above degree eight,
so each light would receive at least 48. This rules out $E=20$.

**Order 26.** Assume $E\le18$, hence $e\le113$. Each vertex of
degree at least nine pays three to each adjacent light, and an extra
13, 26 or 29 per client at degrees 10, 11–12 or 13–15 respectively.
With $l$ adjacent lights and $c$ clients, the cost including 61
for the vertex itself is at most $88(d-8)$. Use `ten_clients`
($c\le6$), `eleven_clients` ($c\ge7\Rightarrow l\le7$), and
`twelve_thirteen` ($l\le d-2$). Reverse the ordinary light edges
with `cross_comm`. Each light gets at least $16t+29u$, enough for 61
except at $(0,2)$. In that case either a non-source heavy or a
source of degree at least thirteen supplies the missing three.
Otherwise [strict_eight](../WitnessOrder/Recipients.lean) requires
strictly more than six in the original fees, but two such sources
pay exactly six. Summing gives $61q\le88E$, whereas
$61\cdot26=1586>1584=88\cdot18$.

**Larger supports.** For $32\le q\le67$, one can also repeat
[slack_local](../Witness16/Pressure.lean) on 67 labels. Its
$E\le14$ assumption is used to get degree at most 22. Here the
direct bound 15 suffices for the same rate table. The screens there
apply to a K₄-free minimal witness. The [slack identity](../order67_lean/lowerdensity/Prices.lean)
and triangle rank give $760q\le1524E$. At $(q,E)=(32,16),(36,18)$
the entire slack budget is at most 72, below both 73 for a degree-ten
or larger vertex and 312 for an extra triangle. Then all degrees are
at most nine, triangles equal edges, and
[square_bound](../order67_lean/lowerdensity/Double.lean) gives the
impossible $2q\le3E$. With parity this yields at least 18 from 32
and at least 20 from 36. For $68\le q\le93$, where the relabelling
would fail, $14q\le48E$ already implies at least 20.

## Boundary for the next walk

The first new proof obligation concerns **23 supported vertices**.
One can certify the excess improvement here, or try to eliminate
order 23 entirely using the [stronger link test](Order93Links.md).
At 24 the two local arguments for degrees 12 and 13 are necessary
for this route. Neither order has been excluded in Lean.
If the paper floors are formalised, an antitone profile could use
24 through order 24, 22 at 25, 20 through 27 and 16 thereafter.
Without them, the direct consequences of the checked lemmas give
only 18 through order 27 and 16 thereafter after taking prefix minima.

[profile_suffix](../General94Walk.lean) takes an order parameter but
uses the fixed order-94 function `excessAt`. It needs a bound on every
witness, since the terminal support can be smaller than the live set.
The [endpoint](../Cap94/Endpoint.lean) would have to use order floor
23 and terminal comparison order $92-k$, with new prices and verification.
The incidence identity alone does not supply those prices.
