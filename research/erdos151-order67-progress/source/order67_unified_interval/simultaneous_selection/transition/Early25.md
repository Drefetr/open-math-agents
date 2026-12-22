# Excluding e = 18 at active order 25

Use the hypotheses of [Order25](Order25.md). With 33 original highs,
a noncolourable obstruction of active order 25 must satisfy **e ≤ 16**.
Indeed [Order25](Order25.md) gives $e\le18$, while
[Incidence25](Incidence25.md) excludes the three cases at 18 with
$D-e\ge8$. Here we exclude the eight smaller debts.

## Upper bounds on the neighbours

Use the [exact split](Incidence25.md) and its notation with
$R_y=r_y+[r_y>0]$, $j_y=h_y-a_y$ and $j_y-s_y$ marked high neighbours.
For a high root the summed and grouped rows now use this exact number,
including in the slackH budget from Order24. As before,
for a root with an active neighbour no further deletion is needed.
Every active vertex deletion terminates at these excesses. With no
active neighbour retain the Order25 charge of eighteen.

No active vertex has thirteen neighbours in $A$. If it did, its
neighbourhood would be a safe thirteen-set of active vertices. Every
exterior vertex must meet this set, and a single contact must be bare.
At most one single is possible per neighbour by replacing it with two
such singles. They would be nonadjacent by bareness. Thus at least
$2\cdot42-13=71$ edges must run from this neighbourhood to the exterior.
Each neighbour already has eight internal marked neighbours, leaving
at most $13\cdot5=65$ edges.

## Additional contact direction

Write $H^*$ for the highs with a positive marked degree. At a root
$x\in H^*$ consider endpoints in $A$. The doubled nonisolated contact
bound of [Incidence25](Incidence25.md) gives the demand
$$
 B_x=\max(0,2(25-r_x-a_x)-[d_x<13]\lfloor g_x/2\rfloor)+a_x.
$$
Here we divide the doubled inequality by two and round up. The last
$a_x$ pays for marked paths landing at adjacent active endpoints.
A bare first step to $y$ can supply at most $R_y$, including the
supplement for one private user. A marked first step can supply at
most $R_y+a_y$. The total over marked first steps is thus at most
$\sum_y(j_y-s_y)(R_y+a_y)$, since any high with a marked edge is mixed.

For bare first steps to active $y$ allow $t_yR_y$ in total.
For other $y$ split off $t_y(R_y-c)_+$, then at each directed bare
edge $xy$ with $x\in H^*$ and $y\notin A$ add
$\min(c,b_y-t_y+[b_y>t_y])$.
This bounds the sum of the demands, for each $c$ separately.
It gives the mix rows. All coefficients remain affine in $s_y$.

## Random order after seeding

Apply [Triple](../upper/Triple.md) at $q\le7$.
When the starter consists of the inactive lows and at most one high,
use a proper four-colouring on its at most ten vertices.
Afterwards order the remaining highs uniformly at random.

Each high of exterior marked degree seven outside the starter gains
at least 102 in expectation from the surplus estimate of
[Order67Lower33](../../../order67_lower33/Order67Lower33.md).
In fact if all seven neighbours are in the starter,
[Inactive](../../../order67_lower33/Inactive.md) gives surplus at most
four. Otherwise the earlier-neighbour count is uniform on
$\ell,\ldots,7$ with $\ell\le6$. The last two costs are 3 and 5,
and every earlier cost is at most 2. The expected cost is therefore
at most four, giving the stated improvement from $Q(7)=5$.
By linearity one order realises the summed gain.

EarlyWidth starts on the inactive lows and uses this deduction
of $102 n_7$ where $n_7$ counts these highs. It yields $W<1368$
and hence $W\le1366$. Separate the following cases.

* If all high exterior marked degrees are at most three, use EarlyThree.
* If the maximum is four through six, put one maximiser in the starter.
  The gain is at least $102Q(4)=204$. Use EarlySix.
* If the maximum is seven, put one seven in the starter. It saves
  510 instead of 102. The other sevens still save 102 apiece as above.
  Use EarlySeven with the single combined deduction $408+102n_7$.

Each selection is compatible with the original profile and independent
of the colourings used in the other comparison rows.

## Integer check

Run `python3 -B Incidence25.py` and `python3 -B Early25.py`.
The latter reads the incidence table and checks the other eight cuts
by the integer verifier. The following corrected numerators are at
scale $10^8$. The width price is relative to $100\cdot1368$.

| Price | Largest corrected numerator |
|---|---:|
| EarlyThree | −40,987,126,227 |
| EarlyWidth | −11,886,895,636 |
| EarlySix | −8,933,547,021 |
| EarlySeven | −6,808,478,828 |
