# Two starting colourings at excess 16

Here $H=33$ is original, $a=25$, $e=16$ and $q=D-e\le7$.
Use the previous [Early25](Early25.md) hypotheses, contacts,
and the notation $j=h-a_v$ for exterior marked degree.
Write $n_j$ for the number of highs with this exterior marked degree.

The following paired-colouring lemma improves the estimated surplus
over the three exterior selections. Its graph input has at most nine
vertices. The lemma is independent of the active graph.

## Two proper colourings

Every $K_4$-free graph of order at most nine has two proper four-colourings,
possibly the same, with both of the following properties.

1. Each connected triangle-free induced four-set misses a colour in at
   least one of the colourings.
2. On any triangle-free induced subset $S$ with five, six or seven
   vertices, form the three selections from either colouring by the
   three partitions of four colours into pairs. For each selection,
   find a smallest set of spokes from a new vertex to $S$ such that
   every triangle there uses one or two chosen edges. There is no
   coverage requirement on these spokes. Define $p$ as the summed
   minimum over the three selections minus $|S|$. The bounds on $p$
   are 1, 3, 4 for the respective sizes. At size six, $p\le2$ in at
   least one of the two colourings.

[ColourPair.cpp](ColourPair.cpp) generates graphs by adjoining every
possible last vertex with a triangle-free neighbourhood. A vector of
degree invariants only groups the isomorphism tests. The checker
accepts an isomorphism only after a bijection preserves every adjacency.
The counts at sizes one through nine are
1, 2, 4, 10, 29, 120, 685, 6431, 103164.

For each graph the search assigns colour classes in order of first use
and can stop at a successful pair. Each tried colouring is checked on
the required induced subsets. If a subset misses a colour, assigning
that colour to the new centre gives a covering triple of surplus zero.
For the other subsets of size five through seven, each chosen spoke
set must be independent within each side of its partition, and there
can be no edge across the sides among unchosen positions. The code
tries every spoke subset. It records as bad each connected four-set
using all four colours and each six-set with $p=3$. It finds two
colourings with disjoint bad lists for each graph.

## One random insertion order

Start on $I$ with a uniform choice between this pair of colourings.
Order the highs uniformly, independently. As usual, the number $u$
of earlier marked neighbours of a high is uniform from $s$ to $j$,
where $s$ counts marked neighbours in $I$. In every insertion that
has a later marked neighbour preserve coverage. The ordinary upper
costs $Q(u)$ are $0,0,0,0,2,2,3,5$.

* When exactly four neighbours are earlier and all are in $I$,
  the expected surplus is at most one, even with coverage. For a
  connected link use a missing colour in the successful colouring.
  For a disconnected link, each component has at most three positions,
  so choose a missing colour separately in each component.
* When $j=4$, the expected surplus is at most one. For $s=4$ this
  was just proved, and otherwise the only positive cost is $Q(4)=2$
  on a rank occurring with probability at most one half.
* When $j=5$ it is at most $3/2$. For $s=5$ use the five-set test,
  since there is no later marked neighbour. At $s=4$ average one
  and two. At smaller $s$ average the ordinary costs.
* When $j=6$ it is at most $5/2$. For $s=6$ use the six-set test,
  otherwise average the ordinary costs. The analogous bound at seven
  is four, as in Early25.

By linearity some simultaneous choice attains the deduction
$$
102n_4+51n_5+51n_6+102n_7
$$
in the [Triple](../upper/Triple.md) inequality. This calculation retains
the crossing allowance $174[q\ge5]$. Therefore coverage at an insertion
with no later marked neighbour is unnecessary even in the presence of
crossing edges.

## A separate selection from expensive starters

In the second construction, keep the $102n_7$ deduction of Early25.
Putting one high in a starter of order ten saves $102Q(j)$ at that
vertex in place of its previous deduction. Two highs with $j\ge4$
can start together with $I$ on eleven vertices. By
[Inactive](../../../order67_lower33/Inactive.md), there is a covering
triple on this graph with surplus at most one. Subsequent sevens still
save 102 each by the same rank argument, since both starting triples in
Inactive give surplus at most four for an all-starter seven-link.

Charge at most 116 for the single extra copy on the starter. Indeed
each starter high can count its edges to earlier positions as usual,
with nonnegative surplus $p$ and $p\le1\le Q(j)$. If the extra
copy is charged at a high, at most 102 of the nominal saving is lost.
If charged within $I$ the price is 116. For this construction the
required coverage on every exterior chord of a mixed triangle holds,
so use [CrossCoverage](../../../order67_lower33/CrossCoverage.md) and
remove the crossing allowance. The following deductions are **additional**
to $102n_7$ and apply only to this separate construction.

| Condition | Chosen highs | Additional deduction |
|---|---|---:|
| At least two sevens | Two sevens | 700 |
| One seven and at least one six | Seven and six | 598 |
| One seven and no six | Seven | 408 |
| No seven and at least two sixes | Two sixes | 496 |
| No seven, at most one six, some $j\ge4$ | A maximiser | 204 |

The rank deductions and the starter deductions come from different
comparisons. The prices impose their inequalities on the same original
profile. They do not add the two deductions on one comparison.

## Common improvements

Here $16\le D\le23$ so the number $P$ of active vertices with $b=5$
satisfies $2\le P\le21$. Each can be deleted, with $a_v=h=8$.
As in [Order67Lower33](../../../order67_lower33/Order67Lower33.md),
the term $42(5-t)$ at the deleted vertex can be averaged to deduct
$2\sum_{A,b=5}(5-t)$. At two or more sevens use also the separate
deduction $18(N_{13}-5)$ where $N_{13}$ counts pure thirteens.
At least $N_{13}-5$ keep degree thirteen. Each gives six extra units
in the pointwise degree floor over the old penalty 44, three times.

For the pure rows use only pure thirteen roots $x$. The demand toward
active outsiders is $2(25-r_x)$. Each such outsider has a bare contact
into $N(x)$ and each anchor supports at most one private contact.
A neighbour $y$ supplies at most $R_y=r_y+[r_y>0]$. Bound the sum
over bare first steps by the same splitting at $c$ as in the mixed
rows of Early25. The row ia2 is the reverse doubled-contact row with
exact $s$. As in [Incidence25](Incidence25.md), its closure deduction
is twice the marked crossing count to the opposite class.

The width bounds from EarlyWidth are $W\le1372$ generally and
$W\le1370$ if a seven exists. The latter uses the ordinary
order-ten starter with a seven and its extra 408 deduction.

## Exact replay

Run `python3 -B Sixteen.py` with g++ available and assertions enabled.
The table lists the largest corrected numerators at scale $10^8$ over
$D=16,\ldots,23$. Width tests are relative to $100\cdot1374$ and
$100\cdot1372$, respectively. The last four cases may impose only
the upper bounds on the six and seven counts, since their starter
deduction applies under the case hypotheses of the table above.

| Check | Largest corrected numerator |
|---|---:|
| EarlyThree | −10,518,063,867 |
| EarlyWidth | −12,822,102,807 |
| EarlyWidth with a seven | −7,578,060,511 |
| TwoSevens | −13,390,934,631,239 |
| SixPlural | −5,673,643,758 |
| SevenSix | −13,300,790,341 |
| SevenSingle | −2,250,640,843 |
| SixSparse | −8,676,415,349 |
