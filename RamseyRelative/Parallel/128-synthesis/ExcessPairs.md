# A Ramsey count across all compulsory pairs

The overlap of two pivot rows may itself force an orientation
obstruction. At Ramsey order most pairs in a large compulsory
unmarked set require more than a point protecting just that pair.
They require two distinct full exterior maxima and an odd path of
conflicts between them. The argument counts **all pairs in one
graph**, even when there are several excesses. A family shows why
restricting the new rows to old neighbours can lose a funded repair.

## 1. Opening two compulsory vertices

Let $O$ be four-clique-free, of order $M(c)+1$ with comparison
at $c$. Safety excludes triangles and bare edges (edges with no
common neighbour). Suppose at least one safe $(c+1)$-set exists
and let $P$ consist of $p\ge2$ unmarked vertices common to all
such sets. Unmarked means all incident edges are bare. Thus $P$
is independent and there is no larger safe set. One application
is the output of [ShoreRectangle](ShoreRectangle.md) when a
common set survives. We make no assumption that all outputs
have this property.

For distinct $x,y\in P$ put $B=O-\{x,y\}$. Its intrinsic and
ambient tests coincide because neither pivot tips any edge.
Its rank is at most $c$. Each safe $c$-set $S$ of $B$ meets
both old neighbourhoods, or adding just one pivot gives an
excess missing the other.

Replace the pivots by two adjacent sites with disjoint independent
rows in $B$. This is a repair at cap $c$ precisely when each row
hits every such $S$. Indeed all new edges are bare and at most
one site can be selected. A repair contradicts comparison. This
also shows that the $c$-sets exist, by taking empty rows.

First keep all exclusive neighbours on their old sides. Put
$K=N(x)\cap N(y)$ and assign each common point to exactly one
side. These assignments all preserve independence within rows.
For a $c$-set missing the exclusive neighbours of $x$, its
nonempty trace on $K$ requires an $x$ assignment, and similarly
for $y$. Insolubility forces two sets $S_x,S_y$ and a point $w$
with
$$
 S_x\cap(N(x)-K)=S_y\cap(N(y)-K)=\varnothing,\qquad
 S_x\cap S_y\cap K=\{w\}.                                       \tag{1}
$$
Indeed take a minimal insoluble family of labelled requirements.
Satisfy all except a chosen $x$ requirement, which is then
entirely assigned to $y$. Flipping any one of its points $w$
must break a $y$ requirement. Their intersection is exactly
$w$. Both labels occur since one label alone is satisfiable.
This gives a response for **every** point of each critical trace.

## 2. A path under every projection

Suppose $w$ also sees a third member of $P$. Neither witness
contains this member. Put $I=S_x\cap S_y$, $A=S_x-I$, $D=S_y-I$.
No point of $I-\{w\}$ sees either pivot, by (1).
For each forbidden clique in $S_x\cup S_y$ choose any single
edge between $A$ and $D$ in that clique. Such an edge exists
because each witness is safe. Use the resulting bipartite graph
on $A,D$, retaining isolated points.

**Under every such choice** a component meets both
$A\cap N(y)$ and $D\cap N(x)$. Otherwise flip the two shores
of individual components to put all neighbours of either pivot
outside $I$ on the first side. This works because all contacts
in $A$ see $y$ and all in $D$ see $x$, by (1).
Keep $I$ on both sides. The resulting two sets are safe since
each chosen edge splits. On the second side remove $w$ and
insert $x,y$. The result is still safe, and the two sizes now
sum to $2c+1$. But both miss the third compulsory neighbour,
so both have size at most $c$. This proves the assertion.

Consequently the two witnesses are distinct and give an odd
path from $y$ through $A,D$ to $x$. It avoids $w$ and closes
through $w$ to an odd cycle. No claim of inducedness is needed.
This argument permits triangle witnesses in the exterior and
does not replace separate choices by a common projection.

## 3. Counting low-degree exceptions and pricing the overlap

For $w\notin P$ write $d_w=|N(w)\cap P|$. For any integer $s\ge2$
all but at most
$$
               \sum_{d_w\le s}\binom{d_w}{2}
               \le (M(c)+1-p)\binom{s}{2}                       \tag{2}
$$
of the $\binom p2$ pairs have **only** common neighbours of
degree greater than $s$ into $P$. Indeed charge a bad pair to
one low-degree common neighbour. If the excess is unique,
no vertex inside it sees $P$, so one can replace the factor
$M(c)+1-p$ by $M(c)-c$. In particular when $p=\Omega(c)$,
any $s=o(\sqrt{\log c})$ with $s\ge2$ leaves a $1-o(1)$
fraction by the [classical Ramsey bound used in RankLoss](RankLoss.md).
An appropriately small constant times $\sqrt{\log c}$ leaves
a positive fraction. Every remaining pair has (1) and the
path conclusion. If there is no possible response of that
kind, the assignment test in Section 1 gives the funded repair.

Here is an additional simultaneous price. Fix any one excess
$E$ of size $c+1$. Write $U=S_x-E$, $V=S_y-E$, $i=|U\cap V|$,
and $L=E-S_x$, $R=E-S_y$. Since $w$ excludes all its $d_w$
neighbours in $P$, both witnesses replace at least $d_w-1$
points by exterior points, meaning $|U|,|V|\ge d_w-1$.
The actual set
$$
                 (U\cup V)\cup(E-(L\cup R))
$$
has size $c+g$ with $g=|L\cap R|-i-1\ge d_w-i-1$.
Every forbidden clique in it must meet both $U-V$ and $V-U$.
Project each arbitrarily to one such crossing edge. Every
projection has matching number at least $g$ when $g>0$.
Otherwise remove a minimum cover by König to obtain a safe
set larger than $c$ missing $x,y$. Thus for every good pair
in (2) the same witnesses have either at least $s/2$ common
points outside $E$ or a projected matching of size at least
$s/2$. This price is additional to the path, whose endpoints
need not be outside $E$.

## 4. When dropping incidences matters

Take $r\ge4$. Use independent $E=\{x,y,z_1,\ldots,z_r\}$,
a point $w$ seeing exactly $E$, and two independent lists
$a_i,b_i$ for $1\le i\le r$. Add
$$
          a_i y,\quad a_i z_i,\quad b_i x,\quad b_i z_i,
          \qquad a_i b_j\ (i\ne j).
$$
There are no triangles. With $c=r+1$, $E$ is the unique
excess. Indeed using $w$ excludes $E$, and the two lists
contribute at most $r$, with any mixed choice confined to
one index. Without $w$, using $k>0$ points of just one list
excludes $k+1$ points of $E$, and a mixed pair excludes three.

Open $x,y$. The size-$c$ exterior sets are $w$ with one
entire list, and each $\{a_i,b_i\}$ with all $z_j$ except
$z_i$. Indeed without $w$ a choice from a single list costs
one $z$ per point and the only possible mixed pair costs one
$z$ in total. The two sets through $w$ give (1) and their
projected crossing graph is the complete bipartite graph minus
a matching.

Even allowing the exclusive contacts to change owners, assigning
all old neighbours to the two joined sites fails. The list
graph is connected bipartite, so the lists must take opposite
colours. Whichever colour receives $w$, the other misses one
maximum. In fact even if omissions are allowed, using only
old neighbours fails. The row receiving $w$ must hit each
mixed maximum with $a_i$ or $b_i$, as no $z_j$ is an old
neighbour. Independence then forces an entire list. If neither
row receives $w$, the same argument applies to either row.

But the two disjoint independent rows
$$
             \{a_1,b_1,z_2,z_3\},\qquad
             \{a_2,b_2,z_1,z_4\}
$$
hit both list maxima and every mixed maximum, since at most
one $z$ is missing from the latter. This repairs at fixed
order by both dropping and introducing incidences.

This family tests a designated pair. It does not realize the
all-pairs condition at Ramsey order. Its order $3r+3$ is below
$M(r+1)+1$ by the four-point step and $M(3)=8$.
The open issue is whether the opposing witnesses can defeat
**arbitrary** disjoint hitting rows across all compulsory pairs,
or how to force a large compulsory set in the first place.
[Checks](excess_pairs.py) verify the family and the projection
argument on local examples.
