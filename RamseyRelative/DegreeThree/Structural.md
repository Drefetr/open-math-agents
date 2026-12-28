# One-side rigidity and a five-vertex obstruction

Let $H$ be triangle-free of order $N$ and cap $C=b+1$, with a
degree-three vertex $v$ and neighbours $x_1,x_2,x_3$. Set
$T=H-N[v]$ and $A_i=N(x_i)\cap V(T)$. A repair here means an
arbitrary triangle-free graph on $N+1$ vertices at the same cap.
We use no signing assumptions. Assume $b\ge2$.
If $\alpha(T)<b$, the disjoint union with a pentagon repairs $H$.
We treat $\alpha(T)=b$.

## A critical edge has two kinds of witnesses

Each $A_i$ is independent. Every maximum of $T$ hits at least two
of the three sets and every independent $(b-1)$-set hits their
union. Otherwise adjoining two or three available neighbours of
$v$ breaks the cap. These conditions suffice too, by separating
independent sets according to how many neighbours of $v$ occur.

If $H$ is edge-critical for independence, each $A_i$ misses some
maximum, witnessed by erasing $vx_i$. For $a\in A_i$, erasing
$x_i a$ gives an independent $(b+2)$-set containing $x_i,a$.
It omits $v$. With $i,j,k$ distinct the part in $T$ must be one
of the following.

* A maximum hitting $A_i$ only at $a$ and missing $A_j$ entirely,
  after possibly interchanging $j,k$. It must meet $A_k$.
* An independent $(b-1)$-set hitting $A_i$ only at $a$ and
  missing $A_j\cup A_k$.

In particular no point belongs to all three sets. A point shared
by two can only have a witness of the first kind. For a critical
graph with these rows each old edge incidence has to satisfy the
corresponding witness test, separately from the three hitting tests.

## At most one independent pair union, even counting repetitions

A candidate is an independent set in $T$ meeting every maximum.
If there are two different candidates, attach one new vertex with
either neighbourhood to get two different completions of order
$N-3$ at cap $b$. The [four-cycle argument](../Folding/Critical.md)
gives a repair. Thus in a failure there is at most one candidate
$P$. If present it is maximal independent and is an inclusion-minimal
transversal. In particular every $p\in P$ has a private maximum
intersecting $P$ only at $p$.

Suppose $P=A_1\cup A_2$ is independent. Put $U=T-P$ and
$X=A_3\setminus P$. The following facts are necessary in a failure.

1. $\alpha(U)=b-1$. Adjoin a vertex with neighbourhood $P$ to $T$.
   Every edge of the resulting graph must be critical by the
   four-cycle argument, so this vertex occurs in some maximum.
2. $X$ is an independent set hitting all $(b-1)$-sets of $U$ by
   the three-row condition. Thus $X$ is nonempty. Each private
   maximum for $p\in P$ uses a point of $X$ nonadjacent to $p$.
   As each point of $X$ has a neighbour in $P$ by maximality,
   $|X|\ge2$.
3. In particular neither other pair union can equal $P$, since
   both contain $X$. Neither can be a different independent
   candidate. Hence at least two of the three pairs of spokes
   through $v$ lie on pentagons, since an edge between $A_i,A_j$
   is precisely the connector for such a pentagon.
4. If $C\ge4$, then $|P|\ge4$. Adjoining a vertex with neighbourhood
   $X$ to $U$ yields order $N-3-|P|$ at cap $C-2$. Merge with a
   pentagon by two independent anchors, padding first if necessary
   as in [Credit](../Folding/Credit.md). This adds seven and repairs
   whenever $|P|\le3$.

In particular no point of $X$ can be isolated from
$A_1\cup A_2$, and each of the other two rows needs at least
one edge to $X$, since $P$ is independent. The conclusions about
two pentagons and $|X|$ do not require criticality of $H$.

## A distance test with several simultaneous repairs

Suppose a vertex $u$ is at distance at least four from $v$.
Adjoin two nonadjacent replacements for $v$, both inheriting its
old neighbourhood. Join the first also to $u$, the second also
to $N(u)$. This is triangle-free by the distance condition.
An independent set using just one replacement may map it to $v$.
One using both can replace them by $u,v$. This works at any
degree. In particular every unrepaired graph has diameter at most
three, since disconnected pairs also pass the test.

More generally take $t$ centres $v_i$ at distance at least four
from one fixed $u$ and at pairwise distances at least three.
Apply the same replacement at each centre, calling its two copies
$a_i,b_i$. Add edges $a_i b_j$ for $i<j$. The new vertices induce
a bipartite graph. Across an added edge the two old neighbourhoods
are disjoint by the distance conditions. Thus there is no triangle.
At most one pair may be used twice, so the replacements above give
an independent set of the same size in the old graph. This restores
$t$ vertices at the original cap.

## Five new vertices via weighted traces

Take an independent $Y$ in $T$. Adjoin a star with one leaf per
$y\in Y$ and one additional leaf. Join the leaf for $y$ to
$N_T(y)$, the extra leaf to $Y$, and the centre to no old vertices.
All leaf neighbourhoods in $T$ are independent. The resulting graph
has order $|T|+|Y|+2$ and independence number
$$
 \max\left(b+1,\max_{I\text{ independent in }T}
                        (|I|+|I\cap Y|)\right).
$$

Indeed an independent set containing the centre gains at most one.
If it contains the extra leaf, its old part avoids $Y$, and the
ordinary leaves used may be replaced by their names. Otherwise,
for old part $S$ and leaf names $L$, take $I=S\cup L$.
This is independent and $|S|+|L|=|I|+|S\cap L|$. Conversely
one can take any $I$ together with all the ordinary leaves named
in $I$, or the centre with a maximum. This proves equality.

In particular a triple $Y$ restores the debt if no pair in $Y$
lies in a common maximum and $Y$ lies in no independent $(b-1)$-set.
The latter test is essential to this construction. For longer debts
any eligible weighted set gains $|Y|-2$ relative to $H$.

## Sharp failure of all five-vertex replacements using only whole rows

Consider this narrower operation. Keep $T$, add an arbitrary
triangle-free graph $J$ on five new vertices and let each new
neighbourhood in $T$ be a union of whole rows $A_1,A_2,A_3$,
possibly empty. Even on a connected edge-critical input with an
independent pair union this operation can fail for **every** $J$.

Take $T$ to be the path $0,1,2,3$ and the disjoint edges $45,67$.
Use $A_1=\{0,4\}, A_2=\{3,6\}, A_3=\{5,7\}$. The old cap is
$b=4$ and $A_1\cup A_2$ is independent. Every maximum hits at
least two rows and every triple hits one. Every pair of rows
occurs as the exact rows hit by some maximum, and each single
row occurs alone on some independent triple. All these assertions
follow by taking an independent pair in the path and a choice on
each edge, or by direct enumeration in the control. Hence adding
the original claw gives cap five.

Let $S_i$ be the new vertices joined to row $i$. Each $S_i$ is
independent, and $S_3$ is disjoint from $S_1\cup S_2$ by the
two edges $45,67$. The triple witnesses require
$\alpha(J-S_i)\le2$ for each $i$. The pair witnesses require
$V(J)\setminus(S_i\cup S_j)$ to be a clique for each pair.

In particular $S_3$ is an independent subset of such a clique,
so $|S_3|\le1$. Both $S_1,S_2$ have size at most two as independent
sets in $J-S_3$. Each pair union has size at least three because
a clique in $J$ has size at most two. Thus the sizes are $2,2,1$.
Each of $S_1,S_2$ has at most one vertex outside the other, by
the clique condition with $S_3$. They meet in exactly one vertex.
Writing $S_1=\{a,c\}, S_2=\{b',c\}$ leaves one vertex $z$
outside all three sets. The two clique conditions involving $S_3$
force $z$ adjacent to both $a,b'$, so these are nonadjacent.
Consequently $a,b',c$ are independent in $J-S_3$, a contradiction.

The [control](structural.py) verifies edge criticality of the
twelve-vertex graph directly. It also checks that it is not blocked.
In fact $T$ admits two different independent transversals, for
example $\{0,3\}$ and $A_1\cup A_2$. Thus the obstruction only
concerns whole-row replacements and does not prevent a free repair.


## Independent controls

Run `python3 -B RamseyRelative/DegreeThree/structural.py` from the
repository root. On all 438 labelled triangle-free bases of orders
two through five, it checks 3,658 weighted star constructions and
183,978 admissible unordered triples of rows. The 72 critical
extensions are tested for the private witness conditions. The
twelve-vertex example rejects all 395,102 triangle-compatible
whole-row replacements. A nine-vertex path demonstrates the
simultaneous distance test with two centres.
