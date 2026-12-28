# Selecting the two rows after fixing an outside bipartite transversal

Use the [direct seven-site graph](../Private/Seven.md) with rows
$A,Y,A',U,V,W,T$ at $x,y,z,u,v,w,t$. On the fixed exterior
$J$ let $b=C-1$. Tops, near sets and lower traces are independent
sets of sizes $b,b-1,b-2$. Both anchors $A,A'$ hit all tops and
their union hits all near sets. Put $Z=P-(A\cup A')$. Fix independent
$Y,V\subseteq Z$ whose union hits every top, and independent $T$
off $Y$ hitting every top missed by $V$.

## 1. The exact residual test

A top missed by $Y$ is called active here. Seek a set
$K\subseteq P-(V\cup T)$ satisfying these conditions.

* $J[K]$ is bipartite.
* $K$ meets every top, every near set disjoint from at least one
  of $A,A',Y$, and **every lower trace in $Z$**.

The remaining test for this $K$ is a Boolean constraint on the
components of $J[K]$. Choose a reference bipartition in each
nontrivial component and one bit deciding whether to interchange
the two classes. For each active top ignore it if it meets an
isolated vertex of $J[K]$ or meets both classes of a component.
Otherwise take the list of reference colours on the components
it meets, one colour per component. After applying the interchanges,
this list must contain **both** colours. A one-entry list fails.

**Claim.** The direct graph with these fixed rows and $U\cup W=K$
admits a repair exactly when these constraints hold for some bits.

Indeed $U,W$ must be independent. Only isolated points of $J[K]$
can occur in both, and placing each isolate in both can only help.
Elsewhere a choice of the two rows is precisely a proper colouring,
hence a choice of the bits. Both rows must hit every active top.
These are exactly the displayed colour conditions. All other tests
are the ordinary hits above by [Seven §1](../Private/Seven.md#1-an-exact-three-rank-test).
In particular no colouring is demanded on lower traces.

Each active top contains at least two points of $K$, by deleting
one point and using the near test with $Y$. These points can be
in the same class of a single component. For lists of length two
the constraints are ordinary parity equations. For example, an
acyclic graph of such constraints, with one edge per list and no
other lists, always passes. Another sufficient condition, writing
$d_i$ for the lengths of all remaining lists, is
$\sum_i 2^{1-d_i}<1$. Independent fair interchanges fail each
list with probability $2^{1-d_i}$, so the union bound suffices.

Two pruning rules show where lower traces matter.

* If $Z\cap(V\cup T)$ contains a lower trace then no $K$ can work.
* Suppose only the lower tests remain and $Q\subseteq Z-K$ is
  a missed lower trace. Every point of $P-(K\cup Q)$ that can
  augment $Q$ lies in $A\cap A'$, and such a point requires
  $Q\cap Y\ne\varnothing$. Indeed the resulting near set must
  hit $A,A'$ and $Y$, and $Y$ misses both anchors. In particular
  for disjoint anchors the missed traces are maximal independent
  in $J[P-K]$.

## 2. An infinite obstruction even with arbitrary new anchors

For every $m\ge3$ blow up a four-vertex path into independent bags
$L,S,H,R$ of sizes $2,m,m,2$ in this order. Join consecutive bags
completely. This connected triangle-free exterior has $b=m+2$,
with precisely two tops
$$
                 I=L\cup H,\qquad I'=S\cup R.
$$
Every independent set lies in one of $I,I',L\cup R$. An independent
row hitting both tops must lie in $L\cup R$ and meet each endpoint
bag. Any anchor pair must exhaust $L\cup R$, since each
top must contain two distinct points of the union. Thus
$Z=S\cup H$ for every choice. It contains a bipartite transversal
but no independent transversal.

For abstract original rows take $A=D=\{l_1,r_1\}$ and
$A'=D'=\{l_2,r_2\}$, with $E=L\cup R$. The matching, top, joint
near and $E$ requirements of [Pivot](../Private/Pivot.md) hold.
Both shores are blocked. In fact these same anchors can pass
**every test except the lower one**. Choose
$$
 Y=\{s_1\},\quad V=\{h_1\},\quad
 T=\{s_2\},\quad U=A,\quad W=A'.
$$
Here $Y\cup V$ and $V\cup T$ hit both tops, and $K$ covers every
near set.

Yet **no** anchor choice works for all three ranks. By symmetry
$Y$ is a nonempty subset of $S$ and $V$ a nonempty subset of $H$.
The active top $I$ must meet both $U,W$. Every point of $S$ is
complete to $I$. Thus independence excludes all of $S$ from both
rows. Now $S$ itself is a lower trace in $Z$, of size $m=C-3$.
This argument allows arbitrary changes to all seven rows subject
to the anchor hypotheses.

## 3. Freeing one anchor repairs the same family

Keep exactly the same nine edges on the seven sites. The following
rows work for all $m\ge3$.

| Site | $x$ | $y$ | $z$ | $u$ | $v$ | $w$ | $t$ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Row | $s_1$ | $l_2r_2$ | $l_1r_1$ | $h_1$ | $s_2$ | $l_2r_1r_2$ | $h_2$ |

All rows are independent and adjacent rows disjoint. Row $x$ misses
$I$. For an independent set $F$ of sites and any
maximal independent exterior set $B$ let $d$ count the distinct
points of $B$ covered by the rows of $F$. The table gives the
maximum $|F|-d$ over all independent site sets of each size.

| $B$ | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: |
| $I$ | 1 | 1 | 1 | 1 |
| $I'$ | 1 | 1 | 1 | 1 |
| $L\cup R$ | 1 | 2 | 1 | 0 |

For the two tops, pairs pass since the sites missing each top
are adjacent. For triples use $xzu,xzw,xzt,xuw,yuw,zuw$ and for
the sole four-set use $xzuw$. These lists give the remaining
entries directly. Every independent exterior set is contained
in one of the three rows of this table. Adding $|B|$ to the
corresponding bound gives at most $m+3=C$, even at $m=3$.
Thus the anchored obstruction disappears with the same site
graph and the same induced exterior once $x$ is freed.

## 4. A host restriction on lower traces

In **either actual sign**, the vertices of exterior degree $b$
cannot contain a lower trace. Equivalently, every lower trace
has a point which is complete to **no** top.

Indeed $J$ is triangle-free of independence number at most $b$,
so the neighbourhood of any point $q$ of degree $b$ is a top.
Every original link row meets that neighbourhood and is independent,
so none contains $q$. The degree cap in the ambient K₄-free host
is $C=b+1$, since every neighbourhood is safe. Hence $q$ can see
at most one of the four link vertices in the host.

If $Q$ were a lower trace of such points, adjoin all four link
vertices. Their induced four-cycle has no triangle. A point of
$Q$ cannot close a triangle with two of them by the degree bound.
A triangle through one link vertex and two points of $Q$ would
have all three edges absent from the chosen sign, since $Q$ is
independent there and misses every link row. Such a triangle is
impossible in a signed terminal graph. The same argument excludes
triangles in $Q$. No bare edge occurs, since bare edges lie in
both signs. This gives a safe set of size $b-2+4=C+1$.

Consequently, a lower trace in a genuine host cannot be discarded
point by point through the elementary obstruction of §2, even
allowing a different active top for each point. The lemma does
not guarantee that a surviving point lies in an independent row
hitting all active tops simultaneously, or avoids $V\cup T$.
These constraints and the component colours in §1 still matter.

## Checks

Run `python3 -B RamseyRelative/Bipartite/selector.py` from the
repository root. At $m=3,4,5$ it checks all 49 ordered anchor
pairs, and respectively 98, 450 and 1,922 ordered outside pairs.
It also verifies the separate upper ranks, the table in §3, and
the full output graph, including preservation of the exterior.
