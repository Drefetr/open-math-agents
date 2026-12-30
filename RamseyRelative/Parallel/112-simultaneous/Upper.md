# 112 · The upper bound depends on which exterior is used

**Paper results.** The shared witness, minimum price rows, the two
unit costs, the safe cap and even the compulsory selections for **all**
legal independent-row extensions do not by themselves force the
proposed one-point cover. In §2 the lower bound on the same selection
is arbitrarily large. This is a local family, with no claim of first
failure or global mark minimality.

Section 1 gives a conditional one-point upper bound applicable to a
minimum-marked failure. It uses the freedom to change $G[D]$ before
forcing the selection. Section 3 proves this upper bound on the whole
family from §2. The remaining global question is whether the parity
and singleton obstructions in §1 can always be avoided.

## 1. An upper bound by making conflict pairs bare

Keep the hypotheses and conflict table of [README §1](README.md).
Fix the two length-three paths with common $q_0,q_1,z$. Use $s_u$
at 6 when in $W$, and reserve $f=s_x$ for the free row when in $W$.
The path interiors are in $W$ or $H$. For the shared witness one
may also put all points of $W\cap T_{q_0z}$ missing $N(A)$ except
$f$ at 6. They are independent, include the retained $s_u$ and
cost no further site. Write $S,U$ for the fixed additions to 6 and
12,14 as in [Supplement §1](Supplement.md), allowing any further
legal choices. Set
$$
 D_0=D\setminus(A\cup Q\cup S\cup U).
$$
Use a candidate $t\in L$ and a point $b\in (W\cap D_0)\setminus\{f\}$.
Omit $f$ in formulas when absent.

Take the original true conflicts for $a,t$ inside $D_0$ disjoint
from $\{b,f\}$. One can optionally restrict to those occurring in
an admissible selection of Supplement §1 **before imposing either**
$b$ or $f$ as a guard. The following hypotheses suffice.

1. There are no remaining singleton conflicts.
2. The remaining pair set $P$ can be exhausted by the rule below.

**Rule.** Start with $D$ carrying its original induced graph $D^*$.
Drop from $P$ any pair now bare. Choose an endpoint $c$ of a
remaining pair. In the graph on the current neighbours of $c$ in
$D^*$, consider just components containing a current partner of $c$
in $P$. Require each such component to be bipartite and all those
partners in that component to lie on one shore. Retain spokes to
that shore and erase spokes from $c$ to the opposite shore.
Recompute support and repeat. It suffices to exhibit one sequence.

**Upper bound.** After these edits, $b$ alone covers the true
conflicts of both quartets off $f$ on every admissible selection
intrinsically safe in the edited exterior. With the unrestricted
initial conflict set, admissibility is unnecessary for this conclusion
on subsets of $D_0$. In either case this contradicts minimum marks.

**Proof.** Each erased spoke was marked just before erasure. Every
lost triangle through $c$ has a retained spoke whose last witness
disappears, since all its witnesses lie in the opposite shore.
Therefore safety lifts to the preceding graph. No other edge is
erased in this step. In particular no target pair is erased, and
once bare it stays bare because subsequent erasures touch only
marked edges. Every step removes at least one target from further
consideration. At exhaustion no safe selection can contain a target
pair. This gives the asserted upper bound, using the **original**
conflicts for returning labels. An erased pair cannot simply be
ignored in a return test.

For clarity, the compulsory selection argument survives these changes.
Complete missing $B,H$ pairs having no common neighbour in the final
$D^*$, as in [Bare §5](../../JointRepair/Bare.md). No new triangle
arises. All rows used here add only points of $W$, and no site
contains both a $B$ and an $H$ contact. Site selections project
to safe sets before completion, then lift through the erasures.
All selected $B,H$ pairs have a common witness even in the original
$D$. No new marks were created, $yv$ is lost, and order is unchanged.
Thus [README §2](README.md) still forces an admissible selection
for every original independent free row $I\subseteq W\cap D_0$.
Use the same edited exterior each time.

The original conflicts that can occur for $t$ on these selections
are covered by $b,f$. If just one point suffices, guard it. If both
are needed and nonadjacent, guard both. Otherwise both see $t$ and
$bf$ is an edge. Guard $b$ and all partners of $f$ in the remaining
true private conflicts. They lie with $b$ in the independent
$T_{tf}$ in the original graph. No partner is in $B$ because $f$
and $B$ lie in the independent old $x$ row. The spoke $tf$ is
marked via $b$. This is the switch of [Supplement §2](Supplement.md)
and contradicts the compulsory private conflict. $\square$

**Residual quantifiers.** In a first failure, for every such choice
of fixed rows, $t,b$, with the singleton test passed, every maximal
sequence stops with nonempty $P$. At **each endpoint** of that
residue there is a current link component containing a remaining
partner and an odd cycle, or a bipartite component containing an
odd path between two remaining partners. All those tests use the
same terminal graph. This follows directly from the shore criterion.
In particular if the residual pairs are a matching, an odd cycle
is required at both ends of every edge, in components meeting the
corresponding partner. These are statements about links on $D^*$,
not about the ambient links of the roots.

## 2. A local obstruction of unbounded size on the original exterior

For any $m\ge6$ and $n_0\ge4m+16$ the following graph has order
$2n_0+6m+30$ and safe cap $C=n_0+4m+10$. It is a modification of
[GuardFamily §4](../../JointRepair/GuardFamily.md). The input
parameter $n_0$ is the size of an arm, not the host order.

### Construction

Take the rooted six-cycle $x,u,y,v,w,l$ and its hub $a$.
The following disjoint independent parts have exactly the indicated
root contacts, before adding the blocks below.

| Set | Size | Root contacts |
|---|---:|---|
| $Y,L$ | 4 each | $y,v,w$ and $v,w,l$ respectively |
| $p$ | 1 | $u,v,w$ |
| $H_0$ | 4 | $v,w$ |
| $q_0$ | 1 | $x,u$ |
| $q_1,q_2,q_3$ | 1 each | $x,u,y,l$ |
| $A$ | $n_0-1$ | $u,y$ |
| $s_u$ | 1 | $u$ |
| $B$ | $n_0$ | $x,l$ |
| $z,z',r$ | 1 each | none |

Write $Q=\{q_0,q_1,q_2,q_3\}$, $H=H_0\cup\{p\}$.
Partition $A$ into $A_0,A_1,A_2$ and singletons $i,j,k$.
Partition $B$ into $B_0,B_1,B_2$. Parts with indices 1 and 2
have size $m$. Write $A'=A_1\cup A_2$, $B'=B_1\cup B_2$.
Add these complete joins.

| Left | Right |
|---|---|
| $H_0$ | $(A\setminus A_1)\cup Q$ |
| $q_0$ | $A_1\cup B_1$ |
| $A_0$ | $B$ |
| $B_0$ | $(A\setminus A_0)\cup\{s_u\}$ |
| $Y\cup L$ | $A'\cup B'$ |
| $z,z'$ | $\{p,i,j,k\}\cup Q\cup A'\cup B'$ |
| $r$ | $\{p\}\cup Q\cup B_0$ |
| $s_u$ | $q_0,q_1,z$ |

Finally add three complete tripartite blocks with parts $c,d,e$
distinguished by subscripts. Parts have size one in the hub block
and $m$ in both other blocks. Each entry lists all external neighbours
of its part. Set $s_x=c_a$.

| Block | $c$ | $d$ | $e$ |
|---|---|---|---|
| $a$ | $x,a,q_0,q_1,z,A_2$ | $w,a,q_2,z',i$ | $q_3,z',j$ |
| $Y$ | $Y,z,z',A_1,q_1$ | $Y,z,z',A_2,q_2$ | $k,q_3$ |
| $L$ | $L,z,z',B_1,q_1,i$ | $L,z,z',B_2,q_2,j$ | $k,q_3$ |

There are no other edges. The executable check below verifies
clique exclusion, exact ambient prices and the bare joins used in
the proof on the graph with all parts nonempty. These local tests
extend to every parameter because changing a part size only
duplicates independent vertices with identical open neighbourhoods.
For minimum prices the three rows are precisely those in README §1.
The shared tips and bare $up$ are compulsory. Each exclusive
crossing partner covers its remaining link and is needed in cost
because that link contains an edge even after removing bare
contacts. Thus the unit costs persist under duplication.

Here $J=\varnothing$. The two paths start in $A_1,B_1$ respectively,
continue through $q_0,s_u$ or $q_0,s_x$ and end at $q_1$.
All their edges have witness $z$ in $D$. In fact
$W\cap T_{q_0z}=\{s_u,s_x\}$. The link of $p$ in $D$ has no
edges. Every point of $B\cup\{s_x\}$ has a common neighbour in
$D$ with $p$ and each point of $H_0$.

### Exact cap

Each block contributes at most two parts, giving $4m+2$ points.
The two arms $A\cup\{s_u\},B$ contribute at most $n_0$ by the
bare joins at $A_0,B_0$. The bare join $H_0,Q$ leaves at most
four. The remaining allowance is one point for $p$ and three for
roots and hub. Roots and hub together always give at most six.
Among $p,z,z',r$ at most three occur because $p$ excludes the
other three by bare edges. Thus a saving of 13 arm points pays
even eight private tips, two excess auxiliaries and three excess
roots.

If both arms occur, at most $4m+4$ arm points occur, saving at
least twelve, and $B'$ is hit, excluding all of $Y$ by bare edges.
If neither occurs the saving is immediate. If just the first arm
occurs with $H_0$ hit, only $s_u,A_1$ can remain there. If just
the second occurs without $B_0$, it contributes at most $2m$.
These cases all have enough saving.

With just the first arm and no $H_0$, any $L$ point excludes $A'$
by bare edges, saving $2m\ge 8+2$. Otherwise the at most six
points from $Y,z,z'$ cost $m$ if any is taken. Indeed either
$A_1$ or $A_2$ is missed or, by triangles, both $c_Y,d_Y$ are
missed, saving a part. With just the second arm and $B_0$ hit,
$r$ is absent. Use the same argument exchanging $Y,L$ and the
two indexed arms. These charges do not use the hub block. In the
first-arm case $r$ can use the $p$ allowance only when $Q$ is
missed since $r,Q$ is bare.

If neither $H_0$ nor $Q$ occurs, the four unused points cover
the root excess. If only $q_0$ occurs from $Q$, the other three
pay for it. Otherwise a hit on $Q$ forbids both $uy,xl$ in full.
In the remaining $H_0$ case $B$ is hit, forbidding $vw,xl$ in
full. Either way at most four roots and hub occur. With $p$ absent
the fourth is paid for by its unused allowance. With $p$ present
$u$ is absent and $vw$ cannot be taken in full. Four then requires
$a,x,y,w$, which excludes $c_a,d_a$ by triangles, saving one in
the hub block. This proves the upper bound.

### A single selection defeats every candidate for the chosen rows

Let $T'$ be all block points. Omit **any one part per block**,
leaving $K'$. The 27 sets
$$
 E=K'\cup B\cup H_0\cup\{p\}
$$
are intrinsically safe in $D$ and have size $C-3$. The within-block
edges have witnesses in the omitted parts. The joins from $B_1,B_2$
to $c_L,d_L$ have witness $z$. There are no further selected edges
and no selected triangle. Returning $y,l,v$ proves equality.
The two other orientations are also available. Omit $s_x,e_Y,e_L$
as the three parts, replace $H_0$ by $Q$ and either keep $B$ or
replace it by $A\cup\{s_u\}$. The same size and safety checks
are included below.

Every block point sees **both** $A$ and $Q$. Thus no block point
can be at site 6, 12 or 14 in any legal extension of the four
prescribed groups. Site 0 can meet at most one part of each block.
Omit those parts, choosing arbitrarily for untouched blocks. None
of 0,6,12,14 can see $B,H$ since each is adjacent to a site of
each corresponding group. Hence $E$ actually accepts the independent
list $0,6,12,14$, not just the common shield test. Its size with
these sites is $C+1$. This works for each legal extension separately.
For the path test with $s_x$ at 0 and 3, the omitted hub part is
$s_x$. The fixed $s_u$ is never selected.

On that **same** $E$ at least one of $c_a,d_a$ occurs, a singleton
conflict of the hub via $x$ or $w$. At least one of $c_L,d_L$
occurs. For every $t\in L$ its complete join to the corresponding
$B_1$ or $B_2$ is a supported link conflict family at $t$. A
bijection of the two parts gives $m$ disjoint pairs, disjoint
also from the hub singleton. Thus **even on this one selection**
the joint cover number is at least $m+1$ for every eligible $t$.
Every $s\in Y$ also has $2m$ bare contacts on $B'$. The selections
satisfy the common-witness condition, and are available against
every independent auxiliary guard since it too meets at most one
part of each block. This proves the obstruction without searching
through colourings or assuming a common row choice for candidates.

## 3. The upper bound on the edited exterior of the same family

Take $S=\{s_u\}$, $U=\varnothing$, $f=s_x$ and $b=d_a$. The hub
has only $s_x,d_a$ as contacts in $D$. Off $A,Q$ the true conflicts
at $t\in L$ are the three complete joins
$$
 B_1\!-\!c_L,\qquad c_L\!-\!d_L,\qquad d_L\!-\!B_2 .
$$
All spokes are marked. In $D$ process each member of $c_L$,
erasing its spokes to $z,z',e_L$. The other neighbours are
$B_1,q_1,i,d_L$. Both shores are independent and each erased
spoke is marked before erasure. Then process each member of $d_L$
erasing just its spokes to $z,z'$. Its remaining neighbours
$B_2,q_2,j,c_L,e_L$ are now independent. In particular the
$d_L,e_L$ spokes are already bare and are kept. These operations
are the shore rule of §1, retaining the conflict pairs and making
them bare. They are simultaneous for every $t\in L$. After this
edit all true surviving conflicts off $s_x$ are covered by the
one point $d_a$. Indeed the private quartet alone now works.

This family therefore cannot be minimum-marked under its cap,
quite apart from the order requirement. The unresolved implication
is from **global** first failure to an upper bound, possibly after
edits. The local lower bound of §2 concerns the original exterior
only. The example supplies no counterexample to Ramsey comparison.

## 4. Deterministic checks

Run from the repository root with Python 3.10 or later and assertions
enabled. [shared.py](shared.py) uses only the standard library and
the pinned JointRepair modules. The imported price routine tests all
smaller exclusive covers. The cap routine from
[guard.py](../../JointRepair/guard.py) branches on keeping or
discarding an entire class of equal open neighbourhoods in the
bare-pair and triangle constraints. The branching is exhaustive
since independent twins can be taken together whenever one is taken.
The two finite runs check the paper argument. No new Lean result
or numerical Ramsey certificate is used.

~~~text
python -B RamseyRelative/Parallel/112-simultaneous/shared.py
order 146 marks 951
cap 74 traces 29 joint lower bound 7
D marks 536 to 294 residual hub singleton 108
order 160 marks 1154
cap 82 traces 29 joint lower bound 8
D marks 691 to 374 residual hub singleton 116
~~~
