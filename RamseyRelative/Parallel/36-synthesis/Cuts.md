# Cut vertices and independent extensions of the path construction

These are paper proofs. The source numbers below refer to the pinned reports
in this synthesis. We obtain two further conclusions.

* In the setting of 28, **a cut avoided by all tops must isolate a single
  vertex on one side** if free direct repair fails. The same-component
  alternative left at the end of 28 §3 has an explicit solution when both
  components have at least two vertices. At a mixed cut the two graphs
  $K+h$ and $M$ defined below cannot both have independent transversals
  of their respective maxima.
* The family of 29 obstructs the repeated-anchor construction on all eight
  orders. **All eight direct constructions succeed with both anchors
  intact.** For the deletion of the site edge $xv$ the minimum last row
  has size one, using a real bare contact. Moreover the three exact gains
  of 34 for the earlier matching family also hold here for sufficiently
  large members, despite the forced path of high degree.

## 1. The cut test

Use one sign of one terminal signing in the alternating case. The exterior
$J$ is the induced side after removing the six boundary vertices. Let
$b=C-1$, $C\ge4$. Tops, nears and lowers are all independent sets of sizes
$b,b-1,b-2$ in $J$. The root gives $\alpha(J)\le b$. We use the following
hypotheses of 28.

* The old link rows on the two shores are independent top transversals.
  Each shore union hits the nears. Retained pairs across the shores have
  disjoint rows and form a perfect matching on the links.
* Outside each shore union there is a bipartite top transversal and no
  independent top transversal.

In particular $\alpha(J)=b$. All this survives restricting to the union of
the lowers, since every member of any of the three lists is contained in
that union. A repair there lifts by using no contacts on discarded labels.
Indeed on sites $x,y,z,u,v,w,t$ put the edges
$xy,yz,xv,zv,yt,uv,vw,wt,tu$. Rows must be independent and disjoint
at adjacent sites. The union over each independent pair, triple and
four-set must hit all tops, nears and lowers, respectively. This follows
by completing the site set with an independent exterior set. There is
no larger independent site set. Thus these tests are exact both before
and after restriction. All cuts in this section refer to the restriction.

The component argument of 24 Free §2, as sharpened in 34 Rows §§1–2,
needs only one of the outside bipartite hits for connectedness in a
failure. We keep both for the cut theorem. For a cut $h$ and components
$K_i$ of $J-h$ write $S_i=K_i\cap N(h)$, $K_i^0=K_i-S_i$,
$a_i=\alpha(K_i)$, $c_i=\alpha(K_i^0)$ and $\delta_i=a_i-c_i$.
The cut formula of 28 is exact because the maxima without and with $h$
are $\sum a_i$ and $1+\sum c_i$. Their product descriptions persist
at lower ranks by distributing the deficit among the pieces. In
particular $\sum\delta_i\le3$ since $h$ lies in a lower.

By 28 §§2–4, a cut in a failure leaves exactly two components. Either
both top types occur and the losses are $(1,0)$ up to exchange, or
no top contains $h$ and the losses are $(1,1)$. Assume the latter,
with both pieces $K,M$ nonsingletons. Write IT for an independent
transversal of the local maxima. We recall the reductions of 28 §3.

1. Every IT of either piece is a global IT since all tops omit $h$.
   Two disjoint ones in a piece suffice by the unused component argument
   of 28 §2. Two distinct intersecting ones there suffice by the
   two-centre argument of 24 Free §1, taking the other IT to be the
   neighbour set of $h$ in the other piece, and the distant point in
   that piece outside the neighbour set. Such a point exists since the
   piece is connected and nonsingleton and the neighbour set independent.
   We may therefore assume the unique ITs are $B=S_K$ and $D=S_M$.
2. A row hitting every product of maxima must hit every maximum in
   some piece. By matched disjointness, retained partners support
   different pieces, exactly one each. If a shore supported only one
   piece, its common IT would be disjoint from the opposite shore,
   contradicting independent blockage there. Each shore thus contains
   both $B,D$ in its union and neither row can take $h$.
3. In each reduced piece the extra contacts of that shore lie in a
   single row, by uniqueness on the full piece. Nears through $h$ are
   precisely $h$ plus products of reduced maxima. Thus some independent
   extra set $R$, say in $K^0$, hits all maxima there. A bipartite
   outside hit localizes to a transversal of the maxima of one of the
   full pieces, off its unique IT. If it localizes to $M$, the tuple
   of 28 §3 already gives a repair.

Suppose therefore that $Q_1,Q_2$ are disjoint independent sets of $K-B$
whose union hits the maxima of $K$. Take any $r\in M^0$. In site order
use
$$
 \boxed{(D\cup Q_1,\ B,\ R\cup N_M(r),\ B,\ \varnothing,\
                R\cup\{r\},\ D\cup Q_2).}
$$
All rows are independent by separation and triangle-freeness. On edges
from $y$ the opposite rows avoid $B$. On $wt,tu$ they avoid the last
row because $r\notin D$ and $Q_2$ avoids $R$. The remaining
edges use the empty row. Here we choose the outside hit of the very
shore providing $R$, so $Q_2\cap R=\varnothing$.

Without $h$, every independent pair covers $B,D$ or $N_M[r]$.
For triples and the four-set use these losses against the sum of the
two full maxima.

| Sites | Covered sets giving the losses |
|---|---|
| $xzu,xuw,zuw,yuw$ | $B,R$ together cost two in $K$ |
| $xzt$ | $Q_1\cup Q_2,D$ cost one per piece |
| $xzw$ | $D,N_M[r]$ cost two in $M$ |
| $xzuw$ | $B,R,D$ cost three |

Indeed avoiding $B$ leaves rank $a_K-1$ and avoiding $R$ as well drops
it again. Avoiding $D$ leaves $M^0$, where a miss of $N_M[r]$ gains $r$.
With $h$, the starting rank is already $b-1$. Every triple covers $R$,
and the four-set additionally covers $N_{M^0}[r]$. This proves all
the tests.

Thus a never-present cut in a failure has a pendant neighbour. The
pendant tests in 28 §3 and the mixed tests in 28 §5 remain necessary.
No transfer of independent sets across signs is used here.

### Mixed cuts with transversals on both pieces

There is a second reduction. Name the loss-one piece $K$ and the
neutral piece $M$. Put $H=J[K\cup\{h\}]$. We have
$\alpha(H)=a_K$, $\alpha(M^0)=a_M$, $b=a_K+a_M$.
**If both $H$ and $M$ admit ITs of their own maxima, there is a free
direct repair.** In particular this excludes the corresponding optional
bridges of 28 §5. Here we prove two constructions used in the reduction.

**Two disjoint ITs of $K$.** Suppose $K$ has disjoint ITs $E,F$ and
$M$ has an IT $B$ omitting some $f\in S_M$. We can arrange
$d\in F\cap S_K$, by swapping the two ITs or replacing one by $S_K$
if both miss it. Put $P=N_K(d)$ and $L=N_M(f)$. Use
$$
 (B,\ E,\ L,\ E\cup L,\ \{h\},\ (P-E)\cup\{f\},\ F).
$$
Both open neighbourhoods are independent, $F$ avoids $P$, and $E,F$
are disjoint. Separation now gives row independence and disjointness
on every site edge. Without $h$, each independent pair covers $E,F,B$
or $N_M[f]$. The triples $xzu,xzt,xuw$ cover $B$ and either $E$ or
$F$. The triple $xzw$ covers $B,N_M[f]$, two losses by gaining $f$
off $B$. Both $zuw,yuw$ cover $E,N_M[f]$. The four-set covers
$E,B,N_M[f]$.

With $h$, an independent pair containing $v$ hits it directly. The
others cover $B$, $L$, or $E\cup P$. Here $L$ costs one in $M^0$ by
gaining $f$ in $M$, and $E\cup P$ costs one in $K^0$ by gaining $d$
in $K$ off $E$. The four triples containing $x$ cover $B,L$, two
losses even in $M^0$ by gaining $f$ off $B$. The others cover
$E\cup P,L$. The four-set pays these two pieces with the extra $B$
loss. This construction requires neither an IT of $H$ nor a bipartite
outside hit.

**A bipartite hit on $K$.** Let $D$ be an IT of $H$ avoiding $h$ and
$B$ an IT of $M$ avoiding $S_M$. Suppose $Q_1,Q_2$ are disjoint
independent subsets of $K-D$ whose union hits all maxima of $K$.
Choose $f\in S_M$, $L=N_M(f)$, and use
$$
 (Q_1\cup L,\ D,\ Q_2\cup B,\ Q_1\cup\{f\},\
              D,\ B\cup\{h\},\ Q_2).
$$
The row containing $h$ is legal because $B$ avoids $S_M$.
All edges from $y,v$ have opposite rows disjoint from $D$.
The remaining edges $wt,tu$ pass by separation and the two colours.
Every pair covers $B,D$ or $N_M[f]$, all global top transversals.
Without $h$, the triples $xzu,xzt,xzw,zuw$ cover $B,Q_1\cup Q_2$.
The triple $xuw$ covers $B,N_M[f]$ and $yuw$ covers $B,D$.
The four-set covers $B,N_M[f],Q_1\cup Q_2$. With $h$, only $xzu,xzt$
remain among triples and there is no four-set to test. Both triples
cover $B,L$, costing two on $M^0$ as above.

**Combining the constructions.** Suppose both $H$ and $M$ have ITs.
By tests 1–3 of 28 §5 we may assume that each is unique, say $D,B$,
that $B$ avoids $S_M$, and that no IT of $M^0$ avoids $B$.
By the first construction $K$ has no disjoint ITs in a failure.
Consequently $h\notin D$, since otherwise $D-\{h\}$ and $S_K$
would be disjoint ITs of $K$.

In the column omitting $h$ each retained pair supports $K$ and $M$
in opposite orders, since neither piece has disjoint ITs. The row
supporting $M$ contains $B$. Its partner must support $H$. Otherwise
it misses a maximum of $H$ containing $h$, so to hit all tops through
$h$ it must hit every maximum of $M^0$, disjointly from $B$.
This was excluded. Thus each retained pair contains $D$ on one side
and $B$ on the other. If either shore had the same support twice, the
common IT would be outside the other shore, contradicting blockage.
Both shore unions therefore contain $B,D$.

Localize a shore's outside bipartite hit in the column omitting $h$.
Support on $K$ gives the second construction. Support on $M$ gives
a bipartite transversal $Q_1\cup Q_2$ of the maxima of $M$ off $B$.
Use the disconnected construction of 24 Free §2 on $H+M$ with rows
$$
 (D\cup Q_1,\ B,\ D\cup Q_2,\ N_M(s),\ \varnothing,\ \{s\},\ D),
$$
choosing $s\in M-B$ outside the two colours if possible, otherwise
adjacent to $B$. Restoring the edges $hS_M$ leaves these rows independent
since none uses $h$, and can only shrink the possible completions.
This finishes the proof.

The mixed case therefore requires at least one of $H,M$ to lack an
IT, in addition to the surviving tests of 28 §5. These are conditions
on one sign and one fixed exterior.

## 2. Cross-test of 29 on the direct sites

Use exactly 29 Construction §§1–5, on one of its two signs $s$. Write
$o,p$ for the root pair. For any of the eight orders let $i,j$ be the
ordered links of the chosen shore and $A=L_i^s,A'=L_j^s$ their rows.
Use $P$ for the exterior labels, $Q$ for the 60-point bare path,
$F_l$ for the four pools indexed by links $l$, and $W_l$ for the
private extra pair at $l$. In these parameters $q=2^a$ with $a\ge96$,
$n=54000q^2$, $b=2n+33+1711$, $C=b+1$.

The following consequences of the construction are useful for comparing
the different templates on the **same** signing.

* Every top meets $Q$ and contains both full pools of one shore.
  Off either shore the singleton top projections force every point
  of $Q$ into any outside hit.
* Any near or lower in the shore case omits at most two points of
  those pools together. In the link case at $l$ it omits at most
  one point of $F_l$. This follows from the unspent pool losses in
  29 Construction §§2,5. At the near rank in the link case the trace
  consists of $L_l^s$ and one endpoint of each edge of the matching
  $H_l^s\cup W_l$, with all choices allowed. The matching misses both
  shore rows, and is anticomplete to $L_l^s$ on this sign.
* Points of the four pools in the special cell $(0,0)$ are jointly
  independent and miss $Q$ and all $W_l$ by construction. They have
  no prescribed edges in the exterior and no added edge inside that
  cell. A pool point has precisely its own link as boundary contact.

For repeated-anchor packing, every matching endpoint sees two path
vertices at distance three, so no bipartite outside hit can use it.
An independent row off $A$ misses some endpoint of each matching edge
at $i$. Choosing those endpoints gives a near with $A$ missed both
by the outside hit and by the proposed row. This checks the obstruction
of 29 even allowing a variable third anchor in the unequal exclusions
test with $uvr_0$ still required. Its central restriction is that the
last row must avoid $A$.

**Direct repair.** In the order of §1 set $X=A,Z=A'$ and take $Y,V$
to be the two path colours. For $U=W$ take three special-cell points
of each pool. Take another three per pool, disjoint from these, for $T$.
These are independent rows with disjointness on every required edge.
A pair uses an anchor or a pool row or the two path colours. Every
triple uses a pool row, as does the four-set. Each pool row alone hits
every trace in all three lists. This proves direct repair on all eight
orders with the original nine edges.

**Deleting $xv$.** Keep $X,Z,U,W$, set $Y=\varnothing$, and let $V$
take two fresh points per pool except $F_j$, which it omits. Take $T$
to be the distinguished point of $S_j$ adjacent to $p$ in 29. This
uses a real bare incidence. The $V$ row avoids $Z,U,W$ and hits all
tops and all nears except possibly the link case at $j$. There $T$
hits since the entire $L_j^s$ occurs. Each pair has an anchor or
$U,W,V$. Triples avoiding $U,W$ are $xzt$ and $xvt$, paid by
the shore and $V\cup T$ respectively. The only four-set is unchanged.

Conversely, with $T$ empty and these two anchors fixed, $V$ must still
avoid $A'$ and be independent. At $j$ choose a missed matching endpoint
per edge. The near consisting of these points and $A'$ misses $A$ also,
since a shore has disjoint rows in this family. It violates the $xvt$
test. Thus the minimum $|T|$ after this edge deletion is exactly one.

## 3. Exact induced gains on the same path family

Consider adding $t$ mutually independent vertices while keeping the
**entire** old side induced and the result triangle-free of independence
number at most $C$. Common rows use identical new incidences on both
signs. We prove the following optima for all sufficiently large members
of 29.

| New contacts allowed | Maximum $t$ |
|---|---:|
| Exterior only, even on both signs with identical rows | $C-3$ |
| Whole old side, identical rows on both signs | $C-2$ |
| Whole old side, one fixed sign | $C$ |

The argument extends 34 §1. The path has degree of order $n$ at some
points and the remaining maximum degree is larger than in that proof,
so we give the sampling and repair details.

### Upper bounds

With exterior contacts only, $p$ and a whole shore can join every new
vertex. For common rows suppose one contains link $i$. It must omit $o$
by the sign retaining $oi$. Take the sign omitting $oi$, hence also
$o\bar i$ where $\bar i$ is the mate. This row must miss $L_i^s$ and
cannot take both ends of a matching edge at $i$. Choose missed endpoints
as before. The resulting near with $o,\bar i$ is an independent old
$C$-set, forcing $\bar i$ into the row. But now the row avoids both shore
rows, and the planted tops with $o$ force the entire path into it.
This contradicts independence. Hence a whole shore can join all new
vertices, giving $t\le C-2$. The last bound $t\le C$ is immediate.

### Sampling away from the path

Put $P_0=P-Q$ and $m=\lfloor n/10000\rfloor$. The ambient graph on
$P_0$ has order $O(n)$ and maximum degree $\Delta=O(\sqrt n)$.
Prescribed edges are within a bounded cell and added edges use at most
$q-1$ neighbouring coordinates of multiplicity at most $10^6$ each.

For $2n+O(1)$ ordinary new vertices, choose rows in $P_0$ independent
in the ambient graph, with these properties.

1. Each set of $1\le d\le m$ ordinary vertices sees at least $1024d$
   distinct points in **each** pool.
2. Each set of $1\le u\le m$ labels of $P_0$ sees at least $4u$
   distinct ordinary vertices.
3. Between any $m$ ordinary vertices and $m$ points of $P_0$ there is
   an incidence.

We may forbid the four distinguished contacts of $p$ in one prescribed
row. Sample all remaining incidences independently with probability
$\rho=n^{-19/20}$. Excluding an arbitrary $1024d$ targets in property 1
or $4u$ in property 2, the remaining means are respectively
$\Omega(d n^{1/20})$ and $\Omega(u n^{1/20})$. For source size $v$
there are $\exp(O(v\log n))$ choices of sources and excluded targets.
In property 3 the mean is $\Omega(n^{21/20})$ against $\exp(O(n))$
choices. The binomial lower tail and a union bound therefore leave
at least half the means simultaneously with probability tending to one.

A conflict is an old edge whose ends occur in a single sampled row.
If more than four points of a row are in conflicts, these edges
contain a forest of three edges. Indeed a spanning forest on the
nonisolated points has at least half as many edges as points.
For $c=1,2,3$ the number of such forests with $c$ components is
$O(n^c\Delta^3)$, by choosing roots then adding three tree edges.
The probability for a given row is bounded by
$$
 \sum_{c=1}^3 O(n^c\Delta^3\rho^{c+3})=O(n^{-6/5}).
$$
For a given label the probability of a conflict at it in three
different rows is $O((n\Delta\rho^2)^3)=O(n^{-6/5})$. Both bounds
survive the union over $O(n)$ choices. Erasing both ends of every
conflict thus costs at most four incidences per row and two per
label. The counts outside every excluded target set remain positive,
proving the three properties.

### Adding special rows

In all three constructions allocate four new vertices to each path
point, each taking just that point and eight points of each pool.
In all special rows choose pool contacts in the special cell, distinct
across these rows. The 54,000 points per pool there suffice. Ordinary
rows may overlap these choices.

* For exterior contacts take $C-3$ new vertices in total, the rest
  ordinary.
* For common contacts take $C-2$ in total. Add $o$ to one ordinary row
  and $p$ to a different ordinary row sampled with the four exclusions.
* For one sign take $C$ in total, with six further special vertices,
  one per old boundary vertex. The rows for $o,p$ take their respective
  point and eight points per pool. For a link $i$ write $c'$ for its
  retained opposite partner and $c$ for the other opposite link.
  Its row takes $i$, also $o$ if $oi$ is absent on this sign, the
  endpoint of $W_i$ attached to $c$, and eight points per pool
  except $F_i$.

The old contacts in each row are independent by the cell and boundary
properties above. The new vertices are mutually independent, proving
triangle-freeness.

### Independence check

Consider an independent set with $\ell\ge1$ new vertices and exterior
part $I$. It takes at most three old boundary vertices by the perfect
matching. With $I$ empty, in the common case a boundary triple must
take $o$ or $p$, excluding one new vertex. In the single-sign case
each selected boundary point excludes its own special vertex.
These give the cap, as does the immediate exterior-only count.
When $I\ne\varnothing$ and $|I\cap P_0|\le m$, property 2 and the
separate path allocations exclude at least $4|I|\ge |I|+3$ new vertices.

Otherwise fewer than $m$ ordinary vertices occur by property 3, so
$\ell\le m+246$. The cap is immediate for $|I|\le b-.01n$.
Above this threshold 29 Construction §5 still forces one of the two
full cases. Indeed the proper-list bound there is
$n+r+2(d_0+6)+.01n<b-.01n$ where $d_0=54q^2$ and
$r=n-n/4-d_0+11$. If $d\ge1$ ordinary vertices occur, every pool
loses at least $1024d\ge4\ell$ points. With special vertices alone
and $\ell\ge2$ each pool loses at least $8(\ell-1)\ge4\ell$.
A lone special vertex other than a link row also suffices.
In the shore case of 29, with $j$ exterior outsiders, we obtain
$$
 |I|\le b+j-\max(10j,4\ell)\le b-3\ell.
$$
In the link case omission of pool points is an unspent loss giving
$|I|\le b-1-4\ell$. Both bounds imply $|I|+3+\ell\le C$.

Only a lone special vertex at $i$ remains. It suffices to exclude an
old $C$-set avoiding that row. Such a set requires $|I|\ge b-2$,
so the pool hits force the link case at $i$. We need the equality
description of 29 one place below the near rank. Here are the details.

1. The estimate $b-1-9j-4u$ of 29 Construction §5 excludes all
   outsiders and wrong private pairs. The dominant private sign must
   be the chosen sign. Otherwise each of $2(d_0+6)$ guarded groups
   contributes at most two against its budget of three, and even
   all $d_0+6$ extra contacts cannot compensate to within one.
2. The unspent loss of half the missing helper count gives at most
   two missing helpers. Every opposite contact sees four helpers on
   this sign, hence none occurs. The trace now uses $L_i^s$ and one
   place per matching edge, with at most one place or row point lost.
3. The opposite link $c$ has two distinct contacts in $L_i^s$, one
   in each shore's core. In the small column for the opposite index,
   the core point of state $s$ has the two retained spokes because
   $ic$ has sign $1-s$. Thus $c$ cannot occur even with one loss.
   Also $i$ is excluded by the new row. The root and $\bar i$ cannot
   both occur since their edge remains or the new row takes $o$.
4. At size $b-1$ the distinguished contact excludes $p$ and the
   forced endpoint of $W_i$ excludes $c'$ since the other endpoint
   is in the new row. At most one old boundary point can join.
   At size $b-2$ a boundary triple would have to be $p,\bar i,c'$.
   This requires losing both the distinguished point and the $W_i$
   place, impossible.

This proves all three optima. The added graphs are triangle-free
comparisons. The argument does not assert a new ambient signing, a
live deletion in the original example, or a uniform extension for
arbitrary blocked hosts.
