# Free direct rows at a cut vertex

**Theorem.** Fix one sign with the two outside bipartite transversals
and the two independent blockages below. Induce the exterior on the
union of its lower traces. If free direct repair fails on this sign,
the restriction is connected and **every cut vertex separates it into
exactly two components**. No cut vertex belongs to every top.
In particular the tree of blocks and cut vertices has no branching
at a cut vertex. A block itself may have several cut vertices.

More precisely, a cut remaining in a failure must satisfy one of
the following two tests, with the losses defined in §1.

| Top types | Necessary losses on the two components | Further restrictions |
|---|---|---|
| No top through the cut | $(1,1)$ | §3, including a restriction on which component supports the outside set |
| Both types | $(1,0)$ | §§4–5, including the pendant and bridge tests |

This leaves the two-component implication open. I have neither a
universal 2-connectivity theorem nor a signed obstruction to all
free assignments. The theorem and reductions are paper arguments.
The finite control in §6 realizes a mixed cut on a genuine signing.

## 1. Exact ranks

Use the [alternating boundary](../../Alternating/Split.md) and
[seven sites](../../Private/Seven.md) at safe cap $C\ge4$ in a finite
$K_4$-free host. Marking is ambient. On the terminal set of order $N$
use one good signing, keeping bare edges in both sides. Remove the
root, its bare neighbour and its four alternating link neighbours.
Write $J$ for the chosen triangle-free exterior, $b=C-1$. Tops, nears
and lowers are **all** independent sets of orders $b,b-1,b-2$.
The old independent rows $A,A'$ and $D,D'$ hit the tops, their two
shore unions each hit every near, and the retained pairs $AD',A'D$
have disjoint rows. These follow from the old safe insertions and
triangle tests in Split. No hypothesis about the bare neighbour's
row, criticality, saturation or contact counts is needed.

For each shore the complement of its original union contains a
bipartite top transversal and contains no independent one. Thus tops
exist (otherwise the empty set works) and $\alpha(J)=b$ by insertion
of the root. Restrict to the union of lowers, intersecting all rows and
outside sets with it. Every element of a top or near occurs in a lower
because $b-2\ge1$. The three lists are unchanged. Any independent
outside hit on the restriction would still work before restriction.
Keep the name $J$ for the restriction and put no new site contacts on
discarded points when lifting. By [24, Free §2](../24-synthesis/Free.md)
we may assume $J$ connected. Its order is at least $b\ge3$. In fact
a connected graph on three vertices cannot have independence three.
Thus no convention on one- or two-vertex blocks can affect the
2-connectivity question.

Let $K_i$ be the components of $J-h$ for a cut vertex $h$. Put
$S_i=K_i\cap N_J(h)$, $K_i^0=K_i-S_i$ (identifying pieces with
their vertex sets), and
$$
 a_i=\alpha(K_i),\quad c_i=\alpha(K_i^0),\quad
 \delta_i=a_i-c_i,\quad a=\sum_i a_i,\quad \delta=\sum_i\delta_i.
$$
Each $S_i$ is nonempty and independent. The exact identity is
$$
 b=\max(a,1+\sum_i c_i)=\max(a,1+a-\delta).
$$
A trace of size $b-j$, $j=0,1,2$, avoiding $h$ is a product of local
independent sets of sizes $a_i-e_i$. One through $h$ is $h$ together
with a product on $K_i^0$ of sizes $c_i-e_i$. Sum the nonnegative
$e_i$ as follows, always bounding them by their local maxima.

| $\delta$ | Without $h$, for $j=0,1,2$ | With $h$, for $j=0,1,2$ |
|---|---|---|
| 0 | –, 0, 1 | 0, 1, 2 |
| 1 | 0, 1, 2 | 0, 1, 2 |
| 2 | 0, 1, 2 | –, 0, 1 |
| 3 | 0, 1, 2 | –, –, 0 |

A dash means negative required loss. Larger $\delta$ would omit $h$
from every lower. This decomposition also gives an exact local check
for **any** proposed union $L$ of rows. In the chosen column compute
the sum of the drops in local maxima upon deleting $L$. The union
hits the entire entry iff this sum exceeds the entry, or the trace
uses $h\in L$. This follows by combining local maxima and taking
subsets. In particular for each top type at loss zero, a transversal
must meet every local maximum on at least one piece, unless paid
by $h$ itself. Say it *supports* that piece. This applies separately
to each old row and each outside bipartite set. The supports need
not coincide between columns. Restricting preserves independence,
bipartiteness, matched disjointness and outside location. A local
hit can be used globally only after checking both top types.

Use site order $x,y,z,u,v,w,t$, rows $X,Y,Z,U,V,W,T$ ($Z$ denotes
the new row at $z$), and the nine edges
$xy,yz,xv,zv,yt,uv,vw,wt,tu$. A tuple has independent rows disjoint
along those edges. Every independent pair must cover a top transversal.
The triples
$$
 xzu,\quad xzt,\quad xzw,\quad xuw,\quad zuw,\quad yuw
$$
must hit the nears, and $xzuw$ the lowers. These are exact since a
site set $I$ has maximum completion $|I|+\alpha(J-\bigcup_{i\in I}R_i)$,
and no site set of size five is independent. Thus success gives a
triangle-free graph on $N+1$ vertices at cap $C$ with the original
exterior induced. Only the old graph uses safety.

## 2. Two ways to use separation

Write IT for an independent transversal of the specified maxima.
A global IT hits every top. Neighbourhoods without a subscript
are in $J$. In row formulas a single point denotes its singleton.

**Distance test** ([14 §4](https://github.com/Drefetr/open-math-agents/blob/6bd3994f5518cca5f34205db44e5f6a140adb749/RamseyRelative/Parallel/14-fourrows/README.md)).
For disjoint global ITs $B,D$ and a point $f$ outside them at distance
at least three from $B$ and at least two from $D$, use $q\in B$ and
$$
 (D\cup\{f\},B,N(f),B\cup N(f),\varnothing,
       \{f\}\cup(N(q)-D),D).
$$
Distances give independence and edge disjointness. Pairs use $B,D$
or $N[f]$, triples cover $N[f]$ and a transversal off $f$, and the
four-set covers $N[f],N[q],D$. A miss gains the indicated centres,
off $D$ for the last test.

**Unused component.** Suppose disjoint global ITs $B,D$ avoid $h$
and both miss a whole component. If that component is nonsingleton, some $f$ in it misses
$h$ by independence of $S_i$, so the distance test applies. For a
singleton $f$ it still applies if either IT misses $N(h)$, putting that
one first. Otherwise take $d\in D\cap N(h)$ and use
$$
 (D\cup\{f\}, B, \{h\}, B, \varnothing,
       \{f\}\cup(N(d)-\{h\}), D).
$$
The leaf sees only $h$, and $N(d)$ misses $D$. These facts and
$B\cap D=\varnothing$ check every row and edge. Pairs use $B,D$ or
$\{h,f\}$. Triples containing $z$ cover $h,f$ and a transversal,
so a miss gains $f$. On $xuw$ gain $d$ off $B$ if $h$ is absent.
For either $xuw$ or $yuw$ with $h$ present, remove $h$ and insert
$f,d$ off $B$. For $yuw$ without $h$ just gain $f$ off $B$.
The four-set gains $f,d$ off $B$. This treats a shared neighbour
even when both ITs touch it.

**Every top contains $h$.** Here $\delta=0$. Blockage puts $h$ in
both shore unions. At least one member of a retained pair omits $h$.
Localize it to a supported $K_i^0$, giving $B$. Take $D=\{h\}$ and
$f\in K_j^0$ for $j\ne i$ (all $c_j=a_j>0$). The distance test applies.

**Two centres.** We also use [24, Free §1](../24-synthesis/Free.md).
For intersecting global ITs $B,B'$ disjoint from a global IT $D$,
take $c\in B\cap B'$, $q\in B'-B$, $r\notin B\cup B'\cup D$.
Require $q$ anticomplete to $D$, $r$ anticomplete to $B$, and
$r$ at distance at least three from $c,q$. The tuple is
$$
 (\{q,r\}\cup(N(c)-N(q)), B, N(r), B', \varnothing,
           N(q)\cup\{r\}, D).
$$
The subtraction is essential when $c,q$ share a neighbour. We use
this result as proved there, and verify the one variant below.

A useful choice on a component $M$ of loss zero is an IT $D$ omitting
some $r\in M^0$, whenever an IT exists. Indeed, if it contains all
of $M^0$, this set is independent of order $\alpha(M)$ and equals
$D$. The independent set $S_M$ has size less than $\alpha(M)$.
Deleting any $r$ from $D$ keeps an IT, since a missed maximum would
have to be $\{r\}\cup S_M$, impossible by connectivity and independence
of $M^0$. A loss-zero component is never a singleton.

## 3. No top contains $h$

Here $b=a$, so every IT of a component gives a global IT.
A retained pair localizes to two disjoint ITs. By the unused
component lemma we may assume there are exactly two components,
neither admitting disjoint ITs. Each old row supports exactly one
and its partner the other. On a failure each component has an IT.

If a shore supports just one component, its two restricted rows there
must differ. Equality would give an independent top transversal
outside the other shore by matched disjointness. The other shore
supports the other component and the same argument applies to it.
In particular neither component is then a singleton.

**A loss of at least two on one component.** Call it $K$ and
write $B'=S_K$. Removing one $q$ gives another IT $B$, since
an avoiding independent set has size at most $c_K+1<a_K$.
These ITs intersect as $|S_K|\ge2$. If the other piece $M$ has
loss zero, take $D,r$ on it as at the end of §2. If it has positive
loss and is nonsingleton, take $D=S_M$ and $r\in M^0$. Separation
and $r\notin N(h)$ give all the two-centre conditions.

It remains here to handle $\delta=3$ with $M$ a singleton. Both
shores must split their supports. Localize a shore's outside
bipartite hit $Q=Q_1\cup Q_2$ to the component it supports, say $L$,
off that shore's supported row $B$ there. Call the IT on the other
component $D$. Use the disconnected construction of 24 §2 on $J-h$,
$$
 (D\cup Q_1,B,D\cup Q_2,N_L(s),\varnothing,\{s\},D).
$$
Take $s\in L-B$ outside $Q$ if possible, else adjacent to $B$.
Now add $h$ to $U$ if $s$ sees $h$, and to $W$ otherwise.
Independence follows from triangle-freeness in the first case and
the nonedge in the second. The adjacent rows $V,T$ omit $h$.
This covers the only extra test, the lower traces through $h$.

**Losses $(1,1)$.** If one component has two different ITs and
the other is nonsingleton, take those two as $B,B'$ (they intersect),
and take $D=S_M$, $r\in M^0$ on the other component. Again §2
applies. Thus if both are nonsingleton each has a unique IT,
necessarily $S_i$. Both shores split.

Here is a further restriction in that last case. Put $B=S_1,D=S_2$.
A shore has rows $B\cup R_2,D\cup R_1$ with $R_i\subseteq K_i^0$. Indeed $h$ is excluded by
independence and the extras avoid the other supported restriction
by the retained matching. The nears through $h$ force $R_i$ to
hit all maxima of $K_i^0$ for some $i$, say $1$. If a bipartite
transversal $Q_1\cup Q_2$ of the maxima of $K_2$ off $D$ exists,
choose $d\in B$ and use
$$
 (B\cup Q_2,\ D,\ N_{K_1}(d)\cup\{h\}\cup Q_1,
 (B-\{d\})\cup Q_2,\ D,\ R_1\cup Q_2\cup\{h\},\ \{d\}).
$$
Here the colours are disjoint. Both $R_1$ and $Q_1,Q_2$ miss
$N(h)$, and the only $K_1$ contacts opposite $t$ omit $d$.
Together with component separation and $D$ avoiding the colours
these give the triangle tests. The set
$L=(B-\{d\})\cup R_1$ hits the maxima of $K_1$, since a maximum
meeting $B$ just at $d$ leaves a reduced maximum after deleting $d$.
Pairs use $B,D,L,Q_1\cup Q_2$ or $N_{K_1}[d]$.
Every triple contains $z$ or $w$, hitting $h$. Without $h$ the
three triples using $xz$ cover $B,Q_1\cup Q_2$, $xuw$ covers
$B,R_1$ (two losses in $K_1$), $zuw$ covers $L,Q_1\cup Q_2$,
and $yuw$ covers $D,L$. The four-set covers $B,R_1,Q_1\cup Q_2$.
Consequently in a remaining failure the reduced hit and **every**
localized outside hit must be on the same component. This applies
to either shore and even across shores, as the proof needed only
that $Q_1,Q_2$ avoid $D$.

**Pendant remainder at $(1,1)$.** Write $K$ for the other piece and
$f$ for the singleton. Shores split, so a shore has rows $B$ and
$\{f\}\cup R$ with $B$ an IT on $K$. Both rows omit $h$ as $B$
meets $S_K$ (no disjoint ITs). Its outside hit localizes to $K$
off $B\cup R$. In particular $|B|\le a_K-1$.

If any IT $L$ of $K$ leaves a point $s\in K^0-L$ anticomplete to
$L$, then $Q=N_K[s]$ is bipartite off $L$ and hits the maxima both
of $K$ and of $K^0$. Use the disconnected construction above with
$B=L,D=\{f\}$ and this $Q$ (its construction point can differ from
$s$). Add $h$ as above. Triples avoiding the added occurrence of
$h$ contain $xz$ and hence $Q$, paying the extra nears.
In particular $B-S_K$ cannot be a singleton $\{s\}$ in a failure.
Indeed $L=S_K-N_K(s)$ then hits all maxima. A miss would have to
meet $B$ through $s$ and $S_K$ through a neighbour of $s$.

An exact extra test in the pendant case uses the original outside
$Q$. If it also hits all maxima of $K^0$, the very same construction
works. Thus a residual $Q$ misses some reduced maximum. For any
$d\in B\cap S_K$ every such miss contains a neighbour of $d$, since
otherwise adding $d$ contradicts the top hit off $B$.

## 4. Both top types and at least three components

There is exactly one component $K$ with $\delta_K=1$. Call the
others neutral. Write $A=S_K$ locally in this section. This is
an IT of $K$. For any neutral $U$ and $f\in S_U$ put $C_f=N_U(f)$.
This independent set lies in $U^0$ and hits every maximum of $U^0$,
since a miss gains $f$ in $U$ without any decrease in the maximum
on passing to $U^0$. Thus $A\cup C_f$ is a global IT. Every IT
of a neutral piece is global too.

**Two disjoint ITs of $K$.** Name them $B,D$, with $d\in D\cap A$.
If both avoid $A$, replace one by $A$. Choose different neutral
pieces $U,L$, points $f\in S_U,g\in S_L$ and set $C_f=N_U(f)$,
$C_g=N_L(g)$, $P=N_K(d)$. Use
$$
 (B\cup C_f,\ \{h\},\ P\cup\{f\},\ B\cup C_g,\ D,
       B\cup\{g\},\ C_f).
$$
The open neighbourhoods are independent, $P$ misses $D$, and
$B,D$ are disjoint. The neighbours of $y$ omit $h$, the four
neighbours of $v$ avoid $D$, and $U,W$ as rows avoid $C_f$.
This checks the triangle tests without treating $h$ as a point
of any component.

For the rank checks below, a *loss* is measured against the relevant
column maximum in §1. Without $h$, each of $B,D$ costs one on $K$,
and the pairs of sets $\{f\},C_f$ and $\{g\},C_g$ cost one each
on their pieces. With $h$, either $C_f$ or $C_g$ costs one on
its own piece. Also $B\cup P$ costs one on $K^0$. A missed
$c_K$-set could gain $d$ to give an $a_K$-set off $B$.
Pairs without $h$ use $B,D$ or $\{f\}\cup C_f$. In the other
column, pairs avoiding $y$ use $C_f,C_g$ or $B\cup P$.
For triples, $xzu,xzt,xzw$ use $B$ and the $f$ pair, while
$xuw,zuw,yuw$ use $B$ and the $g$ pair. This gives two losses
without $h$. With $h$, $yuw$ already hits it, $xuw$ uses $C_f,C_g$
and each remaining triple uses $B\cup P$ and at least one of
$C_f,C_g$. The four-set pays all three losses in either column.

**A neutral IT.** Otherwise a retained pair must support a
neutral piece $M$ in the column without $h$. Choose an IT $B$
there. It is the only neutral piece admitting an IT in a failure,
and it does not have disjoint ITs. In either contrary case two
disjoint global ITs would leave $K$ unused. Let $U$ be another
neutral and $f\in S_U$.

First, $M$ can have only one IT in a failure. Suppose instead it
has two, $B,B'$, necessarily intersecting. In the two-centre
formula of §2 take $D=A\cup C_f$ and $r=f$. Use $N_M(c),N_M(q)$
in place of the two neighbourhoods at $c,q$ but keep **all**
of $N_J(f)$ at $z$. The rows involving $f$ and $M$ are independent
by separation. The subtraction at $c$ still operates, and the
edge tests follow from $D$ missing $M$ and $f$, and $N_J(f)$
missing $B$. For a check of the rank tests, the three pairs lacking
a global IT cover $N_J[f]$ or $N_M[q]$. Triples $xzu,zuw,xzt$
cover $N_J[f]$ and $B'$ or $D$, giving the usual gain. For $yuw$
the union covers $N_M[q]$ and $B$, and for $xuw$ both $N_M[q]$
and $N_M[c]$. These force two losses **inside $M$** even when $h$
is present, since $\alpha(M^0)=\alpha(M)$ and the gains can be made
in $M$ alone. For $xzw$ use the loss on $M$ from $N_M[q]$ and one
on $U$ from $N_J[f]$ (or a direct hit on $h$). The four-set has
both $M$ losses and the $U$ loss, or hits $h$. In particular this
argument permits $f,c,q$ to share the neighbour $h$.

Next all ITs of $K$ must equal $A$, and all ITs of $U^0$ must
equal $C_f$. Indeed take two distinct choices of the global union
of an IT of $K$ and an IT of $U^0$, varying just one factor.
They intersect in the other factor. Apply §2 with these as the
two intersecting rows, $D=B$, and $r\in M^0-B$. Such a choice
of $B,r$ was proved possible there. Both centres have distance
at least three from $r$, and $q$ cannot see $B$. Similarly if
there are two neutral pieces besides $M$, vary the second factor
between them and keep $A$. Thus only $K,M,U$ remain.

Each matched pair now supports $M$ and $K$ in some order without
$h$. Each supported restriction is $B$ or $A$, respectively.
Equality of the two $M$ restrictions rules out both on the same
shore by outside blockage on the other shore. Thus both shores split.
A row supporting $K$ contains $A$, so omits $h$ and misses all
of $K^0$ there by uniqueness. To hit tops through $h$ it must
support $M^0$ or $U^0$. Support on $M^0$ would give, with $A$,
a global IT disjoint from the retained partner's $B$ and leaving
$U$ unused. Therefore it contains $C_f$. Each shore union contains
$A,B,C_f$.

**The last outside hit.** Localize either shore's outside bipartite
set in the column without $h$. Denote its two disjoint colour
classes by $P,Q$ in the supporting component. They avoid $A,B,C_f$.
In the table $F=C_f$, juxtaposition means union, and $h,f$ denote
singletons.

| Support | $X$ | $Y$ | $Z$ | $U$ | $V$ | $W$ | $T$ |
|---|---|---|---|---|---|---|---|
| $M$ | $h$ | $\varnothing$ | $Af$ | $AFP$ | $B$ | $AFQ$ | $B$ |
| $K$ | $PB$ | $F$ | $Qh$ | $FB$ | $A$ | $fB$ | $Ph$ |
| $U$ | $h$ | $f$ | $AB$ | $PB$ | $F$ | $QB$ | $A$ |

Every nonsingleton row combines independent sets on different
pieces, except the rows $Qh,Ph$ where $P,Q$ avoid $S_K$.
Disjointness follows from the displayed avoidances, $P\cap Q$
empty and $f\notin F$. In the last line $f$ may itself occur in
$P$ or $Q$, since $y$ is adjacent to neither $u$ nor $w$.

Here are explicit loss rules for the table. Without $h$ count
distinct pieces covered by $A$ on $K$, $B$ on $M$, $fF$ on $U$,
or $PQ$ on the supporting piece. With $h$ either hit $h$ or
drop the $K$ credit and allow $F$ alone on $U$. The $PQ$ credit
on a neutral remains valid by equal maxima. All pairs give at
least one by these rules. For clarity, the next table gives the
two pieces paid by each triple without $h$. With $h$, each triple
either hits it or pays $M,U$. Each four-set hits $h$ and pays all
three pieces without it.

| Support | $xzu$ | $xzt$ | $xzw$ | $xuw$ | $zuw$ | $yuw$ |
|---|---|---|---|---|---|---|
| $M$ | $KU$ | $KM$ | $KU$ | $KM$ | $KM$ | $KM$ |
| $K$ | $KM$ | $KM$ | $KM$ | $MU$ | $MU$ | $MU$ |
| $U$ | $KM$ | $KM$ | $KM$ | $MU$ | $KM$ | $MU$ |

This exhausts the case of three or more components.

## 5. A mixed cut into two components

Keep $K$ for the unique component spending one unit, $M$ for the
neutral component, $A=S_K$, and let $H=J[K\cup\{h\}]$. Now
$\alpha(H)=a_K$. An IT of $H$ or $M$ is global. If a global IT
supports neither, it must support $K$ without $h$ and $M^0$ with
$h$. In fact it omits $h$, since otherwise its $K$ support suffices
on $H$. Its $K$ restriction must miss some maximum of $K^0$, or
it would support $H$. It must then support $M^0$ by the product
rule. This is the first point where the disconnected proof alone
does not suffice.

Here are additional sufficient tests.

1. Two disjoint ITs on $M$ suffice by the unused component lemma.
   Two disjoint ITs on $H$ suffice by the distance test, putting
   the one avoiding $h$ first and choosing $f\in M^0$.
2. Given an IT on each of $H,M$, two distinct ITs on either one
   suffice. After test 1 the distinct pair intersects. Apply the
   two-centre construction on the disjoint union $H+M$, whose
   independence number is still $b$. With the pair on $H$,
   take $r\in M^0-D$ as at the end of §2, where $D$ is the
   chosen IT of $M$. With the pair on $M$ take $r\in K-D$
   for the IT $D$ of $H$. This exists when $K$ is nonsingleton
   by connectivity, and $H$ a single edge has no IT. Restoring
   the edges $hS_M$ creates no internal row edge. In the first
   case only $r$ crosses into the rows containing points of $H$,
   and in the second only $r\ne h$ crosses into rows containing
   points of $M$. Edge disjointness is unchanged and independent
   exterior completions only shrink.
3. Given an IT on each of $H,M$, let $B$ be the one on $M$.
   It suffices that $M^0-B$ contain an IT $R$ of $M^0$.
   In particular this holds if $b_0\in B\cap S_M$, by taking
   $R=N_M(b_0)$. See the proof below.
4. When there are disjoint ITs $B,D$ of $K$, take $d\in D\cap A$
   as in §4. It suffices that some $f\in S_M$ and $g\in M$
   have distance at least three in $M$. Use the first tuple of
   §4 with $C_f=N_M(f)$ and $C_g=N_M(g)$ in the **same** piece.
   These neighbourhoods are disjoint and neither contains the other
   centre. Each closed neighbourhood still costs one, and together
   they cost two by gaining both centres. With $h$ present the
   $g$ charge in that proof uses $C_g\cup\{g\}$ whenever needed
   (the only triples needing it are $xuw,zuw$). For $xuw$ and
   the four-set, a miss in $M^0$ gains both $f,g$ in $M$ since
   $f$ is already absent. For pairs $yu,yw$ the hit on $h$ is
   direct. Pairs $zu,zw$ can use $B\cup N_K(d)$ when $h$ occurs.
   This does not assume that $g$ sees $h$.

**Proof of test 3.** Let $D$ be the IT of $H$. If $D_0=D-\{h\}$
avoids $A$, take $d\in D_0$ (it hits the maxima of $K$), $q\in A$
and use
$$
 \begin{aligned}
 X&=B\cup N_{K^0}(d), &Y&=A\cup R,& Z&=D_0\cup S_M,\\
 U&=(D_0-N_K(q))\cup\{q\}\cup R,& V&=\varnothing,\\
 W&=\{h\}\cup N_K(q)\cup R,& T&=B .
 \end{aligned}
$$
Here $N_K(q)$ misses $A$ and $R$ misses $S_M$ so $W$ is legal.
The subtraction checks $U$, and $R$ misses $B$, giving the remaining
triangle tests by separation. Pairs use $B,Y$, or for $zu,zw,uw$
the $K$ hits $D_0,D_0,N_K[q]$ without $h$ and $R$ or $h$ with it.
Without $h$, triples through $xz$ cover $B,D_0$ and triples through
$uw$ cover $N_K[q],D_0$, two losses by gaining $q$ off $D_0$.
The four-set has the latter two and $B$. With $h$ only $xzu,xzt$
remain, paid by $B,N_{K^0}[d]$.

Otherwise $D$ meets $A$ and omits $h$, so choose $d\in D\cap K^0$
from its hit on the reduced maxima. If $d$ has no neighbour in
$A$, apply the distance test to $B,A\cup R$ with point $d$.
Otherwise choose $q\in A$ adjacent to $d$, so $q\notin D$.
If $f\in M^0-(B\cup R)$, apply the two-centre lemma on $J$ with
intersecting rows $D,A\cup R$, third row $B$, centres
$c\in D\cap A,q$ and distant point $f$.

Take $R$ inclusion minimal. If no such $f$ exists, $M^0$ is the
union of the disjoint independent sets $B_0=B\cap M^0$ and $R$.
Both hit its maxima. For every $r\in R$ there is a maximum meeting
$R$ only there. Since $|B_0|<a_M$, this uses all of $B_0$. Thus
there are no edges between the two sets, $M^0$ is independent of
size $a_M$, and $R=\{r\}$. Use
$$
 (M^0\cup N_K(d),\ D,\ S_M,\ A\cup\{r\},\ \varnothing,
       \{h,r\}\cup N_K(q),\ B).
$$
The row at $w$ is legal as before, $r\notin B$, and the edges from
$y$ pass by $d\in D\subseteq K$. Pairs use a transversal, all of
$M$, $N_K[d]$ or $S_M\cup\{r\}$ in the column without $h$.
In the latter two cases ($xw,zw$) they also hit $h$.
All triples through $xz$ lose $a_M\ge2$ on $M$ even in the column
with $h$ (a connected neutral of rank one is an edge without an IT).
The other triples hit $h$. Without it, $xuw$ covers $A$ and
$N_{K^0}[d]$ since $d$ sees $q$, $zuw$ covers $A,S_M\cup\{r\}$,
and $yuw$ gains $q$ off $D$ in $K$. The four-set pays all of
$M$ and $A$ without $h$. This proves test 3.

**Pendant.** In the mixed case the singleton is necessarily
$K=\{k\}$. Every global IT shrinks to an IT of $M$ or to
$\{k\}$ plus an IT of $M^0$. A matched pair forces at least one
of the first kind. In a failure each matched pair has exactly one
row supporting $M$, and the other contains $k$. A shore containing
$k$ must have its outside bipartite set hitting all maxima of $M$.
The missing implication here is how to combine the two kinds of
IT when no disjoint pair exists on $M$.

There is no such pendant failure for $a_M=2$ ($b=3$). An IT leaves
a clique in $M$, hence $|M|\le4$ by triangle-freeness. The connected
possibilities of rank two are the three-vertex path, the four-vertex
path and the four-cycle (the four-vertex star has rank three).
The first has two disjoint singleton ITs. The cycle has no IT.
On the four-vertex path the only IT is the pair of ends, by its
three maximum pairs. The two supported rows must split between
shores or this common IT lies outside the opposite shore. But
then one whole top, the ends and $k$, lies inside a shore, against
outside bipartiteness.

**Bridge.** For a bridge $hk$ with both endpoints cuts, neither
endpoint can be absent from all tops in a failure. Indeed at $h$
the component containing $k$ has just $k$ in its neighbour set.
By §3 the only possible never-present case has losses $(1,1)$.
So every local maximum there contains $k$. For any neighbour $u$
of $k$ in that component, $N_{K_i}(u)-\{k\}$ hits all its maxima,
since otherwise one could replace $k$ by $u$. This gives disjoint
ITs with $\{k\}$ and §2 applies. The argument at $k$ is identical.
Thus both endpoint cuts are mixed. In the two halves after removing
the bridge, either both endpoints are forced in their respective
local maxima or each is optional. Indeed the loss on deleting the
opposite endpoint from its half is its forced indicator. If only
one were forced, all global maxima would take that endpoint and
omit the other. If neither is forced, each must also occur in some
maximum since both cuts are mixed. This classifies the residual
bridge types without asserting that they fail.

**Opposite sign.** The component spending a unit is determined
solely by deleting the chosen-sign neighbourhood of $h$. No
opposite-sign loss follows from this identity. One explicit
cross-sign check is available from [Split §3](../../Alternating/Split.md).
For any product top (or near missing the companion) whose only hits
on an old row lie in its intersection with the unmatched opposite-shore
row, there must be an opposite-sign edge inside that product from
such a hit to a second contact of the demanding link, itself opposite
in sign and not adjacent in the host to the unmatched link. Indeed
the shared contacts are marked and the attempted old safe insertion
requires a triangle at that link. Splitting and $K_4$-freeness give
the two assertions. This applies for **every** choice of local
factors producing such a demand, with the conditional losses in §1.
It does not transport any independent set or the cut to the other
sign.

**Exact remaining finite test.** Fix one of the 27 independent site
sets $I_h$ as the sites seeing $h$. In each piece separately assign
each label an independent site mask, disjoint from masks at its
neighbours, including $I_h$ for neighbours of $h$. For each of the
19 independent site sets $I$ of size at least two, record the local
drop on deleting all labels whose masks meet $I$, once on the full
piece and once on the reduced piece. Truncate each drop to three.
Retain only componentwise maximal vectors, keeping the two columns
of each vector together.

The exact obstruction is that for **each** $I_h$ every pair of
retained vectors fails some coordinate. In the full column require
the sum of the drops to exceed the entry of §1 for $j=|I|-2$.
In the reduced column do likewise unless $I_h$ meets $I$. Omit
dashes. This follows from §1 and the fact that for fixed $I_h$ any
two local assignments combine without further triangle tests.
Dominance and truncation preserve feasibility since no required
sum exceeds three. This gives a finite test without a claim of
efficiency.

## 6. Replay and scope

The finite controls are separate from the proof. The first checks
the site masks using the stated sufficient losses for the four
mixed tables of §4. The second starts with the
[60-label input of 14](https://github.com/Drefetr/open-math-agents/blob/6bd3994f5518cca5f34205db44e5f6a140adb749/RamseyRelative/Parallel/14-fourrows/base.json)
and adds a bare path $60,61,62,63$ and bare edges $2$–$60$,
$4$–$63$, $14$–$61$. All labels are terminal. No new triangle
occurs. The marking, splitting, common neighbourhoods, root and
link are checked directly. The two disjoint bare path edges add at
most two to the old safe bound of 22. A top with the root attains 24.

For each sign the edge $62,63$ outside the first shore and $60,61$
outside the second meet all tops in their respective tests. For
each endpoint the transcript exhibits a top projecting to that
singleton outside the shore, forcing both endpoints in any outside
hit. Thus the mixed case occurs under all four blockages. On sign 1
the restriction is connected and deleting $61$ leaves pieces of orders
$54,1,2$ with full maxima $21,1,1$ and reduced maxima $21,0,1$.
The base bound with the root gives the upper bound 21, and the two
displayed tops attain every local bound. The explicit distance-test
assignment in [Checks.txt](Checks.txt) keeps the nine edges. The
checker enumerates the actual traces independently of the row formula.

| Sign | Tops | Nears | Lowers | Relevant component orders |
|---|---:|---:|---:|---|
| 0 | 6 | 161 | 2078 | 43, 1, 4 |
| 1 | 8 | 221 | 3248 | 58 |

[base.hex](base.hex) is a preorder proof of the base safe bound.
A vertex byte branches first on exclusion and then inclusion.
Inclusion deletes conflicts and makes each triangle pair through
that vertex a conflict. A byte 255 begins a leaf with a matching of
$\max(0,|P|-k+1)$ conflicting pairs, where $P$ is the remaining pool
and $k$ the number of points still needed. Such a matching makes
$k$ impossible. [check.py](check.py) verifies the pairs, both children
of every split, and exhaustion of the proof without calling the
generator or relying on its branch or matching choices. There are
4554 leaves and 4553 branches.

Run from the repository root with the pinned object fetched.
Tested with Python 3.12.16. The final command optionally regenerates
the proof byte for byte.

```bash
set -euo pipefail
here=RamseyRelative/Parallel/28-cut
pin=6bd3994f5518cca5f34205db44e5f6a140adb749
input=RamseyRelative/Parallel/14-fourrows/base.json
git show "$pin:$input" | python3 -B "$here/check.py" | diff -u "$here/Checks.txt" -
git show "$pin:$input" | python3 -B "$here/make_proof.py" | cmp "$here/base.hex" -
```

Source `research/rr-24-synthesis` refreshed at
`11e151991283a453d6fa95bc38288f297f328b7a`, identical to the reference.
Assigned branch `research/rr-28-cut` was absent and created from this
commit. Git transport failed its TLS check. The isolated source
selection and separate pinned inputs were read through the GitHub
connector and verified against Git blob IDs. Further readings included
[13](https://github.com/Drefetr/open-math-agents/tree/6f867e39a3da1eca63155e01ac43e340ac55408d/RamseyRelative/Parallel/13-pivot),
[14](https://github.com/Drefetr/open-math-agents/tree/6bd3994f5518cca5f34205db44e5f6a140adb749/RamseyRelative/Parallel/14-fourrows)
and [16 §4](https://github.com/Drefetr/open-math-agents/blob/e1f3fba8e3c91aa84a618134f9ce1eb226429aa3/RamseyRelative/Parallel/16-edge/Pivot.md).
No new Lean result is claimed.

These are free-row results for a single sign of one fixed signing.
The assignment may discard both anchors. Changing the presentation
order of a shore on that sign does not constrain a free assignment.
Under all four outside hypotheses and blockages, failure on both signs
requires **both** restrictions to pass the necessary conditions
independently. The example concerns one signing and does not certify
a live deletion. There is no claim about failure for every signing,
all live routes or the general Ramsey comparison.
