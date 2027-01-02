# Returning a marked neighbour through successive implications

A replacement can itself be forced by an earlier replacement.
This works even at a pivot with **no bare neighbours**, and
even when the replacement has neighbours throughout the part
of the link we keep. There is no prior choice of an
anticomplete bank as in [LinkRestoration](LinkRestoration.md).

The gain in §5 is a drop of one rank for two vertices.
On that family, after the very same contact changes, the
one-step link test needs unboundedly many vertices to hit
its conclusions. The length of an implication proof in
the general theorem is unrestricted.

## 1. Test before deleting the final points

Use a four-clique-free $G$ of safe cap $C$. The forbidden
cliques are its triangles and edges without a tip. Fix any
pivot $p$, delete it and a further set $Y$, and put
$$
 H=G-(\{p\}\cup Y),\quad K=N_G(p)-Y,\quad W=V(H)-K.
$$
On $H$ add any contacts between $K$ and $W$ that are all
bare in the resulting graph $H^+$. This cannot create a
triangle, so $H^+$ is four-clique-free and safety in it
implies original safety.

For a vertex $q$ let $\mathcal B(q)$ consist of the
**original** bare-neighbour singletons and opposite pairs
of triangles at $q$ wholly surviving as blockers, i.e.
retain $F$ exactly when $F\subseteq V(H)$. This convention
also defines $\mathcal B(p)$. It does not use newly bare
neighbours of $q$ as demands.

For each $e\in\mathcal B(p)$ start at $S=e$. Use the rule
$$
 q\in K-S,\qquad
 \forall F\in\mathcal B(q),\quad S\cup F
              \text{ is unsafe in }H^+
 \quad\Longrightarrow\quad S\gets S\cup\{q\}.                     \tag{1}
$$
Discard a seed if its current set is unsafe in $H^+$.
Otherwise iterate to closure $S_e$. The test is monotone
in $S$, so simultaneous rounds yield the same closure or
discard decision as any exhaustive schedule. It is enough
to check forbidden pairs and triples on the specified
points, with tips evaluated in the full $H^+$. There are
at most $|K|$ strict rounds and at most quadratically many
seeds. This uses no enumeration of maximum sets.

**Theorem.** Let $Z\subseteq V(H)$ meet every undiscarded
$S_e$. Then $H^+-Z$ has intrinsic safe cap at most $C-1$.
At order $n=L(C)$ at the least failing cap this gives
$$
        \boxed{1+|Y|+\tau(\{S_e\})\ge n-M(C-1)}.                  \tag{2}
$$
Here $\tau$ counts a minimum hitting set of the undiscarded
closures, zero if there are none, and $M$ is triangle-free
Ramsey order. One may also include vertices of $W$ as
conclusions of (1), using the same proof.

Indeed any size-$C$ safe set $T$ in the final output is safe
in $H^+$, since further induced deletion can only destroy
support. It is also safe in $G$, so it contains an original
blocker of $p$. Starting there every rule preserves
$S\subseteq T$. Otherwise $T$ has no original blocker of
the missing $q$ and can take it in $G$, exceeding $C$.
Thus the seed is not discarded and $T$ contains its closure,
contrary to $T\cap Z=\varnothing$. This proves the reduction
and hence (2) by smaller-cap comparison.

There is no claim that the new contacts would permit the
insertion of $q$ in $H^+$. The cap contradiction uses $G$,
and only the implication about membership is passed on.
In particular the proof never changes $T$ along a chain.

### A necessary obstruction on actual maxima

In a first failure put $b=n-M(C-1)-1-|Y|$ and suppose
$b>0$. Fix the installation. Keep only seeds occurring in
at least one size-$C$ safe set of $H^+$. For each such
seed replace $S_e$ by the intersection $D_e$ of **all**
these maxima containing $e$, restricted to $K$. In particular
$D_e$ contains the entire link closure. The same hitting
argument gives transversal number at least $b$ even for
this strengthened family. A maximum after a further
deletion is still one of the old maxima.

Retain only inclusion-minimal distinct $D_e$. Their
intersections are independent in the link and contain
no singleton seed. Indeed if $f$ is a seed inside $D_e$,
it occurs and $D_f\subseteq D_e$. A shared seed would
identify the two minimal sets. Take one representative
seed per minimal set. Every transversal of these seeds
hits the minimal sets, so a maximal packing of disjoint
representatives has at least $\lceil b/2\rceil$ members.
For any two chosen representatives $e,f$, an actual
maximum containing $e$ misses a point of $f$, and conversely.
Otherwise one of the two minimal intersections would
contain both seeds. These separating maxima can differ
between comparisons. This is a statement about one
installation on the original graph, without assuming that
any prescribed list of maxima survives jointly.

## 2. Compiling simultaneous contacts

For any prescribed implication proofs, list each intended
instance $(S,q)$ using only earlier conclusions in that proof.
For each $F\in\mathcal B(q)$ already making $S\cup F$ unsafe
in $H$ there is no obligation. For the others require at
least one added contact inside $S\cup F$. Use the same
test for a proposed discard of $S$ with no $F$ appended.
Only missing pairs across $K,W$ with no common neighbour
in $H$ are eligible.

Two additions clash when they share a point and their other
ends are adjacent in $H$. The positive requirements and
negative clash pairs are exact for these prescribed tests.
A new triangle cannot consist of three additions across a
bipartition. A triangle with one addition fails eligibility,
and a triangle with two fails the clash test. Conversely
every eligible clash-free set creates only bare contacts,
so the only new forbidden sets are the installed pairs.

In particular for an edge seed $xy$ and a singleton demand
$\{z\}$ outside the link, there are at most two choices,
$xz,yz$. For any longer proof one may designate up to two
choices per requirement. The resulting sufficient system is
2-SAT, with an empty requirement failing immediately. More
generally if every requirement already has size at most two
this is exact for the proofs. For unrestricted proofs one
must keep larger clauses or justify the choices. Tests from
different seeds share all variables and all clashes.

## 3. A direct use of marked tips

Suppose every edge of $G[K]$ is incident with a common
exterior tip $w$, meaning $w$ sees all their ends. Then a
selected edge excludes $w$. For a replacement $q\in K$,
**every** original blocker using $w$ is thereby cleared,
including pairs with another retained link point. More
generally all common tips of the seed edge are excluded,
and the same holds for any edge obtained later. A bare
neighbour of $q$ not cleared this way may be handled by
either endpoint or by a previously forced point. There
is no requirement that one endpoint see a whole replacement
row. This is useful when the two endpoints have incompatible
private contacts.

## 4. More than one rank

Here is a sufficient simultaneous version. Open pivots
$p_1,\ldots,p_d$ and a common $Y$, using one augmented
remainder as before with any jointly bare additions. For
each $i$ use a pool $P_i$ containing $p_i$ and all allowed
conclusions for that pivot. Require disjoint, mutually
anticomplete pools in $G$. Seeds need not belong to the
pools. Run (1) separately on each surviving original blocker
of each $p_i$, now always in this same remainder with all
pivots removed. Let $Z$ meet all undiscarded closures.

For any final safe selection $T$, in each pool either
$p_i$ is unblocked or we can start from a seed in $T$.
In the latter case there is a first conclusion outside
$T$, since otherwise the proof would discard a subset of
$T$ or reach $Z$ inside $T$. At that first step the
conclusion can be returned in $G$. This reasoning works
at every size of $T$ without assuming that implications
continue after the first missing point. The $d$ returns
coexist, so
$$
               d+|Y|+|Z|\ge n-M(C-d)                             \tag{3}
$$
under the same extremal hypotheses. In the absence of
anticompleteness one may use a guaranteed independent
subset of the actual returns as in [ShiftJoins §6](ShiftJoins.md).

## 5. A separation with a fully marked pivot

Let $A$ be any finite triangle-free graph with no isolates
on at least three vertices. Use its vertices and edges in
the link of $p$. For each $e=xy$ add a link point $q_e$
adjacent within the link just to a chosen $r_e\in V(A)-e$.
Add one further link point $a$ adjacent within the link
just to some $r\in V(A)$. Include all spokes from $p$ to
this link $K$. Every spoke is marked. Outside $K$ put a
second common tip $w$ with neighbourhood $K$ and a private
leaf $t$ at $w$. In particular $p,w$ are nonadjacent.

Add the following remaining edges, all bare.

* At each $q_e$ put two neighbours $z_{e,x},z_{e,y}$.
  Join these neighbours by a three-edge path with private
  interiors, making a bare pentagon with $q_e$.
* Put a neighbour $z$ at $a$. For each $x\in V(A)$ add
  the path $x,u_x,z$ and a private leaf $v_x$ at $u_x$.

There are no other edges. This is four-clique-free since
$K$ is triangle-free and the bare additions create no
triangle. With $l=|V(A)|$, $m=|E(A)|$, the original cap is
$$
                         C=2l+2m+2 .
$$
Count one per $u_x,v_x$, at most two per pentagon, one per $a,z$, one per $w,t$ and at most $l$
points of $A$. Taking $p$ loses at least one of the
last $l$. Equality holds on $A$, all $v_x$, both $z_{e,\cdot}$ points
per edge, $z$ and $t$. This selection survives even
intrinsically on deleting $p,a$ because $w$ supports $A$.

Now take $Y=\varnothing$ and on $G-p$ add
$$
                xz_{e,x},\quad yz_{e,y}\quad(e=xy),
                \qquad q_e z\quad(e\in E(A)).
$$
These contacts are simultaneously bare. In particular
$q_e$ misses both ends of its own edge $e$, the $q_e$
are independent and none sees $a$ or any $u_x$.
There is no eligible bare contact $xz$ for $x\in V(A)$
because of $u_x$.

Every surviving seed contains an edge excluding $w$.
Starting on $e=xy$ forces $q_e$ in one round. All its
remaining triangle blockers use $w$ and the two ends of
$e$ separately exclude its two $z_{e,\cdot}$ points. Neither endpoint
alone excludes both. Once $q_e$ occurs the new contact
$q_e z$ excludes $z$, so $a$ is forced. A seed already
using $q_e$ likewise forces $a$, and a seed using $a$
already meets the desired deletion. Thus $Z=\{a\}$ works.
The loss is two for a drop of one, at every width.
In fact the loss in rank is exactly one. Before deleting
$a$ take all of $A$, all $v_x$, all $q_e$, one interior
per pentagon, $t$ and $a$. This is a size-$C$ safe set
in $H^+$, with $w$ still supporting every link edge.
Omit $a$ after its deletion. No used link edge loses
support, so $C-1$ is attained. In particular deleting
$p,a$ without rewiring and rewiring after deleting just
$p$ each fail on this same graph.

### Why stopping after one round costs more

Restrict conclusions to $K$. In the fixed $H^+$ the first
simultaneous round on $e$ gives exactly $\{x,y,q_e\}$.
For every other $q_f$ at least one of its two $z_{f,\cdot}$ points can
coexist with $e$, because $f$ has an endpoint outside
$e$. The point $z$ itself can coexist with $e$, blocking
$a$. For any other vertex $b$ of $A$, the singleton $u_b$
can coexist with $e$ and blocks $b$. The first round sets
for a matching of $A$ are disjoint. Hence the hitting cost
at that stage is at least the matching number, unbounded
even on odd cycles. This is a separation for the fixed
installation and the specified test. It is not a lower
bound for arbitrary other operations.

## 6. Arbitrary delay

For each $e$ extend $q_{e,1}=q_e$ by further link points
$q_{e,2},\ldots,q_{e,h}$ for any $h\ge1$. These are
additional vertices with the same incidences to $p,w,r_e$,
no edges among any of the $q$ points, and one private
bare neighbour $b_{e,j}$ each for $2\le j\le h$. Replace
the addition $q_e z$ by
$$
 q_{e,j-1} b_{e,j}\quad (2\le j\le h),\qquad q_{e,h}z.
$$
All are bare by the same test. The cap increases by exactly
$m(h-1)$ by the new disjoint bare pairs. In the original
witness take their $b$ ends. In the augmented witness take
their $q$ ends. The final loss is still two points and
exactly one rank.

For a seed $e$ in $A$ the link closure after $j$ simultaneous
rounds, $0\le j\le h$, is exactly
$$
                   e\cup\{q_{e,1},\ldots,q_{e,j}\}.
$$
The next private blocker is excluded precisely when its
predecessor occurs. Every other still needed private blocker
can occur with this set, as can $z$ until the last step.
The witnesses for the other $A$ points and other first
points still work because none sees the selected $q$ points
by a bare edge or completes a selected triangle. The root
$a$ enters in round $h+1$. Starting on any other link edge
already includes a point of a chain or the root, and again
reaches the root. No closure is discarded on these paths:
the size-$C$ witness before the final deletion contains the
entire link. Thus any fixed round limit can miss an
unbounded reduction in the transversal cost. This statement
concerns the specified link closure, not arbitrary reasoning
about maxima or the best possible choice of contacts.

The controls have leaves and cannot have first-failure
order. No general existence of a cheap closure transversal
in an extremizer is asserted. See [physical checks](forced_link_returns.py).
