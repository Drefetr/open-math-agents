# The cost of keeping bare edges at the deleted vertices

For every $d,h\ge1$ there is a K₄-free noncolourable host $G$ of
safe cap $C$ as specified below. **Every** live walk deletes exactly
$d$ vertices. For each terminal signing we can restore all $d$ on
**either** side, keeping its induced old graph. We can even use
identical new neighbourhoods. The necessary cost in lost bare edges
at the deleted vertices can be arbitrarily high, independently of $d$.

The triangle selector and nonedge guards are from
[econman-aristotle, sections 1–2 on the lone-edge obstruction](https://gist.github.com/econman-aristotle/fc16ce36d51ad51248990b8bb874bb85).
That construction already obstructs bounded losses of bare edges.
The additions here are a pair per core vertex, selectively weighted
guard rows, and an exact cost for each root in a paid series,
including the matching upper construction on the two actual sides.

## Statement

Let $D$ be the deleted vertices, $F$ the terminal set, $H_0,H_1$ the
two sides. Give each $x\in D$ a budget $b_x\ge0$ of incident bare
edges that may be omitted. Require every bare edge inside $F$ to
stay. The **minimum independence number** of a triangle-free graph
on $F\sqcup D$ subject to these constraints is

$$
                C+|\{x\in D:b_x<h\}|.                         \tag{1}
$$

The same minimum holds with either induced old graph prescribed as
$H_i$. The two enlarged graphs need not give a signing of $G$.

When every $b_x=h$, success forces omission of a *specified* set of
exactly $h$ edges at each $x$ and introduction of a specified chord
$xz_x$ absent from the host. Raising one root's allowance cannot
compensate for another root's shortfall. The lower bound only needs
the old guard incidences, so arbitrary changes elsewhere in the old
graph do not repair that shortfall.

## Core and auxiliary pairs

Use a vertex-minimal K₄-free graph $R$ in which every red/blue edge
colouring gives a monochromatic triangle. Existence follows from
[Folkman's theorem](https://arxiv.org/abs/1207.3750) and minimisation.
Delete any edges in no triangle, which preserves both properties.
Put $q=|R|$, let $t$ count the triangles, and use a full binary tree
with one leaf $y_T$ per triangle. The tree prescribes edges as follows.

* At each internal node place an adjacent pair. Join the left member
  to all leaves below its left child and the right member to all
  leaves below its right child.
* For every $u\in R$ place a marker $p_u$ adjacent to $u$ and all
  leaves $y_T$ with $u\in T$.
* For every $u\in R$ place an adjacent pair $w_u,z_u$. Join $w_u$
  to all leaves $y_T$ with $u\in T$. Thus $z_u$ has just one
  neighbour at this stage.

These and the core edges define $X_0$. All edges outside the core
are bare. For $c$ chosen leaves, exactly $\max(0,c-1)$ internal
nodes have chosen leaves on both sides. This follows by induction
on the subtrees, counting the root if both are used. The tree part
therefore contributes at most $t-1+\mathbf 1_{c>0}$, attained for
each prescribed leaf set.

Write $B=2q+t-1$. The pairs $u,p_u$ and $w_u,z_u$ contribute at most
$2q$. When a safe set includes $y_T$, it misses all three corresponding
markers and at least one vertex of $T$. The missing pair pays for the
extra tree vertex. Thus $S(X_0)=B$, attained using all markers, all
$z_u$ and one member of each internal pair.

Two facts about **independent** sets explain the construction.

1. Every triangle-free subgraph on these vertices using only $X_0$
   edges misses all three edges of some core triangle $T$. Colour by
   membership in the subgraph and apply the property of $R$.
   Take $T$, the markers outside $T$, every $z_u$ and the $t$ tree
   vertices attainable with just $y_T$. This gives $B+1$.
2. Delete any one core vertex $x$ and take either side of a good
   signing. Its independence number is exactly $B$ by safety and the
   marker example. **Every independent $B$-set meets $\{p_x,z_x\}$.**
   Indeed if $p_x$ is absent, the pair at $x$ is empty. Equality
   requires a leaf and no other lost pair. Every selected leaf must
   have $x\in T$, since otherwise all three of $T$ are present,
   impossible in an independent set of either side. Thus $w_x$ is
   forbidden and $z_x$ is compulsory. Also $p_x,z_x$ are nonadjacent.

The second fact is the common trace needed for the upper bound.
It works for every signing without enumerating maximum sets.

## Guard rows and the walk

Let $X$ be the disjoint union of $d$ copies of $X_0$. For every
unordered nonedge of $X$ add $2h+1$ guards, except that the nonedges
$uz_u$ for core vertices get just $h$. Add $2h+1$ guards for each
singleton of $X$ as well. A guard is adjacent to its row in $X$.
Let $M$ count all guards and add an independent set $P$ of $M$ vertices
complete to the guards. No other edges are added. All rows are
independent, so all new edges are bare, and the host is K₄-free.
The guard–$P$ matching and the safe sets taking $P$ give exactly

$$
                      C=M+dB.
$$

Only core edges are marked. A restriction is noncolourable exactly
when some core is intact, by minimality and independent signing of
components. Every minimal witness lies in an intact core and uses
all its vertices. Consequently any live deletion spoils exactly
one intact core, regardless of the score or ties. There are $d=k+1$
deletions, one per copy. All guards and every $z_u$ survive.

## Lower bound including unequal budgets

Call $x$ deficient if $b_x<h$. In the proposed comparison restrict
attention to $P$ and the part of $X$ consisting of its old vertices
and the deficient roots. The set $P$ stays independent. It has no
edges to this part of $X$, since singleton guards give a common
neighbour with every vertex there. No nonedge of this part of $X$
can become an edge either. For an ordinary pair, at most $2(h-1)$
two-edge paths via its guards can have been lost. For a special pair
$uz_u$ the endpoint $z_u$ is old, so fewer than $h$ paths were lost.
In both cases a remaining common neighbour prohibits the edge.

Thus across copies there are no edges in this restriction. The copies
with a deficient root give $B+1$ independently by fact 1. Each other
copy gives $B$ by the marker example, with its deleted root omitted.
Together with $P$ this proves the lower bound of (1). If all budgets
equal $h$, the same argument can include **any single** root whose
chord $xz_x$ was not added. All non-special pairs still have guards.
Hence every chord is necessary, which forces loss of all $h$ of
its root incidences to those guards.

## Upper bound on either side

Keep $H_i$ exactly. Restore the edge $xp_x$ and all its original
guard edges at each root. For $b_x\ge h$, omit just the $h$ root
spokes to the guards of $xz_x$ and add $xz_x$. Use no other edges
at the roots. This is triangle-free. The guards are independent,
none of those kept at $x$ sees $p_x$ or the newly adjacent $z_x$,
and the indicated marker and $z_x$ are independent. The roots
are mutually nonadjacent.

The outside matching still contributes at most $M$. In each
nondeficient copy, fact 2 bounds the new independence by $B$.
In each deficient copy, adding one vertex costs at most one. This
proves equality. In particular the **top trace** $\{p_x,z_x\}$,
the multiplicity of its common neighbours with the root and the
ability to omit bare spokes determine an exact repair here.

## Two further consequences

**Neighbourhoods confined to the original links.** Even with unlimited
omissions of bare spokes, suppose each restored root can only be adjacent
to original host neighbours. The lower proof now includes *all*
roots. No new pair involving a root is allowed, and all nonedges between
old vertices of $X\cup P$ are protected by old guards. Thus the optimum
is $C+d$ even with arbitrary changes to the remaining old edges respecting
the old guard incidences. If only old-edge deletions are permitted the
same obstruction already works without guards, by fact 1 on each copy.
In particular the two-family test of [Joint.md](Joint.md) genuinely can
fail on both sides of a live step.

**Padding without losing the exact cost.** Following the padding idea
in the cited guard construction, take an arbitrary additional
triangle-free graph $A$, choose a maximum independent set $I$ there,
and extend every singleton row $\{u\}$ to $\{u\}\cup I$. Add no other
contacts to $A$. All new guard edges are bare, all edges in $A$ remain
bare, and no witness enters $A$. The cap is now $C+\alpha(A)$, by
restriction and by taking $I$ together with $P$ and the old safe
choices. Every member of $I$ shares a retained guard with each old or
deficient vertex of $X$ and with each member of $P$. Pairs in $I$ also
share guards. Consequently the lower bound gains $|I|$, and retaining
$A$ unchanged in the upper construction costs at most $|I|$. Formula
(1) holds with the increased cap, including the necessity of the
specified chords at equal budgets.

For fixed $d,h$ write $n_0$ for the original order and $a(n)$ for the
least independence number among triangle-free graphs of order $n$.
For every $n\ge n_0$ take $A$ extremal at order $n-n_0$. The enlarged
host has safe number between $a(n)$ and $a(n)+C$, by the free
construction and monotonicity of $a$. This bounded additive gap does
not imply proximity to $M_3$ in **order** at the chosen cap.

## Implication and limits

There is no fixed bound on the cost per deletion in a proof that
preserves all old guard edges. Even if old bare edges can also be
lost at a bounded rate $a$ per vertex, choosing $h>2a$ protects
every nonedge through at least one guard, and the same $C+d$
lower bound follows. The comparison problem permits free changes of
these edges. The construction gives no obstruction to that problem,
or even to keeping the induced terminal side with arbitrary new
neighbourhoods. Its high guard count is intentional. It gives no
claim about the structure of an order-minimal counterexample.

[release.py](release.py) checks the trace and cost mechanism on a
small **fixed signing** in which all star colourings fail. It does
not use this colourable test graph as a Folkman seed. Existence for
the live family uses the theorem cited above.
