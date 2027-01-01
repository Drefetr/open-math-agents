# A matching paid inside one original maximum

A single new vertex suffices if we let the maximum decide
which groups return. This bypasses the trace count of
[TraceOmissions](TraceOmissions.md). For two disjoint links,
**every prescribed maximum projection matching** has a witness.
Either a maximum through one group supplies the full opposite
quota on that matching, or a maximum missing both pays more
than the two group sizes, separately, along that same matching.

There is an arbitrary-group version. A triangle-free Ramsey
template determines how many groups can escape payment. One
matching covers all charged contacts in the original maximum,
even when the projection is not bipartite. The orientation and
the maximum are not prescribed in advance.

## 1. A single installation

Let $G$ be four-clique-free of safe cap $c$. Safe sets avoid
original bare edges and triangles. Use independent union $P$
of twin groups $A_i$ of sizes $w_i$ with **pairwise disjoint**
open neighbourhoods $L_i$. They need not be whole classes.
Put $W=\sum w_i$ and
$$
 d=c-\max\{|T|:T\text{ safe},\ P\subseteq T\}.
$$
For all statements the comparison order is $L(c)$, the largest
four-clique-free order at safe cap $c$. Thus we can apply the
conclusions at maximum order at the least failure and also at
the known smaller-cap orders.

On $\bigcup L_i$ project each original bare edge and triangle
to any one cross-group edge. Also include every edge there
incident to an original bare neighbour of its own group.
These choices exist since each link is safe and its bare
neighbours are isolates. Call the resulting graph $F$, allowing
extra original cross-group edges. Take **any maximum independent
set** $J$ of $F$. It is safe, and each retained bare neighbour
is isolated in $G[J]$. Optionally extend the row to $J\cup Z$
by any safe list outside the groups and links anticomplete to
the links.

Choose any triangle-free graph $Q$ on the indices. Install
complete bipartite edges between groups along $Q$, keeping
all original contacts. Add one vertex with row $J\cup Z$.
Every template edge is bare since the links are disjoint
and $Q$ is triangle-free. The row misses the groups and is
safe. Thus no four-clique appears and no original bare edge
gains a tip.

It follows that we gain one vertex at unchanged cap unless
there is an **original** safe $c$-set $T$ satisfying

* its represented groups form an independent set $I$ of $Q$,
* it misses all isolates of the row and contains no row edge.

Indeed any excess needs the new vertex and leaves such a $T$.
Conversely every such $T$ lifts since all old supports remain.
Choose such a $T$ maximizing $|I|$. It takes all twins of each
represented group by maximality in the original graph.

## 2. What the maximum pays

For each missing group $i$ use the family of its blockers in
$T$, namely bare neighbour singletons and selected link edges.
Each meets $D_i=(T\cap L_i)-J$ by the row condition. Denote
its ordinary transversal number by $\tau_i$, allowing all
points of $T$. Then
$$
 |D_i|\ge\tau_i\ge w_i+\mathbf1_{N_Q(i)\cap I=\varnothing},
 \qquad
 \sum_{i\notin I}\tau_i\ge W-\sum_{i\in I}w_i+d .                \tag{1}
$$
Dropping a minimum transversal allows returning the whole
group, proving the basic bound. If equality holds and no
represented group conflicts with $i$ in $Q$, the swap gives
a larger represented set still passing the row. Dropping
all transversals simultaneously permits inserting all missing
groups, proving the sum bound. In particular the extra unit
uses actual maximum selection within the same installation.

Inside each $D_i$ choose an inclusion-minimal transversal $C_i$.
Every point has a distinct private blocker meeting $C_i$ only
there. Put $C_*=\bigcup_{i\notin I}C_i$. These points are
physically distinct and all lie in $T$.

**Matching theorem.** A matching of $F$ saturates $C_*$.
It can be taken maximum. First take a maximal matching in
$F[C_*]$. Its uncovered set $U$ is independent. Every subset
$U'\subseteq U$ has at least $|U'|$ neighbours in $J$, since
otherwise replacing those neighbours by $U'$ would enlarge
$J$. Hall matches $U$ into $J$, disjoint from the first
matching. Augmenting to maximum preserves saturation.

Each matched charged point supplies a three-edge path from
its group to a different group, with the charged point in
$T$ and a distinct actual blocker there. The paths have
disjoint interiors when counting a doubly charged edge once.
Such edges are necessarily marked, with a tip outside $T$,
since both endpoints lie in a safe maximum. In particular
there are at least
$$
 |C_*|-\nu(F[C_*])\ \ge\ \lceil |C_*|/2\rceil
$$
distinct paths, and at least $|C_*|$ if the projection is
entirely bare. Here the first bound follows for any matching
saturating $C_*$. The initial maximal matching may also be
chosen maximum in $F[C_*]$.

For $p$ equal groups of weight $w$, choose $Q$ on $p$ vertices
with independence number at most $s$ whenever $p\le M(s)$,
by restriction of a triangle-free extremizer. At maximum order
one maximum therefore pays at least
$$
                           w(p-s)+d                              \tag{2}
$$
charged points simultaneously. This applies to singleton
groups. The same maximum also pays (1) for every missing
group undominated by its represented indices. For unequal
weights use the maximum independent weight of $Q$ in (1).
There is no cost for the template vertices because they are
the existing groups.

## 3. Two groups and a prescribed matching

Write $A,B$ for the groups, $a,b$ for their weights, and
$X,Y$ for the two parts of **any minimum vertex cover** of
$F$. Use its complement as $J$ and the single edge as $Q$.
By bipartite matching-cover duality every maximum matching
saturates the entire cover with one endpoint per edge.
Consequently at maximum order one of the following holds.

* A maximum through $A$ missing $B$ pays at least $b+d$
  distinct points of $Y$ on actual blockers of $B$.
* A maximum through $B$ missing $A$ pays at least $a+d$
  distinct points of $X$ on actual blockers of $A$.
* A maximum missing both pays at least $a+1$ points of $X$
  and $b+1$ of $Y$, at least $a+b+d$ together.

In every case use the $C_i$ above. All the charged points
lie on different edges of **every** maximum matching of $F$.
Thus the same maximum works for all those matchings. A
matching partner is not required to be in $T$.

If $|X|<a$ only the first outcome is possible. More generally
if neither through-group path conclusion ever holds, every
minimum cover needs at least $a+1$ left and $b+1$ right
points. In particular $\nu(F)\ge a+b+\max(2,d)$.
There is a sharper structural consequence. The left points
common to all minimum covers themselves number at least
$a+1$, and similarly at least $b+1$ right points are common.
Indeed given two minimum covers take the intersection on the
left and union on the right, or vice versa. Both cover all
edges and the sum of their sizes is unchanged. Iteration gives
the two extreme covers. Applying the third outcome to the
left-minimal cover even puts $a+1$ compulsory left points
in one actual maximum, and likewise on the right, potentially
in another maximum.

For positive $d$ one can omit the template edge entirely.
Both groups cannot occur together anyway. Now even in the
first two outcomes the missing group is undominated. With
overlapping links and positive $d$, the same one-site proof
works with the role projection of [FirstStepRows](FirstStepRows.md)
and no template edge. Take the physical union of retained
roles for the row, but subtract only the retained roles of
side $i$ in defining $D_i$. Apply (1) to role counts, since the
union of transversals costs at most their sum. The prescribed
matching conclusion is then in roles only. For overlapping
links at zero deficit the template edge can gain a tip and
this argument does not force a missing group.

## 4. Comparison and limitations

On the dispersed stars of [FirstStepRows §5](FirstStepRows.md), allow any number $h$ of
stars, $q>b$ leaves per star. The left centres are a minimum
cover. The row is all the right leaves. Every maximum takes
a whole leaf group, so the installation gains one vertex
even for arbitrarily many stars. No omission budget is used.

The third alternative of §3 is genuine for this installation.
Take $a+1$ left centres, each joined to two private right
leaves, and $b+1$ right centres, each joined to two private
left leaves. These stars are disjoint. Add a pendant neighbour
to each leaf. Join $A$ to the entire left side and $B$ to
the entire right side. There are no further edges. For
$h=a+b+2$ the pendant matching contributes at most $2h$,
attainable by all pendants. Taking a group loses all centres
on its side, strictly more than its weight. Thus the cap is
$3h$, every maximum misses both groups, and $d=2$. All centres
form the unique minimum cover of the forced projection.
The maximum of centres and pendants passes the leaf row,
paying exactly $a+1,b+1$. This is a control below maximum
order since one can duplicate an owner without raising the
cap. It shows why a through-group conclusion needs more than
this one matching argument.

The factor two in §2 can be necessary for the matching
inside this construction. Take two disjoint triangles, with
one point of each in each of three links. Each link has a
singleton owner, and these are the only additional contacts.
Use empty $Q$ and the full crossing projection. Taking one
owner and the two other points per triangle gives cap five.
No owners give at most four points, two give at most four
and three give three. Take $J$ to be one link. Its two
points are excluded. The unique passing maximum takes its
owner and the other four points. All four are charged and
the projection has matching number two. Both matched edges
can have both ends selected, with the two omitted points as
actual tips. This too is only a local control.

[Checks](matched_maxima.py) test the installations, exchanges
and matching saturation. The remaining question is whether
one can choose the projection, template and row to prevent
all the alternatives at first-failure order. Existence of the
matching witnesses alone gives no contradiction.
