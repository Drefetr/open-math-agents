# Testing private maxima by selected pairs

The projected odd-cycle obstruction of
[JointTracePaths](JointTracePaths.md) can be arbitrarily
expensive on **every** singleton projection, yet one row
per label gives a strict order gain. The missing choice is
to exclude the simultaneous occurrence of two endpoints
of a marked edge. This works without deleting their
supporting tip.

We give a common constraint system for a whole set of labels,
a path consequence at maximum order, and a realization lemma
for arbitrary equal-size families of safe traces on a marked
base. The separation in §4 has an arbitrary number of labels
and all proper subsets of its target requests are feasible.

## 1. A two-colour test with pairs

In a four-clique-free graph $G$ of safe rank at most $c$,
safety excludes triangles and bare edges. Let $P$ be
independent with disjoint open neighbourhoods. At each
$i\in P$ allow points of
$$
 R_i\subseteq V(G)-N_G[P],\qquad
           \operatorname{dist}_G(i,R_i)\ge3 .
$$
Infinite distances are allowed. A private maximum at $i$ is
a safe $c$-set $T$ with $T\cap P=\{i\}$.

Choose active labels $I\subseteq P$. For every private maximum
at each active $i$ nominate either a singleton or the endpoints
of an edge, contained in $R_i\cap T$. Such an edge is necessarily
marked. Write $V_i$ for the union of nominations at $i$.
Colour the physical points red or blue, with the following
constraints within each $V_i$.

* The ends of each nominated pair have equal colours.
* Each edge incident to a nominated singleton has opposite
  colours at its ends. So does every original bare edge.
* No triangle is monochromatic.

For a deletion $Y$ off $P$ discard all nominations belonging
to maxima meeting $Y$ and rebuild the lists and constraints.
All edge statuses in the rules remain frozen in **$G$**.
Then
$$
         L(c)\ \ge\ |G|+|I|-|Y|                                  \tag{1}
$$
if the remaining system has a solution, where $L(c)$ is
maximum four-clique-free order at safe cap $c$. It suffices
to nominate for surviving maxima alone. At $Y=\varnothing$
this is an exact existence test for the operation below, over
all nominations. For a fixed nomination system without
triangles in the lists, consistency is precisely even parity
of the number of opposite constraints on every constraint
cycle. This follows by propagating colours along a spanning
forest, retaining parallel constraints.

**Construction.** Keep $G-Y$. At each active label $i$
install a copy seeing its surviving original neighbours and
every other label. Add the red points in $V_i$ to the
neighbourhood of $i$ and the blue ones to the copy's
neighbourhood. Copies are mutually nonadjacent. More generally
allow any two lists of these colours in $R_i-Y$ whose individual
induced graphs have no triangle and no originally bare edge.
The colours must agree wherever a point is listed more than
once.

No copy-to-other-label edge has a tip. The original links are
disjoint, list points miss the labels, and a common list tip
would have to be both red and blue. Every triangle using a
new contact therefore uses two points of one colour list or
two members of one surviving original link. Its old edge was
already marked in $G$. There is no four-clique since these
parts are anticomplete and individually triangle-free.
In particular an edge losing all old tips in $Y$ can be
supported again, but no originally bare edge can be promoted.

Project selected copies to their labels. The projected set is
safe in $G$ since each copy tests every surviving original bare
neighbour and every selected link edge. An excess must take
a double at $i$, which excludes every other label and every
other copy. Its old part is a private maximum at $i$ avoiding
$Y$. The nominated singleton is isolated in its own colour
list, so it cannot occur with the double. A nominated pair
forms a triangle with one of the two representatives, again
impossible. This proves (1).

Conversely without deletion, if a private maximum contains
neither an isolate nor an edge of either colour list at its
label, it lifts to an excess with the copy. Its original link
contacts retain all their supports and any selected list
contact has a tip in the list. Thus a successful installation
supplies a nomination in every private maximum. Restricting
the lists to the nominated points preserves the stated
constraints. With deletion the one-way price suffices, since
an originally safe maximum may have lost a necessary tip.

## 2. Consequence for simultaneous paths

Take independent targets $D$ at distance at least three from
all labels and use
$$
 R_i=D\cup\{x\in N_G(D):\operatorname{dist}_G(i,x)\ge3\}.
$$
A blocker for $d\notin T$ means a bare neighbour in $T$ or
two points of $T$ forming a triangle with $d$. Call a blocker
remote if all its points have distance at least three from $i$.

Seek a private maximum at $i$ missing $D$ in which **no
blocker of any target is remote**. As in TracePaths, project
each blocker to a point within two steps of $i$. For any
subset of targets the union of the projected neighbours
can be dropped to insert the whole subset. The cap therefore
gives Hall and a matching of all targets to distinct points
of this one maximum along three-edge paths from $i$.
The first steps need not be distinct. A marked target may
have remote neighbours in the maximum, provided they do not
make a complete remote blocker.

Every failure supplies nominations for §1. Take a selected
target if possible, otherwise a remote blocker, optionally
shrinking a pair to one endpoint. Put $k=L(c)-|G|$. For
**every** set $I$ of failing labels, every such system still
needs at least $|I|-k$ vertex deletions to become consistent,
even discarding a constraint's source whenever its whole
maximum is hit anywhere. This follows from (1), including
at the least failure with $|G|=L(C)$ and at smaller caps
with $L(c)=M(c)$. Maxima for different labels may differ.

One useful sufficient test at full order is local to a label.
Let $A=R_i-D$. If $A$ is originally safe and each point of
$A$ bare-adjacent to any target is isolated in $G[A]$, take
$D$ red and $A$ blue. A private maximum as above must exist,
since every failure would be excluded by these two lists.
The test allows unbounded chromatic number inside $A$.
It can also be used across many labels with the same target
set, since the colours agree. The more flexible nomination
test does not require the entire remote union to be safe.

## 3. Realizing traces while preserving marked edges

Let $K$ be any finite four-clique-free graph on $U$ and
$\mathcal A$ a nonempty family of safe sets there, all of
size $a$. There is a four-clique-free extension in which
the traces of maximum safe selections on $U$ are **exactly**
$\mathcal A$. No edge in $K$ changes status and all edges
added in this step are bare.

Use $m=|U|-a+1$ independent levels, with no edges between
levels. On each make one option for each $A\in\mathcal A$,
using the [binary switches](ContactTables.md) on the options.
These are leaves of a full binary tree. At each internal
node place a disjoint edge and join its ends to the options
in the respective child subtrees. There are no tree edges.
For each option $z_A$ and $u\in U-A$ install a length-three
path from $z_A$ to $u$ with two private internal vertices.
The subdivision avoids introducing triangles when $U-A$
has edges. An internal pair contributes one except when both
terminals are selected, when it contributes zero.

Write $b=|\mathcal A|-1$ for the switch count per level and
$J$ for the total number of paths over the levels. At any
safe exact trace $S\subseteq U$ the conditional maximum is
$$
         |S|+J+mb+m\,{\bf1}_{\{\exists A\in\mathcal A:S\subseteq A\}}.
                                                                    \tag{2}
$$
Indeed with $t>0$ options selected in one level exactly $t-1$
switches lose both ends, by counting branching nodes in their
spanning subtree. Thus the gross bonus is one. It survives
when a single compatible option can be chosen. Otherwise
at least one path unit is lost with any nonempty choice and
choosing no options attains the baseline. The levels optimize
independently. Since $a+m>|U|$, (2) proves the assertion.
This is polynomial in the explicitly listed family and the
base order, with no Ramsey-order claim.

## 4. An unbounded separation on one graph

Fix $l\ge1$ and take a triangle-free graph $F$ on $X$ of
chromatic number at least $l+3$. Such graphs result by
iterating the following construction from an edge. Add one
independent shadow per vertex seeing its old neighbours, and
an apex seeing all shadows. There is no triangle. A colouring
with the old chromatic number would allow recolouring every
old vertex of the apex colour by its shadow's colour, removing
that colour from the old graph. One extra colour clearly
suffices.

Keep $F$. For every edge $e$ add a target $d_e$ adjacent
to its ends and a point $a_e$ adjacent only to $d_e$.
Write $D=\{d_e\}$ and $A=\{a_e\}$. This base is four-clique-free,
each edge of $F$ is marked and each $d_ea_e$ is bare. Use §3
on $U=X\cup D\cup A$ for the safe traces
$$
                       S_e=e\cup(A-\{a_e\}) .
$$
All have the same size $a=|D|+1$. Make one modification
to §3. Retain $m=|U|-a+1$ but omit **all** paths ending at
targets, so their links stay exactly as prescribed. In (2)
use the actual path count and test $S-D\subseteq S_e$ for
some $e$ instead. This preserves the same proof of (2).

When this test holds, each selected $d_f$ with $f\ne e$
requires $a_f$ missing from $S_e$, and selecting $d_e$
requires at least one endpoint of $e$ missing. These losses
are distinct, so $|S|\le a$. With the bonus absent no trace
can be optimal. Thus among maxima avoiding $D$ the traces are
exactly $S_e$. Other maxima can meet $D$, a case we retain.
Denote the extension by $H$.

Add $l$ independent labels $P$, each with a private pendant
leaf. For every $w\in V(H)-(X\cup D)$ add $l$ points $t_{iw}$,
one adjacent to each respective label $i$ and to $w$.
Also add $l$ independent points per $w$, each seeing all
$t_{iw}$ for that $w$ and nothing else. No additional
triangle occurs. The label links are disjoint. Outside
$N[P]$ the points at distance at least three from any fixed
label are exactly $X\cup D$. Indeed $w$ and its additional
independent points are within two steps of each label.

The new cap equals that of $H$ plus $l$ for the pendant
edges and $l$ per $w$ for the complete bipartite blocks.
This upper bound is attained over **each** trace $S_e$
with any prescribed single label, the pendant leaves of the
other labels and the independent side opposite the $t_{iw}$.
Conversely every maximum must attain the old cap inside $H$.
Thus at each label the private maxima missing $D$ have
precisely the edges of $F$ as traces on the allowed region.

For every proper subset of targets choose an omitted $d_e$.
On the maximum for $S_e$, every requested $d_f$ has the
near bare blocker $a_f$ with path $i,t_{i a_f},a_f,d_f$,
and no selected pair completing a triangle there. For the
full set each private maximum avoiding $D$ fails at its
own $d_e$: the only selected neighbours there are the two
remote ends of $e$.

**Singleton obstruction.** Every singleton projection must
contain a vertex cover of $F$ at each label, just to hit
the $S_e$ maxima. Its induced graph has chromatic number
at least $\chi(F)-1$ since the complement is independent.
It therefore costs at least $\chi(F)-3\ge l$ vertices to
make bipartite. This meets the old odd-cycle bound even for
every nonempty subset of labels. No bipartite list at
even one label hits all private maxima without deletion.

**Pair gain.** Use $D$ red and $X$ blue at every label.
The former excludes every maximum meeting $D$. The latter
contains the selected marked edge on each remaining maximum.
It is safe even at arbitrarily large chromatic number.
Formula (1) gains $l$ vertices with no deletion on this
same opening.

The family is below maximum order. We separate the old
projection price and the no-deletion tests. A different
opening or a deletion destroying entire private maxima
could also help. At first-failure order the remaining issue
is whether the mixed singleton and pair constraints can
resist every affordable simultaneous choice. [Checks](pair_trace_rows.py)
test the installation, realization and separation.
