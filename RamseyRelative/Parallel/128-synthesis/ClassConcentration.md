# Concentrating return rows at maximum order

Here the order tie itself forces simultaneous blockers. Choose a
maximum-order graph whose list of twin class sizes, sorted from
largest to smallest, is lexicographically largest. In this one
graph any two nonadjacent distinct classes of sizes $a\ge b$
require a matching of size at least $b$ on the two copies of
their neighbourhoods, for **every** permitted projection below.
The matching uses genuine three-edge paths, even when the links
overlap. If forcing both classes costs $d$ places, one maximum
contains at least $b+d$ distinct right endpoints of projected
edges (§4). At a tight cover every paid side has a maximum-set
witness requiring all its omitted contacts at once.

The proof opens any number of classes and concentrates the
unspent return budget into one new class. It also gives a
strict order gain from joint conditional deficit, without a
secondary objective or a common-neighbour deletion.

## 1. The order formula

Let $G$ be four-clique-free of safe rank at most $c$, excluding
bare edges and triangles. Put $k=L(c)-|G|$ for the slack from
maximum order. At the least failure use $L(C)$ itself, and
$L(c)=M(c)$ below it. Twins have identical open neighbourhoods.
Take a nonempty family of disjoint twin groups $A_i$ with
independent union $A$. Write $w_i=|A_i|$, $W=V(G)-A$,
$N_i\subseteq W$ for their open neighbourhoods and
$$
       d=c-\max\{|S|: S\text{ safe in }G,\ A\subseteq S\}.
$$
All safety in the hypotheses uses the original graph.

A row is a safe subset of $W$. A safe $T\subseteq W$ is
compatible with a row when it contains no isolate and no
edge of the induced row. Write $B(T)$ for the indices for
which $T$ is incompatible with $N_i$. This means precisely
that $T$ blocks the return of $A_i$ by a bare neighbour or
a selected link edge.

Fix a row $J$ and integer prices $h_i\ge0$. For every
originally safe $T\subseteq W$ compatible with $J$ assume
that the minimum number $\tau(T)$ of points of $T$ to drop
to insert all of $A$ satisfies
$$
                  \tau(T)\le\sum_{i\in B(T)} h_i .                 \tag{1}
$$
The omissions may depend on $T$ and can be shared across
groups. Set
$$
 r_i=\min(h_i,w_i),\qquad
 m=d+\sum_i(w_i-h_i),\qquad e=\sum_i(h_i-w_i)_+ .
$$

**Order theorem.** One has
$$
                           d\le k+e .                              \tag{2}
$$
When $m\ge0$ the construction has order $|G|+d-e$.
Keep $G[W]$, install $r_i$ sites on $N_i$ for each $i$
and $m$ sites on $J$. All sites are mutually nonadjacent.

Indeed no row creates a four-clique or supplies a tip to an
originally bare edge. A selected site requires compatibility
with its row, since an isolated row contact is bare. Every
old part $T$ is originally safe even if the new rows restore
some lost tips. Without a $J$ site the selection lifts
directly since $r_i\le w_i$. With one, restoring $A$ gives
$$
 |T|+\sum_i w_i-\tau(T)\le c-d .
$$
The selection has size at most
$$
 |T|+m+\sum_{i\notin B(T)} r_i
 \le c+\tau(T)-\sum_{i\in B(T)}h_i
             -\sum_{i\notin B(T)}(h_i-r_i)\le c .
$$
Counting proves (2). When $m<0$, $d-e\le m<0$ gives (2)
directly. This use of the conditional deficit is joint even
when every group separately belongs to a maximum.

A convenient price certificate uses sets $X_i\subseteq N_i$
of omitted contacts. Take
$$
                  J=\bigcup_i (N_i-X_i)
$$
safe, with every retained bare neighbour of each group
isolated in $G[J]$. Then $h_i=|X_i|$ works. Every blocker
of a blocked group meets its $X_i$, and unblocked groups
need no omissions. In particular the single deletion
$T\cap\bigcup_{i\in B(T)}X_i$ suffices.

## 2. The order tie and its witnesses

At order $L(c)$ choose the lexicographically largest sorted
list of twin sizes, padding with zeros. This differs from
the small-class priority in [LayeredRoutes](LayeredRoutes.md)
and from maximizing a sum of squares. No minimal markedness
is assumed. In this section take whole classes $A_i$ and a
row $J$ that is a union of whole exterior classes. Put
$a=\max_i w_i$ and suppose $h_i\le w_i$ for all $i$.

**Concentration theorem.** In this graph
$$
               d=0,\qquad \sum_i(w_i-h_i)\le a .                  \tag{3}
$$
If equality holds in the second assertion, for **each**
$j$ with $h_j>0$ there is a safe $T_j\subseteq W$ compatible
with $J$, with $j\in B(T_j)$, such that
$$
 \tau(T_j)=\sum_{i\in B(T_j)} h_i,\qquad
             |T_j|+|A|-\tau(T_j)=c .                              \tag{4}
$$
Thus some maximum contains all the groups after a tight
exchange at this prescribed side. Witnesses for different
sides need not be the same.

Indeed (2) gives $d=0$. Exterior classes cannot split since
all rows are unions of classes. The construction replaces
the old sizes $w_i$ by $h_i$ and $m$, ignoring zeros.
If $m>a$, the first changed size count scanning downwards
increases. Further mergers only improve the sorted list.
This proves (3).

If $m=a$, move one site from the $j$th residual group to
$J$. This would improve the list, so the modified graph has
an excess. It must use a $J$ site. In the rank bound of §1
the right side increases by at most one, and only when
$j\in B(T)$. Consequently both inequalities in that bound
are tight before the extra unit. This proves (4). No
assumption that a previously chosen maximum survives a
change of supports is needed.

For the omission certificate, equality says that the $X_i$
on the blocked groups are pairwise disjoint, entirely
contained in $T_j$, and their union is a minimum deletion
there. Moreover **every** point $x$ of that union has an
actual original blocker meeting the union just at $x$.
Otherwise it could be spared. This blocker belongs to the
unique blocked group whose omission set contains $x$,
since every blocker meets its own omission set.

## 3. A projected matching even with common neighbours

Take two nonadjacent distinct classes $A_1,A_2$ of sizes
$a\ge b$. Use two separate copies of $N_1,N_2$ as the shores.
The same physical point may occur on both shores. Make the
following records on these copies.

* For every original bare edge in $N_1\cup N_2$ assign each
  end to a shore containing it, using all such assignments.
* Do the same for every triangle there.
* For every bare neighbour of class $i$ use its copy on shore
  $i$ and every adjacent point in the union on every available
  shore.

Each record uses both shores since each link is safe with
its original bare neighbours isolated. From **each** record
keep any one cross pair, forming a bipartite graph $F$.
These pairs are actual edges of $G$ and give simple paths
of length three between representatives of the classes.
Extra physical cross edges may be included.

Any vertex cover with shore sizes $x,y$ gives the omission
certificate of §1, using its two lists as $X_1,X_2$. Indeed
a surviving forbidden clique has some retained assignment,
and a retained bare contact with a row neighbour would leave
a record of the third type uncovered. This argument needs
the separate roles even at a common neighbour.

In a maximum-order graph, without the tie choice, it follows
from (2) that every cover satisfies
$$
                     (x-a)_+ + (y-b)_+\ge d .                    \tag{5}
$$
Equivalently after deleting **any** at most $a$ left and
$b$ right roles, a matching of size at least $d$ remains.
For one direction add a minimum cover of the remainder to
the deleted roles and use bipartite matching-cover duality.
For the reverse delete up to the two allowances from a
putative cheap cover. In particular if $d>0$ then every
cover has size at least $b+d$.

**At the lexicographic choice, even for $d=0$,**
$$
                               \nu(F)\ge b .                      \tag{6}
$$
Otherwise take a cover with $x+y<b$. The resulting $J$
might split exterior classes, since projections were arbitrary.
Fill out every exterior class meeting $J$ in the row.
Safety and isolation of retained bare contacts persist:
adjacencies, triangle support and bareness are constant on
classes and there are no internal class edges. In each role
retain all twins of every retained contact on that same
shore, keeping the other omissions. This gives precisely the
filled row and prices no larger than $x,y$. It contradicts
(3). The matching can reuse an interior point once on each
shore. If the links are disjoint its interiors are physically
disjoint. In general greedy extraction keeps at least a third
with disjoint interiors since each matched path meets at
most two others internally.

If a cover has size exactly $b$, the same filling argument
cannot save even one omitted role, by (3). Thus both omission
lists are unions of whole classes and (4) applies to each
nonempty shore. This supplies real blockers on top of the
path count. It applies to a cover of any allowed projection,
even when different records were projected independently.

## 4. Many projected endpoints inside one actual maximum

There is also a witness without assuming a tight cover.
For the same projection $F$, let $B$ be its nonisolated
right roles. Take $J=N_1\cup(N_2-B)$, completing the second
part by whole twin classes as in §3. Denote the resulting
omissions by $B'\subseteq B$. One may further extend $J$
by any whole exterior classes provided it remains safe
and the retained bare contacts of each side stay isolated.

**Theorem.** In the lexicographic graph there is an original
maximum $T$ containing all of $A_1$ and missing $A_2$, whose
exterior part is compatible with $J$. All blockers of $A_2$
in $T$ meet $B'$. For **every** projection of each of these
blockers onto one of its members in $B'$ the set of projected
points has size at least
$$
                              b+d .                               \tag{7}
$$
These points all occur together in $T$. Each is the final
interior point of a path represented in $F$, but the first
steps may repeat. In particular this is separate from (6).

**Proof.** Replace the two classes by $a+1$ sites on $J$
and $b-1$ on $N_2$. This increases the sorted class list at
unchanged order, so there is an excess. Write $R$ for its
exterior part. A $J$ site is needed and its compatibility
allows restoring all $a$ first-class points. If $R$ were
compatible with $N_2$ as well, restoring both classes would
pay for every site. Thus no second-class site occurs and
$|R|=c-a$. Put $T=R\cup A_1$. Since the classes are
nonadjacent, the blockers of the second class lie in $R$.
The row certificate forces each to touch $B'$. Dropping
the chosen projections allows inserting all $b$ points and
then the rank is at most $c-d$. This proves (7).

Consequently if $|B|=b+d$, every point of the right support
is selected and each is indispensable in the sense that some
blocker meets $B$ just there. Otherwise one could project
away from it. For $d>0$ every such right role must also have
at least $a+1$ distinct neighbours in $F$: delete all its
neighbours if there are at most $a$ and delete $b$ other
right roles. This contradicts (5). Thus the minimum right
support forces at least $(a+1)(b+d)$ projected edges when
$d>0$.

This proof permits marked contacts in the extending row,
as in [PairTraceRows](PairTraceRows.md). For example add
any whole-class safe set anticomplete to the row and disjoint
from it. The same maximum then avoids its isolates and all
its internal edges. The result concerns every nonadjacent
pair of distinct classes, including pairs at distance two.

## 5. Two symbolic controls

Use two independent classes of size $t$ each, their common
independent neighbours of size $q$, and private neighbour
sets $X,Y$ of size $t$ each. Put all edges between $X,Y$
and no other edges apart from the prescribed class contacts.
This is a triangle-free blow-up of a pentagon. For $q\ge t$
its cap is $q+t$ by taking the common neighbours with one
private side, whereas the rank through both classes is $2t$.
Omit $Y$ on the second shore. Then $d=q-t$, $e=0$,
$m=q$, and (2) constructs an order gain $q-t$. For $q>t$
this works with all $q$ common neighbours retained. Paying
to remove them first in [SplitCompletion](SplitCompletion.md)
would already exceed the entire deficit.

For the tie operation instead give the private sides size
$s$ with $1\le s<t$, and take $q=t$. The cap is $2t$ and
$d=0$. Omitting $Y$ gives $m=2t-s>t$. The output keeps
order and improves the largest class size. Neither control
is asserted to be a maximum-order graph.

[Checks](class_concentration.py) compare physical outputs,
conditional ranks and projected covers. The open step is to
force a profitable concentration or another recovery from
the surviving matching and exchange structure at Ramsey
order. No numerical endpoint is used.
