# Packing trees for simultaneous conditional deficits

A common lower bound of $p-1$ on the additive conditional deficits
forces **$p$ spanning trees with mutually disjoint path interiors**,
even when all the neighbourhoods overlap. At unequal prices the
labels may be scheduled in arbitrary groups, with a precise convention
for paths ending outside a group. The same thinning of first steps
works for every schedule. At maximum order a choice of extremizer
also permits any one interior point of a class of size less than $p$
to be forbidden in the whole packing.

This uses the rank payment of [DeficitRoutes](DeficitRoutes.md)
and the subpartition argument of [RootedPaths](RootedPaths.md).
It does not assume that every extra path goes directly to the
root. The alternative to routing is an actual order gain.

## 1. Statements

Let $G$ be four-clique-free with safe rank at most $C$, excluding
bare edges and triangles. Let $\{o\}\cup P$ be independent, $P$
nonempty. Suppose positive integers $d_i$ satisfy
$$
 C-|S|\ \ge\ \sum_{i\in B}(d_i-1)
 \quad(B\subseteq P,\ S\text{ safe in }G,\ \{o\}\cup B\subseteq S).
                                                                    \tag{1}
$$
These are joint hypotheses. Individual deficits alone do not imply
(1). Write $p=\min_i d_i$, $k=L(C)-|G|$.

Use the following paths with interiors outside the labels.

* From $o$ to $i$ use two or three edges. On a three-edge path
  the second interior point lies outside $X=N(o)$.
* Between nonroot labels use a common neighbour outside $X$.

A schedule is any list of nonempty sets $P_t\subseteq P$, each
$i$ occurring at most $d_i$ times. In layer $t$ identify all labels
outside $P_t$ with $o$, retaining the actual endpoints on the
paths. Discard loops. Seek a spanning tree on $P_t$ and that
contracted root. The interiors used anywhere in the schedule
must be pairwise disjoint. Shortage means the total number of
edges missing from the trees when using forests.

**Order theorem.** Every schedule admits shortage at most $k$.
More precisely if its minimum shortage is $b$, one can construct
a graph at cap $C$ of order at least $|G|+b$. At maximum order:

* Take $p$ full layers. This gives $p$ genuine trees on all labels,
  with no contractions and all interiors disjoint across trees.
* Additionally take $d_i-p$ singleton layers at each $i$. This
  simultaneously pays those extra requests by paths to the root
  or to another label, using none of the previous interiors.
* If no nonroot labels share a neighbour outside $X$, every
  singleton path goes to the actual root.

At the least failing cap take maximum order and **lexicographically
minimize the counts of twin classes of sizes $1,2,\ldots,C$**, in
that order. Twins have identical open neighbourhoods. Class sizes
are at most $C$ by independence. This choice uses neither minimum
marks nor maximum sum of squares.

**Avoidance theorem.** For labels in distinct twin classes, the
entire packing at this order can avoid any one prescribed interior
point in a class of size strictly less than $p$. In fact every
nonempty tight cut below deletes only whole classes of size at
least $p$, and all its nonroot blocks are singletons if $p>1$.
The point to avoid is fixed before routing. Different omissions
need not have the same packing.

## 2. Weighted cuts and their order payment

For each physical point $y$ outside $X$ and the labels with
$S_y=N(y)\cap P$ nonempty, set $A_y=N(y)\cap X$. For each
$x\in X$ seeing $i\in P$ add a formal colour with $S_y=\{i\}$,
$A_y=\{x\}$. A physical colour can connect two labels of $S_y$
or connect the root via a first step in $A_y$ to a label of
$S_y$. A formal colour uses just its first step. Every colour
and every first step has capacity one.

Use disjoint nonempty blocks $\mathcal B$ of labels, possibly
none, with union $U$, and first steps $Z\subseteq X$. Count a
colour once in $q$ if for some block $B$
$$
       S_y\cap B\ne\varnothing,\qquad
       S_y-B\ne\varnothing\ \text{ or }\ A_y-Z\ne\varnothing .
$$
Define
$$
 w(\mathcal B)=p|\mathcal B|+\sum_{i\in U}(d_i-p),\qquad
 b_*=\max_{\mathcal B,Z}\{w(\mathcal B)-|Z|-q\}.                 \tag{2}
$$
The empty cut allows zero. In fact at uniform demands $b_*$
is the exact shortage for $p$ full layers.

Delete $D$ consisting of $Z$, all paying physical colours and
the first steps of all paying formal colours. Its size is at most
$|Z|+q$. Surviving neighbourhoods $J_i$ of labels in $U$ are
disjoint from and anticomplete to the surviving $J_o$. Moreover
neighbourhoods belonging to different blocks are disjoint. These
follow respectively from formal payments, surviving first steps
and physical colours crossing blocks.

Choose a representative per block, and join each to $o$.
Install $d_i$ independent sites for a representative $i$, and
$d_i-1$ for every other $i\in U$, all sites mutually independent.
Each sees $J_o\cup J_i$ and, **for representatives only**, the
representatives of all other blocks. In the distinct-class setting
join whole original label classes in place of the single labels
on the new root edges and the extra representative contacts.
No deleted point belongs to any label class in that case, since
every deleted point sees some label and the labels are independent.

All added root edges and extra representative contacts are bare
by disjointness of the indicated neighbourhoods. Inside each
site row the only edges are internal to one surviving neighbourhood
and already have an old tip. Thus there is no four-clique and no
original bare edge receives a new tip.

For any safe selection using sites, let $B$ consist of the labels
of the used types. Restore $o$ and all of $B$ to its old part
in $G$. Each corresponding bare neighbour was excluded and each
link edge would have made a triangle with a used site. Two restored
labels cannot conflict together. The number of sites used is at
most $\sum_{i\in B}(d_i-1)$ plus one per represented type whose
label is a block representative. For two or more such types all
their representatives are absent. For one, either it or $o$ is
absent. Hence the restoration and (1) pay for every selected site.
With none used the original cap applies directly.

The number installed is
$$
 |\mathcal B|+\sum_{i\in U}(d_i-1)
     =w(\mathcal B)+(p-1)(|U|-|\mathcal B|).                     \tag{3}
$$
Thus (2) gives a gain of at least $b_*$, with the empty cut
implemented by doing nothing.

## 3. One choice of first steps

Thin the incidences $x\in A_y$ to an inclusion-minimal family
preserving $q+|Z|+b_*\ge w(\mathcal B)$ on all tests. No first
step then belongs to two lists.

Here are the details, since the extra demands can interfere with
uncrossing if placed outside the blocks. For two tight tests take
the bipartite intersection graph on their blocks. Form the union
test using the unions in each component and $Z_1\cup Z_2$, and
the intersection test using each nonempty pairwise intersection
and $Z_1\cap Z_2$. The new total number of blocks is at least
the old one by counting components plus edges. The two new label
unions are exactly $U_1\cup U_2,U_1\cap U_2$. Thus the total
weight cannot decrease.

For each colour either new payment needs an old payment. A
crossing out of a union leaves a constituent block, and leaving
an intersection leaves at least one constituent. A first step
surviving a union deletion survives both deletions, and one
surviving the intersection survives at least one. If both new
tests charge, the colour touches both old tests at the intersection.
Nonpayment on either old side would confine its whole label set
to that block and all its first steps to that deletion, precluding
union payment. So total charges cannot increase. Both new tests
are tight by modularity of deletion costs.

Each retained incidence has a tight test that would fail upon
its removal. Its label set lies inside one block and its unique
surviving first step is the given one. If two colours require
the same step, the union test still confines both and preserves
just this step for each. Adding the step to the deletion costs
one and saves at least two, contradicting tightness. This proves
the thinning claim. This argument uses only the cut inequalities
and works also with a prescribed point unavailable.

## 4. Simultaneous layers

Make a separate copy of each contracted layer graph, allowing
all edges supplied by the thinned colours. A colour is shared
across all copies. An edge to the contracted root can come from
a genuine root route or from a two-step path to an outside label.

Take any partition in each layer and lift it to all labels by
putting the outside labels with the root. Take their common
refinement and use its nonroot blocks $\mathcal B$. A colour
crossing this refinement crosses some layer partition, since a
separated pair must be separated somewhere. The converse also
holds. Thus the number of distinct crossing colours is $q$ with
$Z=\varnothing$ for the refinement.

The total number of nonroot parts across layers is at most
$$
              \sum_{B\in\mathcal B}\max_{i\in B} d_i
                   \ \le\ w(\mathcal B).
$$
Indeed charge each nonroot part to one refinement block inside
it. Every member of a charged block occurs in that layer, and
the same block is charged at most once per layer. The second
bound follows by taking the largest surplus above $p$ in each
block. Thus the total part demand exceeds the crossing colours
by at most $b_*$.

The rainbow forest argument of [TreeContacts, §3](TreeContacts.md)
now applies on the disjoint copies. Add $b_*$ universal dummy
colours within the layers. If a maximum rainbow forest still
fails to connect some layer, remove all $a$ forest edges reachable
in the exchange proof there. The resulting components have at
least $a+1$ nonroot parts in total and at most $a$ crossing
colours, impossible. Drop dummy edges. Thinning ensures that
different colours use different first steps whenever needed.
This proves the theorem. For uniform full layers the reverse
bound in (2) holds because each tree needs one crossing per
nonroot block in aggregate, and each crossing uses either a
counted colour or a distinct step of $Z$.

## 5. Equality and the forbidden point

Use the lexicographic choice in §1 and distinct label classes.
At a nonempty tight cut we have
$$
       |D|=|Z|+q=w(\mathcal B).
$$
Otherwise (3) gains order. For $p>1$ it also forces singleton
blocks. The set $D$ is a union of whole twin classes. On physical
colours this follows from identical lists. On first steps, a
deleted point outside $Z$ was charged by a formal colour, so
all its twins are deleted. If a member of $Z$ has an undeleted
twin, removing that member from $Z$ introduces no formal charge
since its twin would already be deleted. No new physical charge
is possible since any list containing that member also contains
the surviving twin. This contradicts tightness.

All surviving classes stay intact by the whole-class construction
in §2. When $p>1$ every new type has multiplicity $d_i\ge p$.
If a class smaller than $p$ was deleted, consider the smallest
deleted size. Before any mergers its count has fallen with no
change at smaller sizes. Every subsequent merger of two classes
strictly improves the lexicographic objective too. This contradicts
the chosen extremizer. For $p=1$ the size assertion is automatic.

Now forbid one point of a class smaller than $p$. A violating
cut after omitting a physical colour would have been tight with
that colour paying. For a forbidden first step put it back into
$X$ and add it to the test deletion $Z$. No newly restored formal
colour pays and no physical payment changes. Again the old test
would be tight and delete this point. Both are impossible.

In particular for two nonadjacent vertices of distinct classes,
with joint deficit $h$, the $h+1$ disjoint short paths can avoid
any one point in a class of size at most $h$. If a minimum set
meeting those paths (meaning all admissible routes) has size
$h+1$, it is one entire class of that size. Indeed such a
separator consists of common neighbours and a cover of the
remaining crossing edges. Put its first steps into $Z$. All
paying colours must be remaining separator points, giving a
tight test with precisely that deletion. At distance three,
all active crossing edges are therefore incident to that class,
and twin equality makes the active graph complete bipartite.

## 6. Application to the cleared graph

For two labels, clear the contacts between the two neighbourhoods
after deleting all common neighbours $K$ as in
[ClearedContacts](ClearedContacts.md). Take no replacement
contacts. Suppose $D$ outside the labels and $K$ hits both
families of missed selections at deficit $h$. Write $m=h+1$.
For distinct pivot classes in the lexicographic extremizer,
if $K\cup D$ is a union of
whole classes, then
$$
 |K|+|D|\ge m+1
 \quad\text{unless }K\cup D\text{ is one class of size }m .
$$
Indeed the cleared graph after deletion has both cap bounds.
The two surviving neighbourhoods are disjoint and anticomplete.
Join the pivot classes completely and add $m$ identical sites
seeing the neighbourhood union. The same restoration as in §2
applies in the cleared remainder. When the pivot classes are
distinct, no other surviving class splits under clearing, since
each shore is a union of classes. Equality in order therefore
rules out losing
any class smaller than $m$. The deletion may contain other
members of a pivot class only if the whole-class hypothesis is
dropped.

There is a second extremal choice for **unmarked labels**.
Minimize marks first at maximum order, then use the lexicographic
tie-break. All constructions in §§2 and 5 use independent site
rows in this case. Thus no added edge is marked. Equality cannot
delete even one marked point. The packing in §1 may consequently
avoid any one marked point as well as having the small-class
avoidance option, with one omission at a time.

In the two-label clearing test with unmarked pivots, take
**any** legal replacement $Q$ of either form in
[ClearedContacts, §2](ClearedContacts.md), including the empty
graph. If clearing destroys any mark then
$$
              |K|+\tau(\mathcal W_Q)\ge m+1 .
$$
In particular this holds if a crossing edge has an exterior
triangle tip in the input. Indeed at equality with $m$ instead
of $m+1$, delete a transversal of the missed selections, even
one taking partial classes. The two cap bounds hold in the
remainder. All contacts installed by $Q$ are bare, and the
split or ordered rows are independent because each shore is
independent and their omissions cover the remaining contacts.
Joining the individual pivots and installing all $m$ sites
therefore returns to maximum order with strictly fewer marks.
This argument needs neither the class assumption nor distinct
classes. The same strict bound holds if every transversal at
the equality price deletes a marked point of the input.

For example, keep any suppressible subset of the original bare
crossing edges. Assume $h$ was a valid original deficit through
both avoiding $K$. After any further deletion of at most
$m-|K|$ nonpivots some missed selection remains if clearing
destroyed a mark. It has order $C+1$ because the lower family
is empty. It either contains an omitted original bare crossing
or contains an original crossing triangle $uvt$ with $u\in U$,
$v\in V$ and $t$ outside both shores. Indeed only conflicts
using erased contacts could have disappeared. In the triangle
case **both** $ut$ and $vt$ must still have tips in the cleared
graph by safety there. They have distinct tips by four-clique
exclusion in the input. Thus this obstruction records actual
exterior witnesses for a common choice of wiring and deletion.
The selection here is frozen in the cleared graph before the
further deletion. Its supporting tips need not survive that
deletion.

## 7. Scope

This proves a common packing for overlapping neighbourhoods. It
does not produce extra direct root paths at arbitrary unequal
demands. It also leaves open how to force a routing shortage or
an affordable clearing in a maximum-order counterexample.
The equality argument is for the full physical lists. Arbitrary
projections can split twin classes.

[Checks](layered_routes.py) compare the weighted cuts and thinning
with direct simultaneous forest optimization and test the class
structure of minimum two-label separators.
