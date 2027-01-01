# Simultaneous returns by exchanging the exterior

[RecordSplits](RecordSplits.md) allows many pivots to return to
one exterior selection. Here even a **single** return may need to
change that selection. Different returns may use the same replacement
points, or displace different exterior points. There is a way to
combine these exchanges. The loss is bounded by a packing of actual
triangles with opposing choices, disjoint on the exterior side.
One triangle cannot be billed for arbitrarily many pairs of disagreeing
certificates.

The application installs a common Ramsey graph. Section 5 gives
unbounded order gain even with no initial rank drop and a single
selection blocking every pivot individually. The packing obstruction
is necessary for a failed comparison under the stated tests. We do
not force those tests to succeed in every first failure.

## 1. The exchange lemma

Work with one four-clique-free graph $G$ of safe rank $C$. Throughout
the proof $s(X)$ means the maximum size in $X$ avoiding **original**
bare edges and triangles. Take disjoint sets $B,P,R$ such that
$L=B\cup P$ and $R$ are each safe. Think of $P$ as opened pivots,
$B$ as a reserve still present in the graph, and $R$ as selected
exterior points outside the reserve. Set
$$
                 a=s(B\cup R).
$$
For each $p$ in some $D\subseteq P$ give a safe certificate
$E_p\subseteq B\cup R\cup\{p\}$ of size $a+1$. Necessarily it
uses $p$. These are separate maximizers. No common optimizer on
$B\cup R$ is assumed.

Every triangle in $L\cup R$ has a singleton side and a double side.
A certificate votes for one end of the double side if it contains
that end and the singleton. Call a triangle disputed if it gets
both votes. Let $\rho$ be the largest number of disputed triangles
whose **nonempty traces on $R$ are pairwise disjoint**. Equivalently,
take all distinct singleton traces, then a maximum matching of
two-point traces avoiding those singletons. Replacing a used pair
by an incident singleton never decreases the count.

**Simultaneous bound.**
$$
 \boxed{\quad s(B\cup R\cup D)\ \ge\ a+|D|-\rho .\quad}             \tag{1}
$$
In particular without disputes all the pivots extend one and the
same optimum of $B\cup R$. Conversely if that extension exists,
its restrictions give dispute-free certificates. Thus the zero-loss
criterion with free choice of certificates is exact. For certificates
already chosen, (1) needs just a matching on one side.

## 2. Proof by accumulating the exchanges

Start with the first certificate, the empty list being trivial.
Keep a safe set $X$ so far. To merge the next certificate $E_p$
form two sets
$$
 J=((X\cup E_p)\cap L)\cup((X\cap E_p)\cap R),\qquad
 I=((X\cap E_p)\cap L)\cup((X\cup E_p)\cap R).
$$
Their sizes sum to $|X|+a+1$, and $I\subseteq B\cup R$ since
the new pivot is distinct. No original bare edge lies in either
set. For example a left point of $J$ comes from one input, and
all its right points occur in that input too.

* A triangle in $I$ must have one left point and two right points.
  Its left point belongs to both inputs. Each input contains
  precisely one of those right points and they differ. Hit all
  these triangles by right points, taking at most one per triangle
  provisionally. More economically, let $F$ be the graph of their
  right pairs. Then $|I|\le a+\tau(F)$ by deleting a vertex cover.
* A triangle in $J$ must have two left points and one right point.
  Its right point is in both inputs and the left points occur
  separately. Drop all such right tips from $J$, at cost their
  distinct count $u$. The result is the next safe $X$.

For the first bullet we can actually charge a **matching**.
Each edge of $F$ crosses between the old-only and new-only right
points. By the bipartite matching theorem $\tau(F)=\nu(F)$.
Select one triangle for each matching edge, and in the second
bullet one per dropped tip. These traces are disjoint within the
step. Every charged triangle is disputed by the original list.
Indeed the old left point providing the old vote came from some
earlier certificate, and every right point still in $X$ was
present in **every** earlier certificate. The opposite vote
comes from $E_p$.

Crucially, none of those right traces can be used later. For a
matching edge both ends are outside the right intersection. For
a dropped tip the update removes it explicitly. The right sets
only shrink. Thus the step gains at least $1-\nu(F)-u$ and the
entire list of charges is a packing counted by $\rho$. This proves
(1) in every order. The resulting set retains every pivot.

In fact one can charge just the actual step bills, each witnessed
by opposite votes from an earlier certificate and the incoming one.
A sublist giving no disputes gives its full size separately. The
rank bound also holds with the best choice of certificates for
the particular exterior selection.

**Distinct demands as well.** Put $h=a+|D|-s(B\cup R\cup D)$.
Make a record from two opposing certificate indices and the right
trace of their triangle. Every cover of these records by indices
and right points has size at least $h$. Indeed discard the covered
indices. Every remaining dispute touches a paid right point, so
(1) on the remaining list loses at most their count. A maximal
disjoint record packing therefore has at least $\lceil h/4\rceil$
members. These use different demands and different right points
simultaneously. Left reserve points may still be reused.

## 3. A common installation with a reserve

Open $P$, delete a further $Z$ disjoint from $B\cup P$, and put
$W=V(G)-(P\cup Z)$. Choose $t\ge1$ disjoint independent tests
$T_i\subseteq W$ whose union is independent. Empty tests are
allowed. Give each index a distinct pivot $p_i\in P$.
For every originally safe $S\subseteq W$ set
$$
 R=S-B,\qquad a=s(B\cup R),\qquad
 D=\{p_i:S\cap T_i=\varnothing\}.
$$
Suppose each $p\in D$ has a certificate as in §1 and they can be
chosen with
$$
                          \rho\le a-|S| .                           \tag{2}
$$
The right side is nonnegative since $S\subseteq B\cup R$. By (1)
we have $|S|+|D|\le C$. In particular **the spare rank of the
reserve only pays for disputes once**, regardless of how many
vertices were exchanged in each separate certificate.

Write $M(t)$ for largest triangle-free order at independence at
most $t$. Take a triangle-free extremizer with $t$ independent
labels, which exist since otherwise one could add an isolate.
Install all nonlabels with their induced edges. For each such
site join it to the tests of its neighbouring labels. The old
part is $G[W]$. New edges are bare since adjacent sites see
disjoint tests and each row is independent. No old bare edge
gains a tip. Thus the output is four-clique-free and any safe
selection has an originally safe old part $S$. Its independent
sites see only missed labels. Adjoining all unseen labels in
the template shows the site count is at most $|D|$. Hence (2)
attains order
$$
                    |G|-|P|-|Z|+M(t)-t                              \tag{3}
$$
at cap $C$. If each $T_i$ is a single distinct isolated vertex
of $G[W]$, one may simply identify the labels with those points.

More locally one may check only the pivots requested by an
independent site selection compatible with $S$. If it uses $j$
sites requesting $d$ different pivots, (2) allows additional
slack $d-j$. The same counting proof applies.

**First-failure implication.** In a [maximum-order graph](DistanceRecovery.md)
whenever $M(t)-t>|P|+|Z|$, the installation has an actual excess.
There is a single $S$ and a compatible independent site selection
of size $j>C-|S|$. Among its $d$ requested pivots take any $d'$
with certificates. Every such list forces at least
$$
                    \max(0,a+d'-C)
$$
disputed triangles disjoint on $R$, by (1). If all requests have
certificates this is at least $a-|S|+d-j+1$. Missing certificates
are a separate obstruction.

**Adaptive choice of reserve.** In that same excess fix any
originally safe $L$, even one using deleted points. Take
$R=S-L$ and choose *any* $B$ between $L\cap S$ and $L$.
Write $D_B$ for all $p\in L-B$ with
$s(B\cup R\cup\{p\})=a+1$, where $a=s(B\cup R)$.
The number of disjoint records just proved is at least
$$
          \left\lceil (a-|S|+|D_B|-j+1)_+/4\right\rceil .          \tag{4}
$$
Indeed $|S|+j>C$ and the joint rank cannot exceed $C$.
The **same** exterior $S$ must survive this test for every
choice of reserve and every choice of individual maximizers.
Conversely the comparison needs only one choice per compatible
selection with $a+|D_B|-\rho\ge |S|+j$. The installed graph is
fixed before making any such choices. This version needs no
permanent assignment of pivots to labels and applies also to the
site graph of [RecordSplits](RecordSplits.md) with its legal
rows, by taking $j$ to count the selected sites there.

## 4. Forcing the certificates by minimal deletion

In any union of two disjoint safe sets $L,R$ take an integer
$|R|<r\le s(L\cup R)$. Take **any** inclusion-minimal $D\subseteq L$
whose deletion drops that rank below $r$. Such deletions exist
since one may start with all of $L$. All ranks here are frozen.
Put $B=L-D$. Then $a=r-1$, and each $p\in D$ has an actual
certificate of size $r$, by minimality and the one-point bound.
Put $g=s(L\cup R)-r$. For every choice of private certificates
we obtain
$$
                 \rho\ge |D|-1-g .                                 \tag{5}
$$
Moreover every $g+2$ of them contain opposing votes, by applying
(1) to that sublist. In particular at the top level **every pair**
must disagree. The witness for a pair need not use either of the
two pivots as a triangle vertex.

For example if the mixed triangles have right traces with packing
number $q$, every minimal left deletion at the top has size at
most $q+1$. If there are no mixed triangles, the points of $L$
common to all local tops already contain a transversal of size one.
This last conclusion needs $|R|$ below the top rank.

**Connecting to global order.** At a least failure of order $n$
take any inclusion-minimal transversal $D$ of all originally
safe $r$-sets in the whole graph, $1\le r\le C$. Then
$|D|\ge n-M(r-1)$ by smaller-cap comparison on $G-D$. Fix one
private $r$-set $E_p$ per $p\in D$, meeting $D$ only in $p$.
Take any safe subfamily of pivots $P\subseteq D$ and any safe
reserve $B$ outside $D$ with $B\cup P$ safe. On the indices in
$P$ form two kinds of records.

* At most three indices whose private sets together contain an
  original forbidden clique **outside** $D\cup B$.
* Two indices with opposite votes on a triangle between $B\cup P$
  and the outside, recording also its one or two outside points.

If $r=C$, a maximal packing disjoint in the indices and in the
**recorded** outside points contains at least $(|P|-1)/4$ records.
Here the first kind records only the indices. No physical
disjointness is asserted for its cliques.

Indeed discard the used indices. The union $R$ of the remaining
private sets outside $D\cup B$ must be safe, or the clique uses
at most three remaining indices. If any indices remain, the rank
of $R\cup B$ is $r-1$ by the global transversal and the private
sets. Apply (1) on the remaining indices. All disputes there
meet an already recorded outside point, so if $u,v$ records of
the two kinds were taken, then
$$
                |P|-3u-2v\le 1+(C-r)+2v .
$$
This also proves the corresponding lower bound
$(|P|-1-(C-r))/4$ at other depths. In particular one can take
$B$ empty and any safe $P$ of size $j\le C$ guaranteed by
$n-M(r-1)>M(j-1)$, using the smaller-cap comparison inside $D$.
The price concerns one fixed bank of witnesses. The whole
exterior of a global transversal need not be safe, which is why
the first kind of record cannot simply be discarded.

### A sharp bank with arbitrarily many private maxima

Take any full binary tree with $d\ge2$ leaves. The leaves are
the pivots on the left, each its own representative. At an
internal node let $u,v$ be its two child representatives.

* Put a triangle on $u,v$ and a fresh right tip $x$.
* Put two new vertices $z,z'$ on the left and two $y_u,y_v$
  on the right. Join both new left points to both $y$ points,
  and add $uy_u,vy_v$. Let $z$ represent this node.

Use no further edges. All triangles are the designated ones.
Indeed a $y$ has independent neighbours, and apart from the
$y$ edges the triangles are disjoint. Thus all $y$ edges are
bare, both shores are safe, and there is no four-clique.

Each subtree has rank its right count plus one. **Every** top
uses its representative and some leaf. This holds at a leaf.
At a node the two child gains above their right counts are each
at most one. If both gains occur, the tip must be lost. The four
switch points $z,z',y_u,y_v$ contribute at most two. Thus a net
gain of one requires a top in at least one child and both switch
places. The child representative excludes its own $y$, so the
only full switch is $z,z'$. This proves the upper bound and the
necessity. For any chosen leaf take it, both left switch points
along its ancestor path, and all right points except the two
$y$ points at each such switch. This safe set attains the bound
with that unique leaf.

Consequently the leaves form a minimal transversal of the tops.
The displayed private maxima vote against each other at the
lowest common ancestor of their leaves. There are exactly $d-1$
disputed triangles and their tips are distinct. This attains
(5) at every width despite disagreement for **every** pair.
It also shows why a large bank alone cannot force compatibility.
The order is $6d-5$ at cap $3d-2$, already below disjoint edges,
so the construction cannot be a first failure.

## 5. Controls

For $t\ge2$ use independent pivots $p_i$ each with private leaf
$z_i$. Take any positive number $m$ of disjoint edges $x_h y_h$
and an independent reserve of points $b_h$, one per edge. Both
ends of edge $h$ see $b_h$ and **every** pivot. There are no other
edges. All triangles use one displayed edge, so the graph is
four-clique-free. The cap is $t+2m$ by the private bare edges
and reserve triangles, attained by the leaves and displayed edges.
Opening all pivots leaves this rank unchanged. Even the selection
of the displayed edges alone blocks every individual pivot.

Use $T_i=\{z_i\}$. For any $S$ choose a base optimum keeping each
present leaf, all reserve points and one present endpoint per
nonempty edge trace. This is optimal by the reserve triangles,
and every requested pivot extends it simultaneously. In particular
there are no disputes. Formula (3) gains $M(t)-2t$ points, growing
superlinearly by [Ramsey growth](RankLoss.md). This control lies
below first-failure order. Its private leaves also permit other
reductions. It separates exchange from requiring direct addition
to the unchanged selection.

For sharpness take an edge $xy$ tipped by $b$, and two bare edges
$px,qy$. Take $R=\{x,y\}, B=\{b\}, P=\{p,q\}$. Both $pby$ and
$qbx$ are certificates over $a=2$, yet the whole graph has rank
three. The two votes on $bxy$ disagree. Disjoint copies give
arbitrarily large equality in (1). The other type of charge is
already necessary for a triangle on $p,q,x$ with $R=\{x\}$ and
empty reserve. Here $a=1$ and the joint rank is two.

[Checks](exchange_votes.py) exercise the exchange algorithm, both
charges, the common output and the sharp controls. This is a paper
proof. A universal supply of sufficiently compatible tests and
exchanges at Ramsey order is still open.
