# A shared starting label can pay for every branch

The disjoint paths in [RoutedLabels](RoutedLabels.md) need not
compete for a starting label. Attach a forest to a Ramsey
template. A new vertex can supply **two** sites and consume
only one new label. We get the exact optimum for a class of
request systems with arbitrary branching and depth. On forests
we characterize when every edge pays, including the converse
for arbitrary triangle-free templates.

In the physical example in §4, every route out of a prescribed
Ramsey core uses one starting point. A single common deletion is
too expensive even if all but one of the terminal rows are kept
as ordinary singleton sites and the other rows use an arbitrary
template. The simultaneous construction pays it with unbounded
gain.

## 1. An upper bound by removing labels

Use $t$ labels with rows $R_i$ and a hereditary family of allowed
nonempty requests including all singletons. Join two labels in
$K$ when their pair is allowed. Each vertex of a triangle-free
site graph $F$ has an allowed request $D_v$, with row the union
of its label rows. Adjacent sites must have disjoint requests
and disjoint rows. Require
$$
                  |I|\le\left|\bigcup_{v\in I} D_v\right|
                    \qquad(I\text{ independent in }F).             \tag{1}
$$
Let $g(X)$ be the maximum of $|F|-|X|$ using only labels in $X$.
Singleton sites give zero, and adjoining all labels of $X$ as
independent vertices joined to their users gives
$g(X)\le M(|X|)-2|X|$, where $M(b)$ is triangle-free Ramsey
order at independence at most $b$. Indeed (1) bounds independent
sets together with their unseen labels.

For $Y\subseteq X$ whose rows pairwise intersect, sites using any
label in $Y$ form an independent set. Every point they request
lies in $Y$ or its open boundary in $K[X]$, by heredity. Count
these sites by (1) and retain all others. Thus
$$
            g(X)\le g(X-Y)+|N_{K[X]}(Y)-Y|.                       \tag{2}
$$
In particular a singleton costs at most its **current** degree.
For any core $H\subseteq X$, $h=|H|$, peeling the other
vertices one at a time gives
$$
        g(X)\le g(H)+e(K[X])-e(K[H])
             \le M(h)-2h+e(K[X])-e(K[H]).                        \tag{3}
$$
Taking the core empty bounds gain by the number of allowed pairs,
even if larger requests are available. Equation (2) can be applied
recursively in any order and also after a common deletion.

## 2. Adding a leaf to any template

Start with **any** feasible site system on old labels. Let $y$
be a new label and $x$ an old label with $xy$ allowed. Suppose
$R_y$ misses the row of every old site requesting $x$. Add

* an isolated site requesting $\{x,y\}$,
* a site requesting $\{y\}$ joined to every old site requesting $x$.

Those old sites are independent, so the result is triangle-free.
The new adjacencies pass both disjointness tests. If an independent
set takes just one new site, use $y$. If it takes both, all the
old selected sites avoid $x$, so use $x,y$. This proves (1)
including when the old selected sites use their full allowance.
The gain increases by one. In particular the pair row itself
does **not** have to avoid the older users of $x$.

The operation can be repeated at $x$. A later child must miss
the earlier pair rows, but the earlier singleton sites do not
request $x$. This distinction permits many branches.

Here is an exact formula. Let $K$ on $X$ consist of a core $H$
and rooted trees attached to individual core points, with no
additional edges outside the core. Suppose

1. the core has a feasible template with gain $M(h)-2h$, for
   example all its rows are pairwise disjoint and their full
   request is allowed,
2. within each attached tree, including its root and all branches
   there, rows at distance one or two are disjoint,
3. each child of a core point misses the rows of all users of
   that point in the core template.

For the example in 1 take a triangle-free extremizer of order
$M(h)$ with a maximum independent set of $h$ labels. Use the
other sites with their neighbouring labels as requests. Every
request is nonempty, adjacent sites share no label by triangle
exclusion, and unseen labels give (1). Condition 3 is automatic
if the child misses all core rows.

Attach vertices in parent-first order. At a noncore parent,
the sites using it are its singleton, the pair with its own
parent, and the pairs with earlier children. Condition 2 covers
all of them. At a core parent use 2 and 3. By (3),
$$
                 \boxed{g(X)=M(h)-2h+|X|-h.}                      \tag{4}
$$
In fact the same proof gives $g(X)=g(H)+|X|-h$ starting with
any optimal core satisfying 3. Extra edges in $K$ do not hurt
the construction but may invalidate the upper bound in (4).

### Exact saturation for forests

If $K$ is a forest, $g(X)=e(K)$ **if and only if** rows at
distance one or two are disjoint. Sufficiency uses a singleton
root in each component and the same leaf rule. This is a local
overlap condition, with no test on rows at distance three.

For necessity suppose a template attains $e(K)$, even for
general $K$. On restriction to any label subset $U$, keep just
the sites whose entire request lies there. The retained count
is exactly $|U|+e(K[U])$. Indeed removing labels one at a time
loses at most $|X-U|+e(K)-e(K[U])$ sites by (2)'s proof.
The upper bound on the remainder is (3) with empty core.
Thus there is precisely one singleton per label and one pair
site per edge, exhausting the template.

On an edge the two singletons must be adjacent since otherwise
they and the pair site violate (1). So their rows are disjoint,
and $K$ itself must be triangle-free. On a path $i,j,k$, the
two endpoint singletons and the two pair sites cannot all be
independent. An adjacency among them must have $i,k$ on opposite
sides since intersecting requests prohibit adjacency. Hence
$R_i,R_k$ are disjoint as well.

## 3. Pricing the physical deletion

In a four-clique-free graph $G$ of order $n$ and safe cap $C$,
open an originally safe set $X$ and delete a common $Z$ outside
it. Require that all exterior tips on edges of $X$ are deleted.
On $W=V(G)-(X\cup Z)$ take $R_i=N_G(i)\cap W$. Allow a request
if its union row avoids original triangles and bare edges, and
its original bare neighbours of requested labels are isolated
in that union. The family is hereditary and includes singletons.

Keep $G[W]$, install $F$ and join sites to their rows. As in
[RoutedLabels §3](RoutedLabels.md#3-one-original-graph-and-one-deletion),
there is no four-clique, all site edges are bare, and no original
bare exterior edge acquires a tip. A selected site releases all
its requested points for return to the original exterior selection.
Bare neighbours are excluded by isolated contacts, blocking pairs
by row edges and two-label triangles by the tip deletion. Hence
(1) proves cap at most $C$ at order $n+|F|-|X|-|Z|$.

In particular, in one graph of maximum order at cap $C$, for
every attainable core of gain $b$ and every forest of $m$ added
vertices passing the leaf rule,
$$
                          |Z|\ge b+m .                              \tag{5}
$$
All tests can be made after the same deletion, using original
witnesses. One can use the two-shore version of RoutedLabels
when its extra conditions hold. For independent labels no
two-label tip test is needed. A forest on them costs at least
its full edge count whenever its edges are allowed and its
distance-one and distance-two pairs have disjoint rows.
This remains true for a chosen subforest of a denser $K$.

## 4. An exact optimum with one shared start

Fix $h\ge2$ and $m\ge h+2$. Take a clique of $h$ labels and
attach $m$ length-two paths $x,p_i,q_i$ at the **same** clique
point $x$. Call this desired compatibility graph $K_0$. Put
$$
     t=h+2m,\qquad b=M(h)-2h,\qquad d=b+m+1,\qquad L=M(t)+1 .
$$
We construct a triangle-free host as follows.
Take independent labels $X$ at the $t$ positions. All new
points below are distinct.

* Add $d$ common neighbours of $X$, forming $D$.
* Add $L$ common neighbours of just the $q_i$.
* For each nonedge $ij$ of $K_0$ make $L$ private paths of
  length three between $i,j$, internally disjoint across all
  copies and pairs. Add a private neighbour at each label.
* Give **every** nonlabel point constructed so far a fresh leaf.
  Add no other edges.

This graph is triangle-free. All labels together with all fresh
leaves attain the safe rank by the matching of the leaves to
their parents. All contacts in this example are bare.

Delete $D$. Row unions are independent exactly for cliques
of $K_0$. The only overlaps between different labels are among
the $q_i$, at tree distance four. The core and all branches
therefore meet §2. The gain after deletion is
$$
                         b+2m-d=m-1.                               \tag{6}
$$

This is optimal over **all** common exterior deletions and
templates in the prescribed full-row model. Any improving
deletion costs less than $M(t)$ by (3) with core $X$. If a
point of $D$ survives, every nonempty site row contains it, so
there are no site edges and (1) allows at most $t$ sites. Thus
all $d$ points are necessary. Even after the deletion, every
nonedge of $K_0$ has an intact private path and all terminal
rows still intersect. Apply (3) at the original core to bound
gross gain by $b+2m$.

For comparison, if all labels used beyond isolated singleton
copies are required to have pairwise disjoint rows, at most
one terminal can participate. Restrict to the core, all middles
and that one terminal. By (3) gross gain is at most $b+m+1=d$.
Omitted terminals supply at most one singleton apiece by (1).
Likewise the disjoint routing construction on the prescribed
core can route at most one start out of it.

The example is below Ramsey order for large parameters. It
distinguishes constructions on this opening, without claiming
optimality against other openings, different contact rows or
direct rank arguments. Finding a system beating (5) in a least
failure remains open.

[Checks](branch_returns.py) exercise the template assertions,
the physical example and simultaneous returns. All general
arguments are paper proofs.
