# Sharing the deficit across incompatible contact groups

The common safe contact set in [ContactGroups](ContactGroups.md)
can be dispensed with. A single list can even charge the same
contact in many different groups. The price depends on which
groups can share a Ramsey graph **after one common deletion**.

There is a limitation. Every graph occurs as the graph of conflicts
between disjoint groups, even if the simultaneous payment inequality
is exact for every pattern of misses. Section 4 gives a strict
unbounded improvement for multiple templates and a separate way
out of the control outside the prescribed contacts.

## 1. A common order formula

Let $G$ be four-clique-free of safe rank $C$. Delete $k$ vertices
to obtain $H$, recomputing its bare edges and triangles. Safety
below excludes those conflicts of $H$. Fix positive integral weights
$w_v$ of sum $|H|+p$. Put $d(S)=C-w(S)\ge0$ for every safe $S$.

A group lists singleton and edge tests. Its support is their union.
Require this support to be safe, and each singleton isolated in
the support. A selection hits a group if it contains a whole test,
and misses it otherwise. No cross-group condition is imposed.
Allow repetitions. Suppose for $r$ groups and an integer $h\ge0$
we have the single payment
$$
               h+\#\{i:S\text{ misses group }i\}\le d(S)
                  \qquad(S\text{ safe in }H).                       \tag{1}
$$

Choose any $Y\subseteq V(H)$. In every group discard every test
meeting $Y$, taking the new support to be the union of the remaining
tests. For selections disjoint from $Y$ the hit indicators do not
change. Empty groups are always missed.

A block is allowed if its remaining supports are disjoint, their
union is safe **in $H$**, and all its singleton tests are isolated
in that union. Partition the indices into allowed blocks of sizes
$r_j$. Distribute $h$ as nonnegative integers $h_j$ with sum $h$,
allowing an extra block of size zero. With $M(t)$ the triangle-free
Ramsey order at independence number at most $t$, $M(0)=0$, the
following order is attainable at cap at most $C$:
$$
     \boxed{|G|-k+p-w(Y)+\sum_j \big(M(h_j+r_j)-r_j\big).}          \tag{2}
$$
Empty groups may instead be folded into $h$ before partitioning,
saving one reserved label each. At maximum order the sum in (2)
therefore cannot exceed $k-p+w(Y)$. Every partition and every
choice of $Y$ is priced in the same graph.

**Proof.** On $H-Y$ use full independent classes of sizes $w_v$,
with complete adjacency over edges. For block $j$ use a triangle-free
extremizer at $h_j+r_j$. It has an independent set of that size by
maximal order. Reserve $r_j$ independent labels for the groups.
Install the remaining vertices with their induced edges. Join
each installed site to all classes in the supports of its neighbouring
labels. Put no edges between different templates.

Each site row is triangle-free. Adjacent sites have disjoint rows
since the labels they see are disjoint and belong to the same block.
Thus site edges are bare and the output is four-clique-free. No
originally bare edge of $H$ gains a tip. A formerly marked edge
stripped by $Y$ may regain one, which is why we use (1) in $H$.
A safe output projects on the old part to a safe set $S$ of $H$.
For each selected site every seen group is missed. Indeed its
surviving singleton contacts are bare and a selected pair would
form a triangle. In block $j$ extend the selected sites in the
auxiliary graph by all unseen labels. This bounds their number
by $h_j$ plus the number of groups seen in the block. Summing
and applying (1) proves (2). A group seen by multiple sites is
charged once. Two groups using the same contact must still have
their simultaneous misses paid by (1).

There is a useful hybrid. Fold the empty groups into $h$ and
spend $a\le h$ of those unconditional units on lowering the output
cap instead, distributing only $h-a$ in (2). At a least failure
of maximum order $n=L(C)>M(C)$ and $a>0$, the right side of (2)
must now be at most $M(C-a)$. This uses the very same $Y$ for
clearing conflicts and funding the lower cap.

## 2. Saturation without a common row

Start with $h=\min d(S)$ and an arbitrary menu of groups, for
instance the blocker lists of **every** vertex of $H$. Each
neighbourhood is safe and its bare neighbours are isolated there.
One can also include every independent avoidance request, using
singleton tests. For an empty list the request is automatic.

At step $i$ call equality in (1) on the prefix tight. Append any
menu group hit by all currently tight selections, even one already
used. This preserves (1) by integrality. Old tight selections stay
tight and must hit every later group. The process stops since the
empty selection gives $h+r\le C$. At termination every menu group
is missed by some tight $S$, with
$$
        d(S)=h+\#\{\text{groups missed in the one final list}\}
                 \le h+r.                                         \tag{3}
$$
The selection may depend on the request. If the menu group consists
of all blockers of a centre, insert the centre if missing. Thus it
lies on a safe selection of weighted deficit at most $h+r$. The
same insertion works for independent centres when their **joint
request** is an admissible group. It is only the different requests
that need no common row.

For a target $D>h$, stop early at $r=D-h$ if possible. Otherwise
every request has a witness of deficit strictly below $D$. In
particular if even one request has no such witness the process
can reach that length. The following restriction applies to every
list obtained, without the need to prescribe which groups were
used. Repetitions can be important.

### A joint request with an unsafe union

There is a version for **every independent set of centres** $X$,
including those with an inadmissible joint request. Use the menu
of all admissible test lists and write $a(X)$ for the minimum
weighted deficit of a safe selection containing $X$. Take any
admissible sublist of the union of the blockers at $X$. By (3)
some tight $S$ misses that sublist. All remaining selected blockers
can be covered at points of $S-X$ since $X$ is independent. For
a minimum-weight such cover $P$, inserting $X-S$ after removing
$P$ gives
$$
           a(X)\le d(S)+w(P)-w(X-S).
$$
In particular if $a(X)>h+r$ then **for every choice of the
sublist** some tight witness has
$$
             w(P)\ge a(X)-h-r+\min_{x\in X} w_x.                   \tag{3a}
$$
Thus even discarding all tests meeting a proposed repair set $D$
to obtain an admissible sublist requires $w(D)$ at least the
right side. The stronger statement prices only tests actually
selected together. The list defining tightness is unchanged.

Equivalently one can target any depth $D_0>h$. Either one
obtains $D_0-h$ paid groups, subject to the dense obstruction
below, or (3a) holds with $h+r\le D_0-1$ for all sets with
$a(X)\ge D_0$. This argument permits an inadmissible union
without treating it as an installable site row.

## 3. A dense obstruction after every common deletion

At maximum order, form a hypergraph on the indices after any $Y$.
Take as edges the minimal forbidden blocks. They have size two
or three. An overlap, a lost singleton isolation, or a bare edge
uses at most two groups. An original triangle uses at most three.
Single groups remain allowed. In particular any minimal triple
comes from a triangle on three private points, one per group
(private within that triple).

For every sublist of size $s$, if its indices can be partitioned
into $b$ allowed classes, then
$$
              \sum_{j=1}^b M(r_j)\le k-p+w(Y)+s.                  \tag{4}
$$
Drop unused charges and ignore $h$ in (2). Thus for bounded $b$
and $K=k-p+w(Y)$ this gives $s=O_b(\sqrt{K\log(2+K)})$ for
$K\ge1$ by [Ramsey growth](RankLoss.md), using the largest class.
For $K=0$ no group is possible. This retains the square-root
scale for boundedly many safe unions even if they overlap.

More sharply fix any $t\ge2$. Greedily pack disjoint allowed
$t$-blocks of indices until none remains. If $u$ indices remain
from the sublist then
$$
              u\ge s-\frac{tK}{M(t)-t}.                            \tag{5}
$$
Indeed the packed blocks alone pay $M(t)-t$ apiece. If $u\ge t$
then on those **same** remaining indices the counts $e_2,e_3$ of
minimal forbidden pairs and triples satisfy
$$
        \binom t2\frac{e_2}{\binom u2}
          +\binom t3\frac{e_3}{\binom u3}\ge1,                     \tag{6}
$$
omitting the triple term for $t=2$. Every $t$-set contains an
obstruction, so count the expected number in a uniform $t$-set.

Consequently for $s\ge\epsilon k$ and every $w(Y)\le Ak$, choose a
fixed $t$ with $(M(t)-t)/t>2(1+A)/\epsilon$. For large $k$ at least
half the indices remain, and either $\Omega_{\epsilon,A}(s^2)$
pairs or $\Omega_{\epsilon,A}(s^3)$ triples are forced. These are
counts of index sets. With disjoint initial supports, distinct
minimal triples give distinct original triangles. With repeated
supports the counts can reuse contacts, but the conclusion survives
**any** common payment of the allowed size, chosen after the list.

## 4. An arbitrary conflict graph with exact simultaneous costs

Fix any graph $F$ on $r$ indices and an integer $B>M(r)$.
Make a separate rooted full binary tree per index, with enough
leaves for $B$ distinct ports per incident edge and one neutral
leaf. Use a single point $x_v$ at every node. At each nonroot
node also make $y_v$ and the edge $x_vy_v$. For the two children
$v,w$ of $u$ put a triangle on $x_u,y_v,y_w$. These are all
internal edges. Take at least two leaves per tree.

For each $ij\in F$ match its two dedicated sets of $B$ leaf
points $x_v$ across the trees. These crossing edges form a
matching globally. They are bare. The graph $H$ is four-clique-free,
the internal triangles are exactly the displayed ones, and all
$x_vy_v$ edges are bare. Use the leaf points of each tree as
a group of singleton tests.

The cap is $C$ equal to the total number of nodes. Each tree
contributes at most its node count, by the root and the bare
pairs. Equality forces the root, then some child point $x$,
and recursively a leaf. Conversely choose a path to any one
leaf, taking $x$ along the path and $y$ elsewhere. This is safe.
One can miss the group at cost one by taking all $y$ and omitting
the root. Using neutral paths in the other trees shows that
**every** subset of missed groups occurs with exact deficit its
cardinality. A specified leaf can be the unique hit of its group
in a maximum by using neutral paths elsewhere. No singleton test
can simply be dropped from its list.

Take unit weights and $h=0$. Any $Y$ of size less than $B$ leaves
all conflicts of $F$ between the prescribed groups. Hence allowed
blocks are precisely the independent sets of $F$. Deletions of
size at least $B$ cannot improve the formula since disjoint union
gives $\sum M(r_j)\le M(r)$ even after folding empty groups.
In fact emptying a group at cost below $B$ is also impossible if
each tree has at least $B$ leaves, which we now impose. Thus the
best net addition by (2) on these lists is exactly
$$
             \max_{\text{proper partitions of }F}
                          \sum_j(M(r_j)-r_j).                       \tag{7}
$$

For $F=K_{a,a}$ this is $2(M(a)-a)$ by superadditivity.
Allowing one nonsingleton block and all other groups individually
gives only $M(a)$, using $M(j+1)\ge M(j)+2$. Take $G$ to be
the latter installation on $H$ and delete those $k=M(a)$ sites
to start the experiment. Its original rank is exactly $C$ since
old maxima still work. The two-block output gains $M(a)-2a$,
unbounded even by disjoint pentagons. None of the individual
groups has price above one.

This is a separation for fixed contact lists. In fact deleting
the $r$ roots drops the cap by $r$, so disjoint Ramsey recovery
there supplies $M(r)-r$. The control is below first-failure order
and does not resist unrestricted deletion. What remains open is
to exploit the dense obstruction in §3 in an actual maximum-order
failure, or choose a different list avoiding it.

[Checks](separate_templates.py) test the joint construction,
overlaps, the payment and the tree realization.
