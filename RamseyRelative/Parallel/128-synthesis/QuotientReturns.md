# Ramsey replacement on interacting classes

Reverse contacts are unnecessary for some simultaneous returns. Join
the new sites themselves when a triangle with an exterior point must be
respected. Its tip can then stay in the graph. This also works for
arbitrarily large classes, with the full [single-pool Ramsey
gain](SafeNeighbourhood.md) paid **simultaneously** on all classes.

## 1. Quotient test

Let $G$ be four-clique-free, of safe rank at most $C$. Safety forbids
bare edges and triangles. Delete any $Z$. On the remaining vertices form
$H$ from the original bare edges and the sides of original triangles
disjoint from $Z$. Thus edges losing their last tip are omitted here.
The conflicts in $H$ are exactly the surviving original conflicts.

Partition $H$ into nonempty classes $B_i$. Write $Q$ for the simple
quotient, joining different classes when there is an edge between them.
Require the following.

1. Classes are independent in $H$.
2. $Q$ is four-clique-free, and every bare edge of $H$ maps to a bare
   edge of $Q$.

For each class of size $b_i$ take a triangle-free graph $T_i$ of
independence number $b_i$ with a maximum independent set labelled by
$B_i$. Call the other vertices sites. For each site $s$ let $D_s$ be
its neighbours among the labels. For sites in distinct classes use
the rule
$$
                   st\text{ installed}\iff H[D_s,D_t]\ne\varnothing ,
$$
where the right side asks for at least one edge. Impose one more test.

3. For each edge $st$ between sites in a single template, no site $u$
   of another template has both $us,ut$ installed.

A convenient template-independent sufficient condition for 3 is **at
most one edge of $H$ between each two classes**. Indeed $D_s,D_t$ are
disjoint when $st$ is an edge. More generally partition each $B_i$ into
groups and use disjoint templates on them. It suffices to have at most
one edge between each two groups in different classes. This refinement
still uses the same $Q$.

**Theorem.** There is a four-clique-free output at cap $C$ of order
$$
               n-|Z|+\sum_i (|T_i|-2b_i).                         \tag{1}
$$
In particular under the one-edge condition we may attain
$$
               n-|Z|+\sum_i (M(b_i)-2b_i),                        \tag{2}
$$
where $M(b)=R(3,b+1)-1$. Here $M(1)=2$ and $M(2)=5$.

**Proof.** Discard all old labels. Keep the site graphs of the templates
and the installed edges. Internal edges are bare by triangle-freeness
and test 3. Thus a four-clique would need four distinct classes and give
one in $Q$. Any cross edge witnessing a bare contact of $H$ is bare in
the output. A third site in either class would tip an internal edge.
A third class would tip the projected bare edge in $Q$.

For a safe output selection let $S_i$ be its sites in class $i$, and
$A_i=\bigcup_{s\in S_i}D_s$. The set $S_i$ is independent, so
$S_i\cup(B_i-A_i)$ is independent in $T_i$. Hence $|A_i|\ge |S_i|$.
The **entire** union of the $A_i$ is safe in $H$. A bare pair would
give a selected bare edge by the preceding paragraph. A triangle
would have three distinct classes. Choose a selected site witnessing
each of its three labels. The installation rule gives a selected
triangle. Thus the union is originally safe and the output has cap at
most $C$. Counting the sites proves (1), and extremal templates give (2).

For a pair the pentagon gives two sites requesting one label each,
joined by a bare edge, and one more site requesting both. For a singleton
an edge gives one site requesting its label. With only pairs and
singletons the output can therefore be viewed as the old labels with
bare pair edges and one extra vertex per pair. A triangle using two
pairs and one singleton now has a copy on both extra vertices and the
singleton. This is the contact missing from the independent-site return.

## 2. A global deletion inequality

Work at maximum order $n=L(C)$ at the least failure. Over partitions
satisfying 1 and 2 and the one-edge condition, necessarily
$$
       \boxed{\quad\max_{\mathcal B}\sum_{B\in\mathcal B}
                        (M(|B|)-2|B|)\le |Z|.\quad}                 \tag{3}
$$
One may optimize the grouping after seeing $Z$. The condition is on
surviving conflicts, even for two vertices adjacent in $G$. In particular
if $k$ vertices are deleted and $m$ vertices occur in nonsingleton
classes of such a partition, $m\le3k$. Indeed the pentagon and disjoint
union give a gain at least $\lfloor b/2\rfloor\ge b/3$ for $b\ge2$.
Larger classes pay their nonlinear prices in the same bill. At equality
in (3), the number of marks in the output must also be at least the
original number if $G$ minimizes marks at maximum order.

There is a form combining this price with a cap drop. First choose
disjoint $Z,A$ such that every original conflict touching $A$ meets
$Z$. Apply the construction after deleting $Z\cup A$. The decoded
selection can take back **all** of $A$. Thus at $a=|A|>0$ smaller-cap
comparison requires
$$
       |Z|+a\ \ge\ n-M(C-a)+\sum_i (M(b_i)-2b_i).                  \tag{4}
$$
The same deletion that clears the return is credited for all additional
mergers it enables. The proof does not identify any two extremizers.

### Two pairs at one deleted tip

In the setting of [ReverseContacts](ReverseContacts.md), take two
disjoint pairs with sole tip $z$ and form $H$ after deleting $z$. Use
the pairs as classes and all other points as singletons. Suppose each
individual contraction passes the quotient and one-edge tests. If there
is just one edge of $H$ between the pairs, then their common exterior
neighbours (points seeing at least one end of **each** pair in $H$)
must either contain an edge or include a point with an originally bare
contact to one of the pairs.

Indeed every new four-clique in the joint quotient would need both
contracted vertices and two adjacent common neighbours. Every new
triangle spoiling a bare edge also needs both contracted vertices. Their
mutual edge is marked since both pairs lie in $N_G(z)$ and it survived.
Thus the two stated failures exhaust the possibilities. Otherwise (3)
would read $2\le1$. This is additional to the reverse common-neighbour
requirement. It uses the full individual contractions, a stronger
hypothesis than existence of arbitrary single rows.

## 3. Separation at arbitrary support multiplicity

For $r\ge1$ start with triangles $zxy,zuv,zxu$. Add $r$ points $w_i$
tipping $xu$. Add $r$ more points $q_i$, each in triangles $yq_i a$
and $vq_i b$ with fixed distinct $a,b$, and attach a private pendant
$d_i$ to each $q_i$. Use exactly these edges. The indicated triangles
are all the triangles, and the graph is four-clique-free.

The cap is $2r+5$. At most $r$ points come from the pendant pairs and
at most two from $a,b$. Among $z,x,y,u,v$ and the $w_i$ one takes at
most $r+3$. With $z$ each diagonal loses an endpoint. Without $z$ one
can take all four endpoints only by losing all $w_i$. Equality is
attained by $z,y,v,a,b$ and all $w_i,d_i$.

Delete $z$ and test pairs $xy,uv$. The forward cell $xu$ has $r$ tips
left and the reverse cell $yv$ has $r$ common neighbours in $H$.
The sets are disjoint, so [the reverse deletion price](ReverseContacts.md)
is $r$. But the common neighbours of the two **classes** are just the
independent $w_i,q_i$ with no bare contact to either class. Each pair
alone passes the tests. Directly the quotient consists of two adjacent
class vertices, the $w_i,q_i$ joined to both, $a,b$ each joined to its
own class and the $q_i$, and the pendants. It passes all tests, giving
one vertex of order gain with no further deletion.

If the contact between the two extra sites is omitted, the unchanged
remaining graph admits both sites, $y,v,a,b$ and every $w_i,d_i$.
This is a safe set of size $2r+6$. The site contacts to $w_i$ are
supported by the opposite old endpoint and those to $a,b$ by the
$q_i$. The two-site edge prevents precisely this simultaneous use
with a $w_i$. This is a control for the construction below first-failure
order. It does not exclude some other repair on the same graph.

[Checks](quotient_returns.py) test the decoder and the effect of the
extra edge. The remaining existence problem is to force a profitable
quotient or another reduction. The partition in [SpineRefunds](SpineRefunds.md)
gives independent classes, but it need not give a four-clique-free
quotient, preserve bare edges, or satisfy the contact multiplicity test.
