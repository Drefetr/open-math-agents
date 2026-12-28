# Traces that survive old-edge deletions

Fix the terminal signing on $F$, its two triangle-free sides $H_i$,
the erased set $D$, debt $d=|D|=k+1$, and the original safety cap $C$.
The old edges common to both sides are precisely the ambient bare ones.
A comparison needs only one successful graph. We give a simultaneous
test too, where the edges incident to $D$ work on both sides.

## 1. Exact boundary rule

Expose $B\subseteq F$ and put $P=F\setminus B$. Keep from side $i$
the edges inside $P$ and between $P$ and $B$. All edges inside $B$
may change. Use no edges between $D$ and $P$ for now. Define the height

$$
 g_i(T)=|T|+\alpha(H_i[P\setminus N_{H_i}(T)]) \qquad (T\subseteq B).
$$

Compute it **even for traces containing old edges**. Let $Q$ be the
interaction graph on $B\sqcup D$, including the new choice on $B$.
Gluing gives a triangle-free graph exactly when $Q$ is triangle-free
and no edge of $Q[B]$ has a common $H_i$-neighbour in $P$. The only
other possible triangles already belong to $H_i$. Its independence
number is exactly

$$
 \max_{T\subseteq B\ {\rm independent\ in}\ Q}
       \left(g_i(T)+\alpha(Q[D\setminus N_Q(T)])\right).         \tag{1}
$$

Indeed for fixed trace $T$, the other two choices are independent
of one another, and both maxima can be taken at once. To use **one**
$Q$ on both tails check the union of the two sets of forbidden pairs
and use $\max(g_0(T),g_1(T))$. To allow either tail use the smaller
of the two *whole* maxima. A pointwise minimum can certify a different
choice on each trace and is invalid. For example let $B=\{a,b\}$,
$P=\{p\}$ and take just $ap$ on the first tail and $bp$ on the second,
with $Q[B]$ the edge $ab$ and $D$ empty. Both answers are 2, whereas
the pointwise minimum gives 1.

Edges from $D$ into $P$ can instead be fixed as part of each tail.
Include these edges in the graph of the tail. Check all triangles with
at least two vertices in $P$, forbid every $Q$ edge with a common tail
neighbour in $P$, and evaluate the height on $T\sqcup Y$ for
$Y\subseteq D$ with $T\sqcup Y$ independent in $Q$. This follows
by the identical split. For unrestricted choices take $B=F$, although
that leaves the whole comparison problem to solve. A useful intermediate
choice is to take $B$ to contain all old endpoints of changed edges
and all allowed new neighbours. The exterior profile can itself be
computed by the two-block rule in [Switch.md](Switch.md).

## 2. Paying exactly for the forced old deletions

Start from a triangle-free old graph $H$ of cap $C$, such as a terminal
side or a checked splice of the two. Fix a triangle-free graph $J$ on
$D$ and sets $A_x\subseteq B$ of proposed neighbours for $x\in D$.
Require $A_x\cap A_y=\varnothing$ for $xy\in J$. Allow arbitrary
deletions of old edges and no old additions. The **best** choice
for independence is to erase precisely

$$
            L=\bigcup_{x\in D} E(H[A_x]).
$$

All of these erasures are forced by triangles with one new vertex.
They suffice, and deleting more can only increase independence. Thus
for each $T\subseteq B$ with $E(H[T])\subseteq L$ test

$$
       g(T)+\alpha(J[\{x:A_x\cap T=\varnothing\}])\le C .       \tag{2}
$$

This is necessary and sufficient by (1). For a common prescription on
the two sides take the forced deletions **separately**, then apply (2)
to both. A trace uncovered by erasures at $x$ can cause failure at
a different new vertex $y$ even when it misses $A_y$ and hits $A_x$.
This is why a separate one-step test per vertex does not suffice.
Traces of height at most $C-\alpha(J)$ are immaterial. Heights above
$C$ must still be tested, including against the empty new set.

For example take the old path $1,0,2$ at cap two. A new vertex
with neighbourhood $\{1\}$ works. Separately a vertex with
neighbourhood $\{0,2\}$ works after erasing $02$. Even making the
two new vertices adjacent cannot combine those prescriptions.
The first new vertex together with $0,2$ is independent after
the second erasure.

A more compact batch rule uses a triangle-free graph $J_0$ of types,
with independent classes of sizes $m_j$ replacing its vertices, complete
between adjacent classes, and common neighbourhood $A_j$ per class.
For a fixed support of nonempty classes, $L$ no longer depends on
the positive multiplicities. For each allowed $T$ and each independent
type set $I$ disjoint from all types meeting $T$, impose

$$
                 \sum_{j\in I}m_j\le C-g(T).
$$

This is exact since an available class can be taken in full. Feasibility
with $\sum m_j\ge d$ suffices by restriction. In particular for two
adjacent types with disjoint neighbourhoods $A_1,A_2$, set $H'=H-L$.
Require $\alpha(H')\le C$. The individual capacities
$C-\alpha(H'-A_j)$ add with no further condition. To use the same
multiplicities on both sides take the smaller capacity per type after
both old checks. A zero class may be dropped and its forced erasures
undone.

## 3. A paired obstruction at one deletion

Take $D=\{x\}$, let $U,W$ be the bare and marked neighbours of $x$ in
$F$ respectively. Keep all bare spokes, allow spokes only to $W$
besides these, and allow old-edge deletions. In either side the
new neighbourhood is $U\cup A$, $A\subseteq W$. No vertex of $U$
sees any other neighbour of $x$ in the host, so all forced old
deletions are in $W$. Take $B=W$, $P=F\setminus W$ and define

$$
 g_i^-(T)=|T|+\alpha(H_i[P\setminus(U\cup N_{H_i}(T))]).
$$

The following two families give the **exact** decision on side $i$.

* For each $H_i$-independent $T\subseteq W$ with $g_i^-(T)=C$,
  require $A\cap T\ne\varnothing$.
* For each $T\subseteq W$ with $g_i(T)>C$, let $Z_i(T)$ be the
  endpoints of all edges of $H_i[T]$. Require $Z_i(T)\not\subseteq A$.

For sets containing $x$, the old part avoids $A$ and hence sees no
erased edge. It must avoid $U$ as well. This proves the first rule.
For sets omitting $x$, $T$ becomes possible exactly when every
endpoint in $Z_i(T)$ is chosen. This proves the second. Only minimal
positive and minimal negative sets under inclusion are needed.

Every positive set contains an edge of colour $1-i$ in $W$. Otherwise
a witnessing independent $C$-set, which is ambient-safe, could be
enlarged by $x$. Every negative set contains an edge of colour $i$
because the old graph is capped and no edge inside $W$ is bare.
Moreover any witness to $g_i(T)>C$ contains a host triangle with one
edge in $H_i[T]$ and two legs of the other colour to a vertex outside
$W$. In fact the witnessing set contains no bare edge, $G[W]$ is
triangle-free by K₄-freeness, and all its side-$i$ edges are in $T$.
This identifies which link constraints are really needed.

### Consequence for a minimal failed signing problem

Consider the usual spoke assignment on $W$. With variables indicating
a spoke of colour $i$, each edge of the other colour demands at least
one chosen endpoint and each edge of colour $i$ forbids choosing both.
Suppose this formula is unsatisfiable but deleting **any single edge
clause** makes it satisfiable. This is a hypothesis on this particular
signing and link. Minimality of a Folkman host alone does not imply it.

If neither side passes the exact two-family test, then **every link
edge $uv$ of colour $i$ has both witnesses below**.

1. Erasing $uv$ alone from $H_i$ creates an independent $(C+1)$-set.
   In particular $u,v$ have a common neighbour outside $W$ on the
   opposite side in that witness.
2. There is an independent $C$-set of $H_{1-i}$ avoiding $U$ whose
   trace on $W$ contains $uv$ as its **only host edge**.

Indeed take an assignment satisfying all clauses but the one on $uv$.
Both endpoints receive colour $i$. On side $i$ every positive trace
is hit, and the only old edge that needs to be erased is $uv$.
Failure therefore forces witness 1. On the other side no erasure
is needed, and failure supplies a maximum missing its spokes. All its
link vertices have spokes of colour $i$, and the only possible host
edge among them is $uv$. The positive rule forces that edge. This proves
witness 2. The same conclusion holds edge by edge whenever the whole
formula is unsatisfiable and deleting that particular clause suffices.
Passing to an arbitrary minimal subformula would lose control of the
other edges and is insufficient for this inference.

Thus if either witness is missing for even one such edge the last
deletion is repaired, possibly by erasing one old edge. The criterion
is local to the final step. In a longer walk, sets of size $C$ are
still capped on intermediate remainders, but a successful graph after
a reverse edit need not have its independent sets safe there. Use (1)
or (2) for the rest of the debt.

## Checks

Run the standard-library [joint.py](joint.py) at repository root.
It tests (2) and the single-root rule against direct enumeration,
including the cases where two separate one-step successes cannot
coexist. As a concrete example the script uses the first signing of
[the five-block host](../Obstruction.md) at cap 15, omitting its
optional two interblock edges. All eleven link clauses are individually
necessary for unsatisfiability. No red extension with fixed old edges
exists, yet deleting just the first red literal edge and using its two
ends as the new neighbourhood works. The host is colourable.
The fixed-signing control in [Release.md](Release.md)
illustrates why a successful comparison may need a new neighbour
outside the old link.
