# Paying for a shared deletion with a Ramsey star

The common region of [ReservedContacts](ReservedContacts.md)
can be deleted outright. In particular its obstruction at $a+1$
points is impossible for $a\ge2$ in the strict gain regime of
that paper, **even with arbitrary odd cycles in all private links**.

The construction uses [CrossSites §4](CrossSites.md) and a
triangle-free Ramsey template together. One closed neighbourhood
of the template pays for the only possible simultaneous double
selection. There is no requirement on edges between different rows.

## 1. The order theorem

Write $M(a)$ for maximum triangle-free order at independence at
most $a$. Let $H$ be four-clique-free with safe rank at most $C$.
Safety forbids triangles and edges without a common neighbour.
Suppose $P$ consists of $p\ge a+1$ independent vertices with
pairwise disjoint neighbourhoods in $H$, where $a\ge1$. Suppose
every safe set in $H$ meeting $P$ has size at most $C-a$.

**Theorem.** At the same cap one can add
$$
                           M(a)+p-2                              \tag{1}
$$
vertices. In fact one can replace $M(a)$ by the order of any
triangle-free $J$ of independence at most $a$ admitting a proper
$p$-colouring with one vertex $v$ and all its neighbours using
just two specified colours, one for $v$ and one for its neighbours.

Take a Ramsey extremizer for $J$. Its maximum degree is at most
$a$ by triangle exclusion. Identify colours with $P$. Fix distinct
$r,s\in P$, colour $v$ by $r$ and all of $N_J(v)$ by $s$, then
greedily extend the colouring using the degree bound. Write
$B=P-\{r,s\}$ and $R_i=N_H(i)$.

Keep $H$. Install the vertices and edges of $J$, giving every
position of colour $i$ the row $R_i$. Also do the following.

* For each $i\in B$ add a copy $z_i$ on $R_i$, adjacent also to
  every original in $B-\{i\}$. Copies are mutually nonadjacent.
* Join $v$ to all originals in $B$ and every neighbour of $v$
  in $J$ to all copies. There are no other new edges.

On the originals $P$, copies and template the graph is triangle-free.
Indeed the cross edges among originals and copies are bipartite.
A template vertex sees only one side, and adjacent template vertices
have disjoint neighbours there because $N_J(v)$ is independent.
Every edge in this combined graph joins different colours, using
colour $i$ for both $i$ and $z_i$. Here reserving $r,s$ matters.
Thus it is bare even in the full graph by disjointness of the rows.
All remaining new triangles lie over old edges inside some $R_i$
already tipped by $i$. These rows are triangle-free. Hence there
is no four-clique and no old bare edge gains a tip.

Consider a safe output selection. Write $T$ for its part in $H-P$,
$U$ for its template positions and $I$ for the set of colours used
among originals, copies **and** template positions. Then $T\cup I$
is safe in $H$. Indeed each represented vertex tests every original
bare contact of its colour and every link edge of that colour.
The originals in $P$ are independent.

Among originals and copies at most one colour occurs twice.
If it does, the original excludes $v$ and the copy excludes all of
$N_J(v)$. Thus $U$ avoids the closed neighbourhood and $U\cup\{v\}$
is independent in $J$. Consequently
$$
  |U|+\mathbf1_{\text{a doubled colour among originals and copies}}
                          \le a.
$$
So the selection has size at most $|T|+|I|+a\le C$ when $I$ is
nonempty, and at most $C$ directly otherwise. This proves (1).
It uses the deficit once, including when every selected template
colour was already represented.

## 2. A physical price on any shared region

Take one maximum-order graph $G$ at cap $C$, delete any $q$
vertices, and let $P$ be independent in the remainder. Delete
a further $D$ outside $P$ containing all common neighbours of
distinct requests. It suffices that the deficit hypothesis hold
**after** this second deletion, with support recomputed there.
In particular it persists from the first remainder, since induced
deletion can only restrict safety on surviving points. Then
$$
             \boxed{|D|\ge p-2+M(a)-q.}                          \tag{2}
$$
Otherwise (1) beats the original order.

There is a strict version in the graph of
[HubPlacement](HubPlacement.md) when the deletion includes its
chosen hub and $P$ misses the hub's profile class. At equality,
take the sites to be $J$ and the copies together. Their rows are
full surviving neighbourhoods with perhaps additional originals
of $B$ as isolates, by disjointness. The representatives in $P$
are never row nonisolates. Adjacent sites have disjoint rows,
including the added isolates. The site graph is triangle-free.
Thus all profile hypotheses hold and the tie is impossible.

For example suppose $q+1\le M(a)$, and $p\ge q+1$ as in the
strict placement test, with $p\ge a+1$. Then **at least $M(a)-1$
physical shared points are necessary**, simply by taking $D$ to
be all shared points. The same conclusion holds at $q\le M(a)$
and $p\ge q$ under the strict profile version. For $a\ge2$,
$M(a)\ge 2a+\lfloor a/2\rfloor>a+2$ by pentagons and edges.
This excludes $|D|\le a+1$ and every width below $M(a)-1$.
In particular at the least $a$ with $q+1\le M(a)$ and $a\ge2$,
$q+1>M(a-1)\ge 2(a-1)$ ensures the required $p\ge a+1$.
The corresponding tie statement needs the profile hypothesis on
$P$ itself.

There is also a statement without a chosen pool size. For any
independent set $P$ of requests already of deficit at least $a$
after the first deletion, **every** $S\subseteq P$ of size
at least $a+1$ satisfies
$$
  |\{x:|N(x)\cap S|\ge2\}|\ge |S|+M(a)-q-2.                      \tag{3}
$$
The neighbourhoods here are in that same first remainder. Use
(2) separately with exactly the shared points of $S$. The
installations need not coexist.

## 3. Doubling all requests by controlling colour classes

There is a simpler variant with a larger gain when $a\ge2$ and
$J$ admits a proper $p$-colouring with classes of size at most
$a-1$. Take $B=P$ and omit both couplings to the star of $v$.
Then **all** $p$ vertices get copies and the gain is $p+|J|$.

Indeed in the double case, say at $i$, **no other original or
copy** can occur. If $|U|<a$, the earlier count works. Otherwise
$U$ uses a colour other than $i$, so the projection has gained at
least one more label. Thus $2+|U|\le |I|+a$ in this case too.
The profile proof still works. More generally for any proper
colouring one can double just the labels whose colour classes have
size below $a$, joining the copies to all other originals including
undoubled ones.

For $J$ of order $M(a)$ a sufficient condition is
$$
             p\ge a+1+\lfloor M(a)/a\rfloor .
$$
Greedily colour and split every class of size $a$ into two.
This condition holds automatically for $a\ge4$ at the least
inverse Ramsey depth with $p\ge m>M(a-1)$. Indeed $M(a)\le
M(a-1)+a+1$ by removing a closed neighbourhood. Using
$M(a-1)\ge2(a-1)$ gives
$(a-1)M(a-1)\ge a^2+a+1$ for $a\ge 5$. For $a=4$ the same
inequality follows from $M(3)\ge7$ by a pentagon and an edge.
Thus $a+1+M(a)/a\le M(a-1)+1$. In this range (2) and (3)
improve by two whenever the pool used meets the colour bound.
In particular the order screen on the whole pool becomes
$|D|\ge M(a)+1$ in both inverse regimes above.

**Why control the colours?** Give each of $p$ independent
requests a private star with $a+1$ leaves. Here $C=p(a+1)$ and
the best set through one request has size $C-a$. Use a matching
of $a$ edges as template and colour one shore entirely by a
doubled label $i$, the other by another label. Without the star
couplings one may take $i,z_i$, all leaves outside the star at
$i$, and the monochromatic shore. This has size $C+1$. Thus
arbitrary proper colourings cannot justify the all-copy rule.

The conclusions eliminate the proposed narrow common region at
the stated pool size. They do not guarantee that the initial
deletion gives enough high-deficit vertices. The unresolved
case also includes pools with shared regions large enough to
pay (2). No change of extremal graph was used.

[Physical checks](star_payment.py).
