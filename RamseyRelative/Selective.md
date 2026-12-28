# Selective completion and local exchanges

The full completion in [Gluing.md](Gluing.md) can fail because a proposed
old edge closes a triangle. Keeping just the allowable edges, then
exchanging a small part of an independent set, handles additional cases.
For example this restores a vertex to a seven-cycle at cap three.

## One pair

Let $H$ be triangle-free on $F$ with $\alpha(H)\le C$. Fix distinct
nonadjacent anchors $x,y$, and write
$$
 D=N(x)\cup N(y),\quad T=N(x)\cap N(y),\quad
 R=F\setminus(D\cup\{x,y\}).
$$
All neighbourhoods are in $H$. Retain the old graph. Between
$N(x)\setminus T$ and $N(y)\setminus T$ add each missing edge $ab$
for which $N(a)\cap N(b)=\varnothing$. Call the old graph so completed
$H^+$. Add a vertex $z$ adjacent just to $x,y$.

This is triangle-free. A triangle using one added old edge would require
a common old neighbour. Two added edges in a triangle would require an
edge within an independent shore, and $xy$ is absent. Further, $H^+$
is the unique largest possible triangle-free supergraph of $H$ obtained
by adding edges solely inside $D$. Any other missing pair there already
shares a neighbour, possibly $x$ or $y$.

Consequently the following criterion is necessary and sufficient for
**some** such addition inside $D$ to work with $N(z)=\{x,y\}$.
For every independent $U\subseteq D$ in $H^+$ require
$$
 |U|+\alpha\big(H[R\setminus N_H(U)]\big)\le C-1,             \tag{1}
$$
where $N_H(U)$ is the union of the old open neighbourhoods. Indeed the
left side is the largest old part of an independent set containing $z$
and having trace $U$ on $D$. Independent sets omitting $z$ are already
bounded, and adding edges cannot increase independence.

## A local sufficient test

For each independent $U\subseteq D$ in $H^+$ that meets both
neighbourhoods, put
$$
 K(U)=\{w\in R:N(w)\subseteq D,\ N(w)\cap U\ne\varnothing\}.
$$
A sufficient condition involving only local adjacency is
$$
 |U|<2+|K(U)|.                                               \tag{2}
$$
In particular, the two neighbourhoods may overlap.

To prove this, let $S$ be the old part of an independent set containing
$z$, and set $U=S\cap D$. If $S$ misses an anchor's neighbourhood, add
that anchor to $S$. Otherwise remove $U$ and insert $\{x,y\}\cup K(U)$.
These are independent in $H$, outside $S$ and have no neighbours in
$S\setminus U$. The resulting old independent set has size at least
$|S|+1$. This proves (1) by comparison with $\alpha(H)$.

For several pairs satisfying (2), require endpoints of different pairs
to have distance at least three in $H$. Use the original graph in all
tests, perform the completions simultaneously and keep the new vertices
mutually nonadjacent. The $D_i$ are disjoint and contain no anchors, so
old edges added for different pairs cannot meet. This preserves
triangle-freeness. For each selected new vertex perform the exchange
above. Each replacement vertex has all neighbours in its own $D_i$.
A vertex in $K_i$ lies in no other $D_j$ since otherwise it would have
an anchor as a neighbour. It cannot be an anchor elsewhere since it has
a neighbour in $D_i$. Nonempty neighbourhoods contained in disjoint
$D_i$ also rule out a shared replacement in two $K_i$. Hence all
replacements are distinct and mutually independent. The gains add,
giving the same cap for the enlarged graph.

## A path count for the paid ledger

If $T=\varnothing$, a quick sufficient test for (2) is that **every**
$a\in N(x),b\in N(y)$ sharing a neighbour have at least one common
neighbour of degree two. For $A=U\cap N(x)$ and $B=U\cap N(y)$ both
nonempty, every pair in $A\times B$ shares a neighbour by construction.
The degree-two witnesses are distinct for distinct pairs and are all
in $K(U)$, since a common neighbour cannot lie on either independent
shore or be an anchor. Hence
$$
 |K(U)|\ge |A||B|\ge |A|+|B|-1.
$$

In the greedy argument of [Gluing.md, §3](Gluing.md), one can therefore
drop all simple paths of length four whose middle vertex has degree
two. Indeed any pair failing the quick test is an edge, has a common
neighbour, or has a path $x,a,w,b,y$ with $d_w\ge3$. An explicit upper
bound on the number of excluded unordered pairs is
$$
 P_*(H)=|E(H)|+\sum_v\binom{d_v}2+
  \sum_{w:d_w\ge3}\ \sum_{\{a,b\}\subseteq N(w)}
         (d_a-1)(d_b-1).
$$
The last sum counts choices of one additional endpoint at each side of
the middle two edges, possibly overcounting. If $\Delta\ge1$ bounds the
maximum degree and $D_H=\sum_v d_v$, then
$$
 2P_*(H)\le \Delta D_H+(\Delta-1)^3\sum_{w:d_w\ge3}d_w.
$$
Thus with the same $L=N-2(d-1)(1+\Delta^2)\ge2$, if neither terminal
side supplies $d$ pairs, one necessarily has
$$
 4\binom L2\le \Delta T_{\rm sum}+(\Delta-1)^3 T_{\ge3},
$$
where $T_{\rm sum}$ is the degree sum over both sides, and $T_{\ge3}$
counts only degrees at least three, tested separately on each side.
This can be weak when most vertices have large degree.

## Strict separation and checks

In $C_7$ every maximal independent set has size three, since two closed
neighbourhoods cover at most six vertices and $\alpha(C_7)=3$. A unit
rotation gives a disjoint independent triple. So no independent new
neighbourhood can hit all maximum sets. No pair passes the full
completion test either, since a pair at distance three has an alternate
path of length four. Yet $x=0,y=3$ in cyclic order pass the degree-two
test. The only cross pair sharing a neighbour is $6,4$, with witness 5.
The added old edges are $1,4$ and $6,2$. This gives order eight at cap
three. As a negative control the same scheme fails on anchors 0 and 2
in $C_5$ at cap two.

Run `python3 -B RamseyRelative/selective.py`. Across the 6,228 labelled
triangle-free graphs on one through six vertices, the degree-two,
local and exact tests accept 30,601, 42,658 and 44,878 unordered
anchor pairs respectively. Of the local successes, 12,057 have a common
neighbour. The script checks (1) against direct independence and checks
all 3,453 compatible collections of two or more local pairs under the
stated distance condition.
