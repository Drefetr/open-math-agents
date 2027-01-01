# An overlap gap at Ramsey scale, with and without marks

The obstruction in [MixedReturns](MixedReturns.md) can persist
simultaneously at every maximum, with the full asymptotic number
of exterior selections. Even large marked degrees and many tips
on every marked edge are compatible with this behaviour.

Fix $0<\epsilon<1/12$. There are arbitrarily large four-clique-free
graphs $G$ of safe cap $C$ with the following properties. Constants
can depend on $\epsilon$. Safety excludes bare edges and triangles.

1. The order is $\Theta(C^2/\log C)$. Every vertex has
   $\Omega(C)$ bare neighbours and $\Omega(C/\log C)$ marked
   neighbours. Every marked edge has $\Omega(C/\log C)$ tips.
2. For **every** maximum $T$ and **every** safe $F$ of size at
   least $(1-\epsilon)C$, either
   $|T\cap F|<\epsilon C$ or $|T\cap F|>(1-2\epsilon)C$.
3. For every such $T$ there are $\Omega(C/\log C)$ pairwise
   disjoint safe sets outside it of deficit at most $\epsilon C/2$.
   On each, every split of $T$ with at least $C/5$ points per
   shore has $\Omega(C)$ disjoint three-point contradictions
   from original bare edges alone.
4. For **any prescribed maximum** there is a spanning triangle-free
   subgraph of independence number exactly $C$ retaining that
   maximum. It still satisfies the overlap and exterior conclusions.

In §5 even the marked graph has vertex connectivity
$\Omega(C/\log C)$ if we allow fewer than $s=O(C)$ bare-degree
exceptions.

This is a scale control. It has order **at most** $M(C)$ by item 4,
where $M(C)$ is triangle-free Ramsey order. No assertion of proximity
to the exact threshold is intended. The construction distinguishes
the simultaneous obstruction from the order and minimality assumptions
needed for a contradiction.

## 1. A host with internal triangle blocks

Put $\delta=\epsilon/16$. For growing integers $h$ set
$$
 a=\lceil\delta h\rceil,\quad r=\lceil K\log h\rceil,\quad
 R=2hr,\quad L=(2h+a)r,\quad
 k=\lfloor cL/\log L\rfloor,\quad n=kL .
$$
Use $k$ layers of size $L$, each consisting of $r$ blocks.
In each block install a complete tripartite graph with parts
$a,h,h$. There are no other internal edges. A safe selection
can take at most two parts per block, hence at most $R$ per
layer. We will keep all cross-layer edges bare.

Here is the only external construction input. By
[Guo and Warnke, Theorem 4, p. 3](https://arxiv.org/pdf/1711.05877#page=3),
for $\gamma=\delta/100$ we can fix positive constants $\beta,D$
such that, with
$$
          s=\lceil D\sqrt{n\log n}\rceil,\qquad
          \rho=\sqrt{\beta\log n/n},
$$
every sufficiently large host $H$ on $n$ vertices has a spanning
triangle-free subgraph $Q$ satisfying
$$
 e_Q(X,Y)\ge \rho e_H(X,Y)/2                                       \tag{1}
$$
for all disjoint $s$-sets with $e_H(X,Y)\ge\gamma s^2$.
This uses their relative error $1/2$ and a sufficiently small
fixed $\beta$.

Choose $c>0$ small enough that $s\le\delta^2 R/1000$, then $K$
large enough that $s/h\ge2000\log n$ for large $h$. This is
possible since $s/L\to D\sqrt{2c}$ and $\log n\sim2\log h$.

We construct the host for (1) on the cross-layer pairs only.
For every vertex and every block in a different layer independently
choose one of the three parts uniformly. Allow an edge exactly
when each endpoint chose the part containing the other.
Consequently a vertex cannot see an internal edge of a different
layer. We may arrange both
$$
 \deg_H(v)\ge\delta n/24,\qquad
 e_H(X,Y)\ge s^2/18                                                 \tag{2}
$$
where the second assertion concerns all $s$-sets $X,Y$ whose
sets of occupied layers are disjoint.

Indeed, conditional on one vertex's choices, it has at least
$(n-L)a/(2h+a)\ge\delta n/4$ candidates for large $h$, each
reciprocating independently with probability $1/3$. The chance
of failing the degree bound is exponentially small in $n$.
For fixed $X,Y$ the expected count is $s^2/9$. Changing one
choice affects at most the number of opposite points in its
target block, at most $3h$ (the block may meet all three parts).
These bounds sum to $2s^2$, so their squares sum to at most
$6hs^2$. The bounded differences tail bound gives failure
probability at most $\exp(-s^2/(972h))$. To see this bound,
expose choices one by one. A conditional expectation increment
of range length $b$ has exponential moment at argument $u$ at
most $\exp(u^2b^2/8)$, since the log moment has initial value
and slope zero and second derivative a tilted variance at most
$b^2/4$. Multiply and optimize at downward deviation $s^2/18$.
The union bound over at most $n^{2s}$ choices succeeds by the
choice of $K$. This proves (2).

Use $Q$ from (1) for the cross-layer edges. There is no triangle
with three layers, and the part choices forbid triangles with
two layers. All triangles are internal to individual blocks,
so there is no four-clique.

## 2. Pruning with the same edge estimate

While a vertex has remaining $Q$-degree below $\gamma\rho n/4$,
delete it. Whenever a block part falls below half its original
size, immediately remove the whole remaining block. Fewer than
$s$ individual low-degree steps occur.

Otherwise stop just after the first $s$ such steps and all
associated block removals. At most $s(1+6/\delta)$ vertices
have gone, since each discarded block required at least $a/2$
individual steps. Let $X$ be the $s$ individually removed points
and $W$ the surviving set. By (2) every point of $X$ still has
at least $\delta n/30$ host neighbours in $W$ for large $h$.
A uniform $s$-subset $Y$ of $W$ has
$\mathbb E e_H(X,Y)\ge 3\gamma s^2$. The draws below the
threshold in (1) contribute at most $\gamma s^2$ to that
expectation. Thus $\mathbb E e_Q(X,Y)\ge\gamma\rho s^2$,
giving $e_Q(X,W)\ge\gamma\rho s|W|$. This contradicts the sum
of the deletion degrees, since $|W|>n/2$.

In total fewer than $\delta R/100$ points have gone. In the
remaining graph $G$, every surviving block retains at least
half of each part. This supplies the marked degrees and tip
counts in item 1. The remaining bare degree is at least
$\gamma\rho n/4=\Omega(R)$. The order is $n-o(n)$.

## 3. Concentration and simultaneous witnesses

Any $s$ points and another $s$ points using disjoint layer
indices have a bare edge between them by (1)–(2). Therefore
every safe set of size at least $3s$ has all but fewer than $s$
points in one layer. Indeed a layer of size at least $s$ in
the set forces this directly. Otherwise accumulate layers until
first reaching $s$, leaving at least $s$ points elsewhere.

Taking the two large surviving parts (the original $h$-parts)
in each block of a single layer gives a safe set of size at
least $R-\delta R/100$. Hence
$$
        R-\delta R/100\le C\le R+s,\qquad L\le(1+\delta)R.
$$
This proves the order and degree scales. Write the concentrating
layer of a large selection as its home. Different homes for
$T,F$ give overlap below $2s$. The same home gives overlap at
least $(2-\epsilon)C-2s-L>(1-2\epsilon)C$, proving item 2.

Use the two original large parts in every other layer, subtracting
$T$. Each resulting $S$ misses at most $\delta R/100+2s$ points
from cap. These are the required disjoint exterior selections.
For a split $T=A\sqcup B$ as in item 3, greedily pack triples
$a',x,b'$ with $a',b'$ in the respective shores in the home of
$T$ and $x\in S$ bare-adjacent to both. As long as both remaining
home shores have size at least $s$, fewer than $s$ points of $S$
can miss each shore. Thus while more than $2s$ remain in $S$,
another triple exists. This gives $\Omega(C)$ disjoint opposite
units on each layer for every split. The same proof tolerates a
sufficiently small constant times $C$ further deletions per layer
and in the home.

## 4. Exact preservation and the missing hypothesis

Erase all edges between the two large parts of each block.
For each vertex of its small part keep its contacts to just one
large part. If the vertex belongs to the prescribed $T$, pick
a large part avoided by $T$, possible by safety. Otherwise either
choice works. Keep all of $Q$.

The result is triangle-free, and $T$ is independent. Every
independent set in it was originally safe since it avoids the
old bare edges and cannot take a whole internal triangle.
The independence number is exactly $C$. Every new maximum was
an old maximum, so item 2 persists. The two original large parts
are independent together in each layer, and all bare contacts
used by the packing remain. Thus item 3 persists even for a
different maximum of this one triangle-free graph.

The same construction can preserve a whole family of maxima
provided that for each small-part vertex the maxima using it
jointly avoid at least one of its two large parts. In particular
no assumption about common maxima of independent extremizers
enters the proof.

This gives a limitation of the mixed-return approach. Its
short contradictions can all come from bare contacts even with
substantial marked structure everywhere. The construction fails
minimum markedness in a specific way. No triangle crosses the
blocks and every block admits the reduction above. To force
progress from the overlap gap one must still use information
beyond Ramsey-scale order, many disjoint layers and abundant
marks, such as interference between the actual triangle
supports or the strict threshold $n>M(C)$.

## 5. Even the marked graph can be highly connected

In a variant the spanning graph of marked edges remains connected
after deletion of fewer than $a=\Omega(C/\log C)$ arbitrary vertices.
Items 2–4 and the marked bounds of item 1 still hold. Here the
linear bare degree is asserted for all but fewer than $s$ vertices.

Use the same sizes, increasing $K$ if necessary. Place all $kr$
blocks on one cycle. Join each small part also to both large
parts of the next block, completely. All these new edges are
intended to be marked. The graph so far is tripartite, and
every triangle uses the two large parts of one block and a
small point from that block or its predecessor.

For each vertex independently sample one part in **every**
block as before, then suppress a small-part choice whenever
the next choice is large. The surviving choices form an
independent set of the graph so far. Use reciprocal surviving
choices to define the cross-layer host, now excluding pairs
at cyclic block distance at most two as well. Thus no triangle
can use one host edge and two previously installed edges, by
distance. Nor can one use two host edges and one previously
installed edge, by independence. Apply (1) as before. Every
edge of $Q$ is bare, and each installed edge has at least
$a$ tips. Each layer still contains its two large parts per
block as an independent set in the absence of the internal
large-to-large edges, and as a safe set before their erasure.

For precision, each eligible pair is allowed with probability
at least $1/81$, since a specified part survives with probability
at least $1/9$ for each endpoint independently. In a test of
two $s$-sets on disjoint layers at most $15hs$ pairs are too
close. Thus the expected count is at least $s^2/162$ for
large enough $K$. A changed choice affects two target blocks,
giving bounds at most $6h$ with sum at most $4s^2$. The same
tail estimate gives failure probability at most
$\exp(-s^2/(12\cdot324^2h))$ for the lower bound $s^2/324$.
Take $s/h\ge10^7\log n$. This suffices for the union bound,
and $1/324>\gamma$.

To check the degree assertion, for each vertex all but at
most $r+5$ target blocks are eligible. With probability
$1-\exp(-\Omega(kr))$ at least half of the eligible blocks
choose a large part, by the independent choices before
suppression. Those choices all survive. This gives at least
$n/8$ candidate points for large $h$, each independently
reciprocating with probability at least $1/9$. In particular
the host degree bound in (2) holds simultaneously with the
cut bounds. Use **no pruning**. The averaging proof of §2 with
$X$ any $s$ low-degree vertices and $W$ its complement rules
out $s$ exceptions.

Every block remains connected internally and linked to the
next after fewer than $a$ deletions. The proof of §3 still
uses only bare edges of $Q$ across layer cuts. Finally the
choice in §4 can be made separately at each small vertex
for **each** large-part pair it sees. Safety of $T$ ensures
that one side of each such pair is available whenever this
vertex belongs to $T$. Thus even highly connected marks
allow exact reduction here. The triangles still have the
specific form of a small point over one large-part pair.

[Finite checks](planted_layers.py) cover the deterministic
parts of the construction. The asymptotic host input is the
cited theorem.
