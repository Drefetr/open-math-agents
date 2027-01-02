# A common remainder at the original Ramsey price

There is a second way to handle the shared tips in
[TipBatches](TipBatches.md). It gives a price for **every**
return in one induced remainder, including adaptive returns
which need only work on large selections. Transferring that price
back to the original graph has a specific cost. A single fixed
triangle-free graph of lost supports must provide matchings into
the actual selections. The graph can be restricted to individually
essential edges.

The argument is finite. It uses smaller-cap comparison at the
original order and no independence estimate. It allows an
intermediate rank drop, which can be necessary. It does not
transfer mark minimality to the remainder.

## 1. Keeping the original price through a rank drop

Let $G$ be four-clique-free of intrinsic safe rank $C$ and order
$n>M(C)$ at the least failure. Safety excludes triangles and
bare edges, with status recomputed in each induced graph. Write
$M(i)=R(3,i+1)-1$, $M(0)=0$ and $B_j=n-M(C-j)$ for $1\le j\le C$.
Deleting a set which costs $j$ or more ranks requires at least
$B_j$ vertices. Only this statement will use the least failure.

Choose any $1\le r\le R\le C$. Put
$$
                  \lambda=B_r/R.
$$
There is a set $Z$, leaving $H=G-Z$ of rank $c=C-k$, with
$$
 k<r,\qquad Z=\varnothing\ \text{or}\quad
          0<k,\quad B_k\le |Z|<\lambda k .                          \tag{1}
$$
For **every** $W\subseteq V(H)$ and $D\subseteq Z$, set
$m=|W|-|D|$. Then
$$
 m<\lambda(R-k)\quad\Longrightarrow\quad
       s(G-((Z-D)\cup W))\ge c-\lfloor m/\lambda\rfloor,            \tag{2}
$$
where $s$ denotes intrinsic safe rank. Before integer rounding,
the inequality $s\ge c-m/\lambda$ is strict if $m<0$.

**Proof.** Among all deletions $Z$ maximize
$$
     \lambda\min\{R,C-s(G-Z)\}-|Z|,
$$
breaking ties by smallest cardinality. The empty deletion earns
zero, so a nonempty optimizer earns strictly more than zero.
Any rank loss at least $r$ would cost at least $B_r=\lambda R$.
This proves (1). Comparing with $(Z-D)\cup W$ gives
$$
 \min\{R,C-s(G-((Z-D)\cup W))\}\le k+m/\lambda ,
$$
strict for a smaller deletion. Under (2) the truncation cannot
bind. This proves the claim.

For $R=r$ the price is the full average $B_r/r$. If every
earlier $B_j/j$ is at least this large, the optimizer is the
original graph. For $R=r+h$ one retains price $B_r/(r+h)$ at
**all depths through $h+1$** in $H$, regardless of individual
jumps. In fact losing $j\le R-k$ ranks there costs at least
$\lambda j$. In particular if $B_r=o(n)$ and $r=o(C)$ this
costs only $o(n)$ original vertices and $o(C)$ ranks.
Unlike the local density maximizer in [RankLoss §3](RankLoss.md),
the remaining depth and losses are tied to the chosen original
Ramsey difference.

There is also a constructive forward version. Start with no
deletion. While the current loss $k<r$, any certified further
loss of $j\le R-k$ ranks for less than $\lambda j$ vertices
strictly increases the objective, even if more ranks disappear.
Reaching $r$ gives an actual order contradiction. No intermediate
step needs to pay for itself at its own Ramsey difference.
This version alone need not enforce the restoration comparisons
for $D\ne\varnothing$.

## 2. One graph of essential lost supports

On $V(H)$ take the originally marked edges which are bare in $H$.
Together with original safety these pairs describe intrinsic safety
in $H$ exactly. Thin the pairs to an inclusion-minimal graph $F$
such that every originally safe subset of $H$ avoiding $F$ has
size at most $c$. This need only preserve the rank. Each edge
of $F$ lost a nonempty set of tips entirely in $Z$. It is bare
in $H$, so $F$ is triangle-free. For each $e\in F$ there is an
originally safe $(c+1)$-set in $H$ inducing exactly $e$ in $F$.
Indeed remove the constraint $e$ and use minimality. The witness
cannot have more than $c+1$ points since dropping one endpoint
repairs it. These private witnesses need not be intrinsic after
dropping an endpoint since other lost edges may have been thinned.

Let $W\subseteq V(H)$, $|W|<\lambda(R-k)$, and take **any**
maximum intrinsic selection $T$ of $H-W$. Write
$$
                 a=c-|T|\le\lfloor |W|/\lambda\rfloor .             \tag{3}
$$
For every $P\subseteq W$ for which $T\cup P$ is originally safe,
$$
        \boxed{\qquad \tau(F[T\cup P])\ge |P|-a .\qquad}            \tag{4}
$$
Indeed removing a minimum vertex cover leaves an originally
safe set avoiding $F$. This works for all such $P$ in the
**same** $T$, even if chosen after seeing $T$.
The restriction to $T$ has no $F$-edges by intrinsic safety.

If $P$ is independent in $F$, the graph in (4) is bipartite.
By König's theorem there is a matching from $P$ to $T$ missing
at most $a$ pivots. Original independence suffices. If $P$ has
internal $F$-edges one may use any independent subset in $F[P]$
instead, or retain the cover version. In particular a return
already valid in $H$ has $|P|\le a$. The same price applies to
exchanges: if dropping $L\subseteq T$ permits $P$ to return
in $G$, the lower bound on $F[(T-L)\cup P]$ is $|P|-|L|-a$.

For a singleton restoration $z\in Z$, (2) forces rank at least
$c+1$ on $H+z$. Either some such excess uses $z$, or a restored
edge of $F$ has **unique** original tip $z$. In fact an excess
avoiding $z$ must contain an $F$ edge and every such edge in it
has that unique tip. More generally any selection on the swapped
graph in (2) can be restricted to $H$ by dropping members of
$D$. Every induced $F$ edge on that restriction has a real tip
in $D$. A maximum selection there must have at least
$\lceil -m/\lambda\rceil$ points in $D$ plus cover cost combined
when $m<0$, with strict improvement by one at integral ratios.
This follows by dropping those points and a cover to reach at
most $c$.

## 3. Original groups and one shared bill

For a safe $P$ call $Y\supseteq P$ a universal bill when every
intrinsically safe set of $G-Y$ can take all of $P$ back in $G$.
This includes payments by deleting other tips, with no count or
overlap restriction. In (3) every original group with
$P\subseteq W$ and $Y\subseteq W\cup Z$ qualifies for (4).
Indeed $T$ is intrinsically safe in the induced subgraph $H-W$
of $G-Y$ and remains safe upon restoring vertices. If $P$ meets
$Z$, use $P-Z$ instead, provided $P-Z\subseteq W$.

One may take $W$ to be the **union** of the bills outside $Z$,
together with any common further deletion. Only this union
enters (3). The matching for a union of groups requires that the
union actually returns with $T$ and is independent in $F$.
Separate matchings into one $T$ need not be disjoint.

Here is a robust transfer test for one independent group $P$
disjoint from $Z$. Take $P\subseteq W_0$ with $Y-Z\subseteq W_0$
and choose $1\le j\le\min(|P|,R-k)$ with $|W_0|<\lambda j$.
For every additional deletion $Q$ outside $Z\cup W_0$ with
$|Q|<\lambda j-|W_0|$, **every** maximum intrinsic selection
in $H-(W_0\cup Q)$ supports an $F$ matching of size at least
$|P|-j+1$ from $P$. In particular, for each $A\subseteq P$
with $|A|\ge j$,
$$
    |N_F(A)-W_0|\ \ge\ |A|-j+\lceil\lambda j-|W_0|\rceil .          \tag{5}
$$
Otherwise delete up to $\lceil\lambda j-|W_0|\rceil-1$ of those
neighbours. Fewer than $|A|-j+1$ would remain, contradicting
the matching. These are contacts of originally supported edges
whose **entire** support was deleted in the single $Z$. No
choice of separate supporting graphs is used.

Thus a cheap original independent group either meets the initial
deletion, exceeds the depth window, or has a robust obstruction
in $F$. For example, if $|P|\le R-k$ and $|Y|<\lambda|P|$ then
$P$ meets $Z\cup V_+(F)$, where $V_+$ denotes nonisolated vertices.
This last transversal need not be small. The stronger information
is the simultaneous witness and deletion budget in (3)–(5).

## 4. One deleted point can enforce an unbounded price

Here is a limitation at **asymptotically full order**. The inputs
are below Ramsey order, so this tests (1)–(5) and does not give
first failures. The only order condition needed for the optimizer
at a fixed $r$ is that loss of at least $r$ costs at least $B_r$.

Take increasing record indices $d$ of $\rho=M(d)/d$.
They exist with $\rho\to\infty$ by [classical Ramsey growth](RankLoss.md).
Write $m=M(d)$ and take a triangle-free extremizer $L$ on $m$
vertices with the fewest edges. Its independence is $d$, and
deleting any edge increases independence. Every induced subset
of independence $i$ has order at most $\rho i$ by the record
choice. In particular $\delta(L)\ge\rho-1$ by deleting a closed
neighbourhood. Form the cone over $L$ with apex $z$.

We specify the padding to keep the **full** price $R=r$.
Let $s=m\rho^{1/4}$ and choose $b$ maximizing $M(b)-sb$ on
$0\le b\le\lfloor m\sqrt\rho\rfloor$. The maximum is positive
for all large records, since at the upper endpoint $u$,
$M(u)/u=\Omega(u/\log u)\gg s$ with ratio tending to infinity
by the same growth theorem. Consequently
$$
     M(b)-M(b-j)\ge sj\quad(1\le j\le b),\qquad
     b\ge s-O(1).
$$
Indeed $M(b)-M(b-1)\le b+1$ by deleting a closed neighbourhood.
Take a triangle-free extremizer of cap $b$ as padding and join
$z$ to one point of each connected component of the padding.
These edges are bare. This makes the graph connected. Thus
$$
 n=M(b)+m+1,\quad C=b+m,\quad r=R=m+1,\quad
 \lambda=\frac{m+1+M(b)-M(b-1)}{m+1}.
$$
The cone has rank $m$, since all its base points are safe
and the entire cone is not. Omitting $z$ while retaining its
support permits the entire base and a padding maximum together. Losing $r$ ranks in the union leaves
rank at most $b-1$. To check the order threshold for this input, if $z$ is gone or
no base point survives, the remainder is triangle-free. Otherwise
let $i\ge1$ base points survive. All $i$ are safe together by
support from $z$ and can accompany a padding maximum of the
remaining padding. The surviving order is at most
$i+1+M(b-1-i)\le M(b-1)$ by disjoint union and $M(i)\ge2i$.

Here $\lambda\to\infty$ and $\lambda<\rho$ for large records,
using $s\le M(b)-M(b-1)\le b+1$ and $b\le m\sqrt\rho$.
The order is below $M(C)$ by disjoint union since $M(m)>m+1$.
Also $M(C)-M(b)\le m(C+1)=o(M(b))$ since $b\ge s-O(1)$,
$b\le m\sqrt\rho$ and $\log m=o(\rho^{1/4})$.
Thus $n/M(C)\to1$.

The unique optimizer deletes just $z$. Indeed, ignoring the
truncation is equivalent to maximizing order minus $\lambda$
times rank on the remainder. With $z$ absent, the full padding strictly maximizes its
contribution by the $s$-slope inequality and $s>\lambda$.
The remaining base contributes at most $(\rho-\lambda)i$ at
rank $i\le d$, with the maximum attained only by the whole base.
Keeping $z$ with $a$ base vertices gives at most the full padding
contribution plus $1+a-\lambda a\le1$, by using all $a$ vertices
without choosing $z$. This is worse than the whole base contribution
$(\rho-\lambda)d>1$. The optimizer loses $k=m-d<r$ ranks, so
truncation preserves it.

Every independent subset $P$ of the base has original universal
bill $P\cup\{z\}$. All base edges in the remainder become bare.
Every one is needed in $F$ by edge minimality of $L$, using an
independent $(d+1)$-set after edge erasure together with a maximum
of the padding. In particular all $m$ singleton groups are cheap
and avoid the optimizer's deletion, but each now requires at least
$\lceil\lambda-1\rceil$ neighbours in (5). The pivot set avoids $Z$ while its bill contains $z$. This concentration explains why bounding $|Z|$
alone cannot transfer universal returns. The apex is a cut vertex
and the order deficit is genuine.

[Finite checks](price_remainder.py) test rank optimization, swaps,
essential edges, simultaneous cover costs and the cone mechanism.
They do not certify a record sequence or the general comparison.
