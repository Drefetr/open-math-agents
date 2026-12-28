# Preserving the obstruction and the role of live deletion

The [22-vertex obstruction](Search.md) admits a general substitution.
Two consequences are useful for the uniform question.

1. For specified signs, even **connected** examples with arbitrarily
   large $N/C$ and arbitrarily large minimum side degree away from $v$
   can forbid every two-vertex replacement on both signs. Their only
   marked edges can still be the original eight. They can still be
   repaired by changing a single old edge simultaneously on both signs.
2. Restricting a proposed fixed-edge theorem to actual live deletions
   makes a substantial difference. In the general class with a
   **specified** terminal signing, a universal alternating-root repair
   there is equivalent to a universal single-vertex extension theorem
   **without any root hypothesis** on such terminal pairs. The reduction
   preserves the number of deletions. Neither implication establishes
   that the unrestricted single-vertex theorem holds.

A graph $H$ is blocked at cap $c$ if $\alpha(H)\le c$ and every
independent subset misses some independent $c$-set. This is exactly
failure of all triangle-free one-vertex extensions at cap $c$ fixing
every old edge. In particular its independence number is $c$.

## 1. Replace one guard

Fix the old graph of [Search](Search.md), with a guard $g\in E$.
More generally assume all contacts of $g$ are bare, $E$ is the
independent set of $C-1$ bare neighbours of $p$ other than $v$, and
on each sign every independent set of $K=H-v$ avoiding $p$ misses
an independent $C$-set of $K$. Use a guard in the exterior.
The base case has $C=7$.

Remove $g$. Put $m$ independent vertices in its place, each with
all the old neighbours of $g$. Call the new set $X$. Add disjoint
K₄-free graphs $D_j$ of safe caps $d_j$ with
$$
                         \sum_j d_j=m-1 .
$$
Each $x\in X$ sees at most one vertex in each $D_j$. There are no
other edges between these parts. For $U\subseteq X$ let $T_j(U)$
be its neighbourhood in $D_j$. It suffices to have
$$
       \sum_{j:\ T_j(U)=V(D_j)}d_j\ \ge\ |U|-1
                        \qquad(\varnothing\ne U\subseteq X).       \tag{1}
$$
One may also count any certified decrease in the maximum size of
an ambient-safe set avoiding $T_j(U)$, instead of counting just
fully covered parts. Only (1) is used below.

**Cap.** All the new connecting edges are bare. In particular the
neighbours of the original guard were host-independent. The old
triangles outside the removed vertex and the internal triangles of
each $D_j$ are preserved. The host is K₄-free. With no member of
$X$ a safe set has size at most $C+m-1$. With a nonempty selection
$U$ in $X$, its old part can gain $g$ safely, and the $D_j$ together
supply at most $m-1-(|U|-1)$ points. This gives the same upper bound.
The new guards $E'=(E-\{g\})\cup X$ with $v$ attain it. Write
$C'=C+m-1$.

**Obstruction.** Suppose on the retained set of each $D_j$ we have
a good signing with both sides blocked at $d_j$. Retain the original
signing elsewhere. For a side-independent set $I$ off $v,p$, project
its old part back, including $g$ exactly when $I$ meets $X$. The
projection is independent off $v,p$. There is an independent old
$C$-set $M$ off $v$ disjoint from the projection.

* If $g\in M$, replace $g$ by all $X$. The result misses $I$.
* If $g\notin M$, keep $M$ and in each retained part take a
  $d_j$-set missing $I$ there, using blockage on that same sign.

This proves disjointness at size $C'$ in both cases. Hence every
star on either enlarged remainder still contains $p$. Two adjacent
vertices cannot have such neighbourhoods and two nonadjacent ones
could take all of $E'$. This proves failure for arbitrary replacements.
The projection uses potentially different disjoint maxima for different
inputs. A single fixed choice in a part need not work.

**The old one-edge repairs survive.** For the 22-vertex example the
addition $4,13$ and deletion $1,7$ of Search §5 are away from the
guards, and their new neighbourhoods contain no guard. In the original
23-vertex output each guard has an independent neighbourhood. The
same replacement of that guard therefore remains triangle-free.
The cap proof works verbatim for independent sets, using the
independence bounds on the retained parts. Equivalently, do the same
one old edit and the same two insertions after the substitution.
All statements iterate at distinct original guards.

## 2. An explicit construction for one arbitrary part

Take one graph $D$ of order $h\ge1$, cap $d\ge1$, and $t=m-1-d$
extra parts each consisting of one bare edge. Take $m$ a power of
two at least $\max(4,2d+2,hd)$ and label $X$ by the vectors of
$\mathbb F_2^\ell$, $m=2^\ell$. For the $t$ edges take distinct
nonzero binary linear forms. Join $x$ to endpoint $f(x)$ of the
edge indexed by $f$. Each vertex of $D$ receives exactly
$\lfloor m/h\rfloor$ distinct contacts in $X$, using disjoint groups.
The remainder have no contact in $D$.

For $k=|U|\ge2$ at most $m/k$ linear forms, counting the zero form,
are constant on $U$. Indeed the differences from one fixed member
span a subspace of size at least $k$. A constant form must annihilate
that span. At least $m-m/k-d$ edge parts are fully covered. For
$2\le k\le m/2$ this is at least $k-1$, since
$m-m/k-k+1$ has minimum $m/2-1$ at the interval endpoints.
For $k>m/2$ every chosen form varies, giving $t$ parts. If $k>t+1$
fewer than $d$ vertices are omitted, so every vertex of $D$ is
reached as well. This proves (1), including the trivial singleton
case. Taking just $m-1$ binary edge parts also works for every power
of two $m\ge2$.

## 3. Reduction for genuine live routes

Fix a positive deletion count $s$. Allow arbitrary caps, orders and
K₄-free input graphs with a specified live route to colourability and
a specified good signing of the remainder. Live means membership in
a remaining minimal noncolourable marked witness. Compare these two
assertions, universally quantified in this class.

* On at least one side we can add one vertex, preserving every old
  edge and nonedge, triangle-freeness and the cap.
* Whenever a common degree-three root has the one-bare alternating
  link, on at least one side we can replace that root by two vertices
  preserving everything off it, triangle-freeness and the cap.

The first implies the second by using the old root as one replacement.
Conversely, if the first fails, take its **whole original host** as
$D$ in §2 and use its specified route and terminal signing. Both
terminal sides are blocked at its cap. All other marked components in
the enlarged host have a good signing. No triangle crosses between
components of the construction, so every minimal noncolourable witness
is in $D$ and the same $s$ choices remain live. The same terminal
signing combined with the alternating base and the bare edges defeats
the second assertion by §1. This proves the equivalence.

This also preserves the adaptive choices in
[Trace19](../../Cap19Research/AdaptiveClosure/lean/Trace19.lean)
when the route is required to have those choices. The live marked
degrees, energy and support at each stage do not change. Put
$u=\lfloor m/h\rfloor$. All live bare degrees increase by $u$,
since the new neighbours survive. The maximised score
$3e+2B-2(C-8)$ of [Energy](../Energy.md) shifts by the same amount
at every live vertex, namely $2u-2(C'-d)$ when starting from $D$.
Every payment shifts by $4u$. Thus minimisers of the negated score,
maximum-payment choices and the two alternatives of the stop rule
are preserved with the same witness floors. Numerical price
inequalities need not be preserved.

This is a reduction for **prescribed** signings and routes. It does
not imply a negative example after a positive number of live deletions
from the small colourable example alone. It does not handle a
quantifier allowing a different signing to be chosen, a requirement
of extremality at $M_3(C)$, or extra completion hypotheses on the host.

## 4. Large order relative to the cap

We give the construction explicitly to distinguish size and degree
restrictions from extremality. Fix any nonempty blocked triangle-free
graph $D$ of order $h$ and rank $d$. In (1) take
$$
        q=\lfloor m/(4d)\rfloor\text{ copies of }D,
     \qquad t=m-1-qd\text{ binary edges}.
$$
As before $m$ is a sufficiently large power of two. Use the linear
forms of §2 on the edge parts. They alone handle $2\le k\le m/2$
because only $qd\le m/4$ nonzero forms have been omitted.

For each copy of $D$ independently, assign a random permutation of
the $m$ vertices of $X$ to the contact groups of §2. We show there is
a choice for which **every** subset with $k>m/2$ misses full coverage
in fewer than $L=4h$ copies. For fixed such $U$ and one specified
vertex, all $\lfloor m/h\rfloor$ assigned contacts avoid $U$ with
probability at most $2^{-\lfloor m/h\rfloor}$, by sampling without
replacement. The probability of any bad choice of $U$ and $L$
copies is at most
$$
             2^m\binom qL (h\,2^{-\lfloor m/h\rfloor})^L .
$$
For fixed $h,d$ this tends to zero, since the polynomial factor is
dominated by $2^{-3m+O(h)}$. Fix a successful assignment. For
$k>m/2$ every binary edge is covered, and the left side of (1)
is at least $m-1-Ld$. This suffices when $m-k\ge Ld$. Otherwise
all vertices of every copy are reached for large enough $m$, since
$\lfloor m/h\rfloor\ge Ld$. Thus (1) holds in full. This is a
finite existence proof, with no sampling assumption in the result.

Apply this substitution separately at **all six** guards of the
small example. Both terminal graphs of a triangle-free part are
just the part itself. The host is connected, since every added
vertex meets a new guard for sufficiently large $m$. The exact
parameters are
$$
        C'=7+6(m-1),\qquad
        N'=22+6(m-1+2t+qh).
$$
Every old vertex except $v$ and the replaced guards originally saw
at least one guard, by the table in Search. It now has at least
$m$ neighbours in each sign. Each new guard meets at least $t$
edge parts. Each binary endpoint has $m/2$ contacts and each vertex
in a copy of $D$ has $\lfloor m/h\rfloor$. Thus the minimum degree
off $v$ tends to infinity on both sides, and
$$
                 \lim_{m\to\infty}N'/C'=5/2+h/(4d).
$$

For completeness $h/d$ is unbounded for blocked triangle-free graphs.
Fix $0<\epsilon<1$. In a random graph on $n$ vertices with edge
probability $n^{-3/4}$ the expected triangle count is less than
$n^{3/4}/6$. The expected number of independent sets of size
$r=\lceil\epsilon n\rceil$ is at most
$2^n\exp(-n^{-3/4}\binom r2)$, tending to zero. By Markov's
inequality and the union bound there is a graph with fewer than
$n/2$ triangles and no such independent set. Remove at most one
vertex per original triangle to leave more than $n/2$ vertices.
Take a maximum-order triangle-free graph at cap $d=r-1$. Its order
is finite by the elementary Ramsey bound, or by the maximum degree
bound $d$ and greedy colouring. It is blocked by extremality, and
its ratio exceeds $1/(2\epsilon)$. This proves the asserted
unboundedness. It supplies no claim of near-extremality for the
enlarged examples at their own caps.
