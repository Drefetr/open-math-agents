# Crossing the two terminal profiles and paying four vertices per slot

Let $F$ be the common remainder, $d=k+1$ the number erased, $C$ the
safe cap and $H_0,H_1$ the two actual terminal sides. The lemmas below
work with arbitrary finite graphs. They give a sufficient test for all
$d$ and a class of connected noncolourable hosts where it succeeds for
every paid route. They do not show the test always succeeds.

## Six profile inequalities for an entire batch

Take a triangle-free graph $K$ on $F$, possibly obtained by mixing the
sides as below. Choose four pairwise disjoint subsets
$U_+,U_-,V_+,V_-$, each independent in $K$. Call them sectors.
Vertices outside the sectors are neutral. For $R\subseteq F$ put
$a(R)=\alpha(K[F\setminus R])$. Write $p=\lceil d/4\rceil\ge1$.

Form $K_p$ by adding $p$ rows and $p$ columns. Each row or column is
an edge with endpoints labelled $+,-$. For row $i$ and column $j$
join equal signs if $i\le j$, and opposite signs if $i>j$.
Join $U_s$ to the sign-$s$ endpoint in each column, and $V_s$ to the
sign-$(-s)$ endpoint in each row. These are all the new edges.

**Exact recurrence.** With $B$ ranging over the four sectors,

$$
 \alpha(K_p)=\max\left\{a(\varnothing),\;
 p+\max_B a(B),\;
 p+1+\max_{s\in\{+,-\}} a(U_s\cup V_s)\right\}.                 \tag{1}
$$

Thus if $a(\varnothing)\le C$ and

$$
 a(B)\le C-p\quad(\text{four tests}),\qquad
 a(U_s\cup V_s)\le C-p-1\quad(\text{two tests}),               \tag{2}
$$

the construction restores all $d$ vertices by restricting away any
surplus. For $d=4p$ these conditions are also necessary for this
construction. The maximum number of full slots for fixed sectors is
obtained by taking the least of the six upper bounds on $p$ and
clipping below at zero. This does not require searching $2^d$ choices.

The new graph is triangle-free. Two new vertices adjacent to one
old vertex are in distinct rows with the same sign or in distinct
columns with the same sign, hence nonadjacent. The old neighbourhood
of each new vertex is independent. Within the new part a triangle
would use both ends of a row or column, but any vertex in the other
type meets only one end.

To prove (1), fix an old independent set $I$. A new column can use
sign $s$ exactly when $I$ misses $U_s$, and a new row can use sign
$s$ exactly when $I$ misses $V_{-s}$. If $I$ hits all four sectors
the gain is zero. If it misses one, a full set of $p$ rows or columns
of a single sign is available. The gain is $p+1$ exactly when some
$U_s\cup V_s$ is missed. Indeed in that case use sign $s$ in all the
columns and row 1 of sign $-s$. If neither union is missed, any
available row and column must have the same sign. Then every selected
column has strictly smaller index than every selected row, giving at
most $p$ vertices.

For the general upper bound $p+1$, order the $2p$ positions
row 1, column 1, row 2, column 2, and so on. No independent set
occupies four positions alternating in type. The required sign
products on the four cross pairs have product $-1$, whereas multiplying
the four actual products gives $+1$. Thus the selected types have at
most three runs. Divide the full list at the run boundaries. In each
of the at most three consecutive segments only one type is used,
contributing at most half the length rounded up. The total length is
even, giving the claimed upper bound. Maximising over $I$ proves (1).

There are two useful interpretations.

* At full old capacity, every old maximum must meet all four independent
  sectors. On an unextendible fixed side even one such transversal
  fails, so splicing or some other change to old edges is essential.
* At old capacity $C-p$, it suffices that two disjoint induced bipartite
  sets each hit every old maximum. Their bipartitions give the four
  sectors. No old independent set of size below $C-p$ needs to be
  tested in that case.

## Constructing the old graph from the two sides

Partition $F=L\sqcup R$. Start with $H_0[L]$ and $H_1[R]$, with no old
cross edges. Keep a boundary in each block and its exact removal
profile. If restricting the available input to traces of the original
sides, the queries for the left block have the form
$\alpha(H_0[F\setminus(R\cup X)])$ with $X\subseteq L$,
and symmetrically for the right. The top traces down to size
$C-d+1$ of each **whole** side may be insufficient for summing these
block maxima. Use the needed lower levels too, or compute the profiles
again on the restrictions.

Order $m$ slots, each belonging to a single block. At each slot put
disjoint $+$ and $-$ sets of that block. All slots are mutually
disjoint. Other vertices are neutral. Between different blocks add
edges only between occupied slots. A pair is joined if its signs agree
when the left slot precedes the right, or differ when the right slot
precedes the left. For triangle-freeness require the cross neighbourhood
of every vertex to be independent in the other block. This is necessary
and sufficient because every mixed triangle has two vertices in one
block. Check the four sector conditions separately for (1).

**Two-cut contraction.** The independence number of this splice,
including after any prescribed vertex removal, is the maximum of at
most $2+4\binom{m+2}{2}$ sums of one restricted independence number in
each block.

* Allow all left vertices and just the right neutral vertices, or the
  reverse.
* Cut the list into three consecutive intervals, possibly empty.
  For $s\in\{+,-\}$ permit just one block and sign per interval, using
  one of the following two patterns. Always allow neutral vertices.

| First interval | Middle interval | Last interval |
|---|---|---|
| $L_s$ | $R_{-s}$ | $L_{-s}$ |
| $R_s$ | $L_s$ | $R_{-s}$ |

Intersect each permitted set with the surviving vertices. No cross
edge joins two permitted vertices, so the two block maxima add.
Conversely if both types of slots are occupied by an independent set,
the four-alternation argument in (1) gives at most three runs. Any
one occupied slot of the other block fixes the signs throughout a
run. The sign rule forces precisely the displayed patterns. This
proves the contraction, using the **same two cuts** for the two sides.
Taking independent maxima over the cuts before adding could lose the
required bound. If each slot is itself one of the four sectors or a
subset of one, all six removal tests in (2) use this same procedure.

## A genuine all-deletions class

A bundle consists of two disjoint triangular prisms. Label their four
triangles $T_1,T_2,T_3,T_4$ with vertical matchings $T_1$ to $T_3$
and $T_2$ to $T_4$. Give each triangle two signed vertices $+,-$ and a tip.
The vertical matchings preserve labels and are bare. The bundle has
safe cap six, by the six disjoint bare edges and the choice of two
vertices on one triangle and the opposite tip on the other in each
prism. The latter choice can avoid any one specified tip.

Use the following good terminal colouring on a surviving bundle.
Colour the primary $+,-$ edges of $T_1,T_2$ red and those of
$T_3,T_4$ blue. Colour the two tip edges of each triangle oppositely
to its primary edge. Keep red on the block consisting of the first two
primary pairs with the last two tips. Keep blue on the complementary
block. Use primary pairs in order $T_1,T_3,T_2,T_4$ as the four old
slots. Replace the cross edges by the splice on these slots and retain
the two vertical tip edges separately. Endpoints of the latter are
isolated from all primary pairs after this replacement.

The primary part is exactly the new-vertex graph of (1) at $p=2$
on empty input, so has independence three. The two tip edges give
a further two. Take the old left and right signs as the four sectors.
The old graph has independence five. Removing either union of one
sign leaves primary independence at most two, since vertical edges
match the four remaining primary vertices. Thus (2) holds at
$C=6,p=1$. Each bundle takes **four** arbitrary deleted vertices as
one more row and column. Any partial last batch follows by restriction.
With the same cross edges and signs, retaining red in both blocks or
blue in both blocks gives independence at least seven after the full
batch. Indeed the four primary vertices that lost their two edges
can be taken together with one new endpoint of their type and one
endpoint of each tip edge. This distinguishes the specified choices
inside the construction. It does not rule out other colourings or
other rewiring.

Now take *any* connected K₄-free noncolourable $W$ of order $q$. Attach
$h$ disjoint bundles as follows. For each prism pick any core triangle
$abc$. Let $t$ be the tip of the prism's first triangle and $x,y$
the two signed vertices of its second. Attach $t$ to $a,b$, $x$ to
$b,c$ and $y$ to $a,c$. Thus **all** six crossing edges are marked.
The only mixed triangles are $tab,xbc,yac,xyc$. There is no K₄
across the cut since each attached vertex sees only two core vertices,
the attached vertices induce just one edge $xy$, and its ends have
just one common core neighbour. No formerly bare edge has become
marked in either part.

The result is connected, with $S(G)=S(W)+6h$. For the lower bound take
a maximum safe set of $W$ and in each prism take the three vertices
other than $t,x,y$. For the upper bound restrict any safe set to
the core and each prism. Every good core colouring, even on a vertex
subset, extends using the prescribed bundle colouring. Colour $ta,xc,ya$
red and $tb,xb,yc$ blue where present. This splits all four mixed
triangles regardless of their remaining edge. Hence every minimal
noncolourable witness lies in $W$, and every real paid series deletes
only core vertices. For any such series, retain either terminal side
on the surviving core, of independence at most $S(W)$, and discard
the crossing edges. With
$4h\ge d$ these comparisons restore every deletion at the exact
ambient cap. In particular $h=\lceil q/4\rceil$ works for every
route, and the witness floor permits $4h\ge q-Q+1$ when $Q$ is known.
The independence upper bound for the surviving core uses its actual
terminal colouring, without assuming a comparison theorem for $W$.

This is a sufficient class with deliberate separators. The construction
cannot prove that a minimal counterexample has these separators. In
fact the additive safe cap split is independently easy by smaller-cap
induction. The general test is (2) after the two-cut
contraction. In a counterexample at a first failing cap every admissible
cut of any actual terminal pair must either exceed the old cap or fail at least one
of the six inequalities. No universal choice of the cuts and sectors
has been proved.

## Checks

Run `python3 -B RamseyRelative/Traces/switch.py` from the repository
root. The standard-library script verifies the two prisms, their
attachments on every restriction of the core triangle, all three
stated colour choices and every partial batch. It tests 80
occupied-sector traces at one through five slots, 17,461 six-deficit
comparisons and 5,740 contractions against direct independence.
The contraction identity also holds before the triangle test. The
script tests this identity on arbitrary cross patterns generated by
the ordered rule. These are finite controls of the mathematical proofs.
