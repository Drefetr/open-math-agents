# Reusing the same three exterior selections at every active deletion

This is the additional test in [Three](Three.md) for $a=31$, $e=20$
and $D=20,21,22,23,24$ at threshold zero. All quantities in this note
belong to the 33-high host normalized in Three, before any reduction
that can promote a low. Write $j,r$ for the marked and bare counts into
the active set $A$, $h,b$ for total marked and bare degrees, $s$ for
marked degree into the inactive set $I$ and $q=h-j$. Write $O$ for
the exterior of $A$. In particular $e$ counts every internal marked
edge and may be larger than critical excess $E$.

## Counting selected incidences

Use the changed starter of Three and the covering extension through
three, here with only the following vertices postponed. Postpone all
highs having $q=s>0$. They have no marked high neighbours. Every other
high is ordinary. Each marked exterior edge at an ordinary high is
covered exactly once over the three selections, because the starter
covers these edges exactly once and the subsequent ordinary insertions
have coverage with zero surplus. For this assertion all highs of
exterior marked degree at least four were included at the start, as
permitted at threshold zero.

Let $t_i$ at an exterior vertex be its selected exterior degree in
selection $i$. The following rules describe the profiles used in
[Simultaneous.py](Simultaneous.py). The three counts can always be sorted
at a single vertex because the expression priced there is symmetric.

* At an ordinary high the sum of the three counts is $q$.
* When $I$ induces a triangle, the starter omits each of its chords
  in a different selection. A postponed high has $q=1$ or $2$.
  Choose nothing at one. At two choose just one spoke in the copy
  missing the chord, so the exterior triangle is covered in every
  selection. In either case just one spoke is omitted from the union
  of the selections. The three counts at the postponed high are
  $(0,0,q-1)$. At an inactive vertex the starter contributes a
  permutation of $(1,1,2)$ from its internal chords. Thus the three
  counts are positive with maximum at least two, and their sum is
  $q+2-w$, where $w$ counts the omitted spokes at that vertex.
* Otherwise the starter includes every marked edge internal to $I$
  in every selection. At a postponed high select nothing. All its
  exterior triangles already contain a selected chord. The three
  counts are zero and $q$ spokes are omitted. At an inactive vertex
  each count is at least $s$, and their sum is $q+2s-w$.

For each postponed high assign $w$ the negative of the number of its
omissions. Assign zero to the other highs and actives. Hence the signed
counts $w$ sum to zero. This family of three selections can be chosen
independently of the score using the extra postponed pages in Three.

## The two comparison rows

The $m\le4$ crossings have a bipartite conflict graph by
[CrossCoverage](../../../order67_lower33/CrossCoverage.md).
For every active deletion use a good colouring after deletion on
the surviving internal marked edges. For each of the three selections
make two comparisons with complementary internal colours, the same
selection of exterior marked edges in both, the opposite parts of the
crossing bipartition, and all bare edges in both. Every triangle
sees either one or two edges in each comparison. Thus every independent
set is safe in the 33-high host. This works even if a mixed triangle's
exterior chord has been omitted from all three selections.

For each selection separately we can therefore apply the singleton
argument of [Pair](Pair.md). Before deletion the counts of
double and single edges are $b,h$ on $A$ and $b+t_i,j$ on $O$.
The corresponding counts into $A$ are still $r,j$. At a vertex
with only double edges its neighbourhood is independent in the
positive-weight support. For two selected exterior spokes their chord
cannot be selected. Any old bare spoke already prevents a triangle.

The pure charge in Pair holds with **induced** excess $e=20$.
Indeed $18-(2b+h)\ge j-8$ on $A$. Under the singleton argument
each internal marked incidence at an active vertex in the common
neighbourhood goes to an active outsider. All
internal marked edges have weight one. Thus the compensation for
$r$ active neighbours is at least $e+8r$, even when the critical
union is a proper subgraph. Only vertices already pure before the
comparison get the additional reverse bare-contact payment in Layer.
The function effective cancels that additional payment for all new
double-only vertices. No pure charge is imposed for $r=0$.

For either the full or exterior-root sum, total its three coefficients
at each vertex and add $p w$ there. For each row and price $p$ the
whole sum is still nonnegative by cancellation. Take the maximum
coefficient over all permitted local triples before passing the column
to the integer verifier. The totals of different rows do not require
the maximizing profiles to agree. [Simultaneous.json](Simultaneous.json)
contains the integer multipliers. The calling checker in [Three.py](Three.py)
verifies the two cases and prints the corrected numerators.
