# When a star avoiding the bare neighbour uses a missing pair

Use the notation of the [exact pair test](../Alternating/Pair.md).
On one sign let $K=H-v$, $C=b+1$, $P=V(K)\setminus(W\cup\{p\})$,
$J=H[P]$, $A_w=N_H(w)\cap P$ and $E=A_p$.
Write the two shores as $a,a'$ and $c,c'$ with $ac,a'c'$ missing
and $ac',a'c$ retained in $H$. Suppose
$$
                      S=\{a,c\}\cup L
$$
is independent and hits all independent $C$-sets of $K$, where
$L\subseteq P$. In particular $L$ misses $A_a\cup A_c$.
The first two sections keep every edge off $v$ fixed. They concern
a star that exists on at least one sign.

## 1. Replacing one endpoint by a row

Call an independent $C$-set meeting $S$ exactly at $a$ private
at $a$. It has one of the forms

* $\{p,a\}\cup I$, where $|I|=C-2$,
* $\{p,a,a'\}\cup I$, where $|I|=C-3$.

Here $I\subseteq P\setminus(E\cup L)$ is independent and avoids
the rows of the displayed link vertices. Indeed without $p$ it
would need the missing pair $a,c$, and $c'$ is adjacent to $a$.
Call the second form lower and the first upper. Interchanging $a,c$
gives the other private sets.

For **any** independent $X\subseteq P\setminus(A_c\cup N_J(L))$
meeting the exterior parts of all private sets at $a$, use the
adjacent repair with neighbourhoods
$$
                   \{c\}\cup L\cup X,\qquad \{p,a,a'\}.
$$
The first is independent and the only possible loss from $S$
is covered by $X$. The second is a disjoint star. Empty private
families are allowed. The following two explicit choices expose
different obstructions.

1. Use $X=A_{a'}\setminus N_J(L)$. It misses $A_c$ by the retained
   edge $ca'$. Every upper private trace meets $A_{a'}$ by the
   same-shore test. Thus failure requires either a lower private
   trace, or an upper one whose **every** $A_{a'}$ contact has
   a neighbour in $L$.
2. Use $X=A_{c'}\setminus(A_c\cup N_J(L))$. Every upper private
   trace meets $A_{c'}$, since otherwise $\{p,c'\}\cup I$
   misses $S$. For a lower private trace missing $A_{c'}$ we have
   the extra requirement
   $$
                  I\cap\bar A_a\cap\bar A_{c'}\ne\varnothing,
   $$
   where the bars use the **other** sign. Indeed adding $c'$ to
   the private set would exceed the safe cap. The added edges
   contain no bare edge. The only new edge of $H$ inside the set
   is $ac'$, so a triangle is required through this edge with
   both other edges in the opposite colour. The common vertex
   cannot be $p$ or $a'$. Thus failure of this choice requires
   either this lower trace, or a private trace having contacts
   in $A_{c'}$ but all of them in $A_c\cup N_J(L)$.

Use both tests also with the shores reversed. In particular,
if $L=\varnothing$, adjacent failure needs a private witness of
size $C-3$ in the exterior on **each** shore. At each end it also
needs either a shared contact within the opposite shore or a
shared contact in the opposite signing across the retained edge.
For example, if every exterior contact with the link is bare and
one shore has disjoint exterior rows, $\{a,c\}$ being a star
already guarantees adjacent repair, at arbitrary cap.

## 2. Matching private sets against each other

Suppose the repair has not succeeded. Choose any two private sets
$M_a,M_c$ at the indicated endpoints. Put
$$
  F_0=M_a\cap M_c,\qquad U=M_a\setminus F_0,\qquad
  V=M_c\setminus F_0,\qquad |U|=|V|=m .
$$
We have $p\in F_0$, $a\in U$, $c\in V$. All of the following
matching requirements are necessary.

* The bipartite graph of side edges between $U$ and $V$ has a
  perfect matching. In fact, for $X\subseteq U$ exchanging
  $N_V(X)$ out of $M_c$ for $X$ preserves independence, so the
  cap gives Hall's inequalities.
* Between $U-\{a\}$ and $V-\{c\}$ the same side graph has a
  perfect matching as well. Otherwise an independent set larger
  than $m-1$ in those two parts would extend by $F_0$ to a set
  of size at least $C$ avoiding $S$. Equivalently apply the same
  exchange to $M_c-\{c\}$ and use the star.
* Choose the pair with **minimum** $m$. Then for nonempty
  $X\subseteq U-\{a\}$ one has
  $|N_V(X)|\ge|X|+1$ in the full side graph. Equality in the
  original Hall inequality would give a new independent $C$-set.
  It misses $S$ if $c$ was removed and otherwise is private at
  $c$ with more points of $M_a$. The argument is symmetric.
  Thus every vertex other than $a,c$ has at least two neighbours
  across. There can be no component without $a,c$ by strict
  expansion and the full matching. The endpoints must be together
  by the two matchings. If the difference graph is a forest, it
  is therefore a single odd path with ends $a,c$.

### A matching using only necessary host conflicts

The full matching can be required in another graph in place of the
side graph. In $G[F_0\cup U\cup V]$ retain all bare edges and,
for each triangle, choose **one** edge across $U,V$.
Such an edge exists since $M_a,M_c$ are safe. Every independent
selection in this bipartite graph, together with $F_0$, is safe.
The same cap argument gives a full matching for **every** choice.
Combine it with the second, smaller matching in the side graph.
Their union, counting double edges twice, contains an alternating
path from $a$ to $c$.

In particular choose a side edge from every triangle, with the
following exception. Avoid choosing either retained link edge
$ac',a'c$ whenever another cross edge is available, even if that
edge is in the other sign. This never selects $ac$. Indeed, for
a triangle through $ac$ there is a side edge, and it cannot be
a retained link edge since there is no triangle within $W$.
For a triangle through $ac'$ the only way to force the choice
$ac'$ is a third vertex in $F_0$. It must then be an exterior
point in $\bar A_a\cap\bar A_{c'}$. The same holds at $a'c$.

Consequently the alternating path has odd length at least three.
The first step at $a$ goes to an exterior vertex of
$M_c\setminus M_a$ **unless both** of these conditions hold.

* $M_c$ uses $c'$ and hence has exterior size $C-3$.
* $F_0\cap\bar A_a\cap\bar A_{c'}$ is nonempty.

At $c$ the symmetric condition uses $a'$ and
$\bar A_{a'}\cap\bar A_c$. These requirements concern the
**common part of the two particular witnesses**. In an exterior
with only bare edges to $W$ one can omit both retained link edges
from the full matching and use only side edges throughout. If
both witnesses are upper, the entire interior of the path lies
in $P$.

## 3. Converting a mixed star into an exterior star on the other sign

Here the retained link edge on the other sign is $ac$, so retaining
both endpoints in a star is impossible. Instead put $L^\circ=L\setminus E$.
Use bars for data on the other sign, including the trace families
from [Pair](../Alternating/Pair.md). Assume $L^\circ$ is independent
in $\bar J$ and hits each set in
$$
   \bar{\mathcal I}_0(\{p\}),\qquad
   \bar{\mathcal I}_1(\{p,a'\}),\qquad
   \bar{\mathcal I}_1(\{p,c'\}).
$$
The three hitting conditions hold if each displayed family is
contained in its original-sign counterpart. The original traces
all avoid $E$ and must meet $L$ by the star. In particular all
assumptions hold when all edges from the boundary to $P$ and
within $P$ are bare.

**Every opposite-sign independent $C$-set in $\bar K$ missing
$L^\circ$ contains exactly one of $a,c$.** Indeed it cannot take
both. If it takes neither it can use at most one of $a',c'$,
which are adjacent too. Thus it must take $p$, and its trace
belongs to one of the three displayed families.

Put $B_w=\bar A_w\setminus N_{\bar J}(L^\circ)$ for $w=a,c$.
Record the following demands, indexed by the endpoint present.
$$
 D_a(M)=M\cap B_c\quad(a\in M),\qquad
 D_c(M)=M\cap B_a\quad(c\in M),
$$
over just the $C$-sets $M$ missing $L^\circ$.
For each demand choose a point, with **no edge of $\bar J$
between points chosen for the two lists**. Such a selection gives
an adjacent repair on the other sign. Use $L^\circ$ together
with all chosen points as one star, and $p$ together with either
shore as the other. Each list lies in a single independent row,
so these are disjoint independent sets. The demands guarantee
the first is a star. Conversely the test is exact for enlarging
$L^\circ$ by points of $B_a\cup B_c$ alone, since $M$ cannot
use any point in the row of its own endpoint.

The criterion yields further necessary conditions for failure.
An empty $D_a(M)$ requires either that all contacts in $\bar A_c$
touch $L^\circ$ in $\bar J$, or, if there are no such contacts,
that $M$ meet $A_a\cap A_c$. This follows by trying to add $c$
to $M$ safely, exactly as in §1. The same holds with $a,c$
reversed. If all demands are nonempty, then failure requires some
$D_a(M)$ **every point of which** has a neighbour in the union
of the $D_c$ demands, and symmetrically. Otherwise select one
unconflicted point in each demand on one list, leaving every
option on the other list available.

For the two [mixed examples](MixedExample.md), the original
blue side has no fixed repair. Here are all distinct demands
after passing to red. The last column gives the first star.

| $C$ | $(a,c)$ | $L^\circ$ | $D_a$ | $D_c$ | Red exterior star |
| --- | --- | --- | --- | --- | --- |
| 7 | $(0,3)$ | $4,10$ | $9,13$ | $5$ | $4,5,9,10$ |
| 8 | $(1,2)$ | $6,13,14$ | $11$ | $9,12$ | $6,9,11,13,14$ |

In each case there is only one distinct demand per list. At cap
seven trimming the guards matters. Keeping all of $L$ leaves no
compatible point of either row for the two displayed demands.

## 4. A separate repair if boundary changes are allowed

Consider the opposite missing pair $a',c'$. Let $L_0$ consist of
those points of $L$ with no $J$-neighbour in $A_{a'}$, or with
no $J$-neighbour in $A_{c'}$. If $L_0$ hits every independent
$(b-1)$-set in $J$ missing both these rows, assign each point of
$L_0$ to one compatible row and add it there. These rows remain
independent since $L$ is independent. They still miss the
respective retained partners' rows since $L$ misses $A_a,A_c$.
All original row hitting tests persist. The first construction
of [Split §1](../Alternating/Split.md), now using the augmented
rows at $a',c'$, gives order $N+1$ and cap $C$.

Thus failure of this separate construction requires an opposite
near trace whose intersection with $L$ is nonempty by the star
property, and **each** such point lies outside all four link
rows and has a neighbour in each of the two companion rows.
The two neighbours may coincide. No general existence of the
two new neighbourhoods follows from a mixed star alone here.

## 5. Controls

Run `python3 -B RamseyRelative/Blockage/mixed.py` from the repository
root. [The script](mixed.py) takes the one-sign example from
[Example](../Alternating/Example.md), first unchanged, then with a
fresh common neighbour at each blue link edge and the four new
edges coloured red. It retains the boundary and any subset of the
eight original exterior vertices, keeping the two fresh vertices
when present. All retained link edges still lie in triangles at
$v$ and all other retained marked edges still lie in their original
triangles. For each restriction the script recomputes the safe cap,
then enumerates all mixed stars on both signs. It directly checks
the stars produced by both row tests in both orientations and
the Hall inequalities, including all choices of one cross edge
per triangle in a private pair.

| Fresh vertices | Mixed stars | Successful oriented row tests | Private pairs | Closest pairs |
| --- | ---: | ---: | ---: | ---: |
| 0 | 3,328 | 12,104 | 144 | 36 |
| 2 | 12,156 | 47,770 | 147 | 39 |

Counts include ties and repetitions across inputs. The script also
recomputes the two demand lists in §3 and checks the disjoint
opposite-sign stars directly. These controls verify the local
implications, without assuming that a mixed star always pays for
a repair.
