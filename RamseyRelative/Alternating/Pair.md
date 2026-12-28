# The exact problem with all old edges off the root fixed

Adopt the notation of [Split](Split.md). Fix a sign and put
$K=H-v$, $D=\{p\}\cup R\cup B$, $E=A_p$. For $U\subseteq D$ write
$A(U)=\bigcup_{w\in U} A_w$. For $j\ge0$ let
$$
 \mathcal I_j(U)=\{I\subseteq P: I\text{ independent in }J,\quad
             |I|=b-j,\quad I\cap A(U)=\varnothing\}.
$$
Use the same $D,P$ and host labels on both signs. The families and
row maps are sign-specific. In particular a test on one sign cannot
use an avoidance condition from the other.

## Exact test

Call an independent set in $K$ a star if it hits every independent
$C$-set there. Write a possible star as $D_0\cup L$, with $D_0$
independent in $H[D]$, $L$ independent in $J$ and $L\cap A(D_0)$
empty. For each row below and each listed $U$ missing $D_0$,
require that $L$ hit every member of the indicated family.

| Independent boundary part $U$ of a $C$-set | Family |
| --- | --- |
| A missing cross pair $\{a,c\}$ | $\mathcal I_1(U)$ |
| $\{p\}$ | $\mathcal I_0(U)$ |
| $\{p,w\}$ for any $w\in W$ | $\mathcal I_1(U)$ |
| $\{p,w,z\}$ with $w,z$ distinct and nonadjacent in $H[W]$ | $\mathcal I_2(U)$ |

These are necessary and sufficient. Off $p$, a cap set must meet both
shores by the safe insertion of $v$. It uses at most two vertices of
$W$ by the retained matching. With $p$ present there may be zero,
one or two. After fixing $U$ the indicated size and avoidance are
exactly what remains.

Two stars $S_1,S_2$ suffice for a replacement by two adjacent
vertices if and only if $S_1\cap S_2$ is empty. For two nonadjacent
vertices the exact additional test is instead that for every
independent $U\subseteq D$ missing $S_1\cup S_2$, their exterior
union hits $\mathcal I_{|U|}(U)$. Repetition of stars is allowed.
Indeed an independent set using only one new vertex must miss
its star. One using both must miss the union and can use at most
$b-1$ old vertices. The new vertices have no triangle exactly
when the two stars are independent and, in the adjacent case,
disjoint. This also proves necessity for completely arbitrary
new neighbourhoods. The union test uses at worst $j=3$.

## Reduction by the location of the bare neighbour

Both $\{p\}\cup R$ and $\{p\}\cup B$ are stars by the first row.
Consequently if there is **any** star omitting $p$ and missing
one shore, the two adjacent vertices suffice. Pair it with the
star through $p$ and that shore. For example a candidate
$B\cup L$ needs only the last three rows with $U\setminus\{p\}
\subseteq R$. This gives an exact search over independent subsets
of $P\setminus A(B)$, with no exclusion of neighbours of $p$.

In a failure of adjacent replacement all stars omitting $p$ must
therefore contain a missing cross pair. They contain exactly that
pair within $W$. For one such pair $a,c$ let $a',c'$ be its
complement. The test for $\{a,c\}\cup L$ reduces to hitting
$$
 \mathcal I_1(\{a',c'\}),\quad
 \mathcal I_0(\{p\}),\quad
 \mathcal I_1(\{p,a'\}),\quad
 \mathcal I_1(\{p,c'\}),\quad
 \mathcal I_2(\{p,a',c'\}).
$$
Here $L$ must be independent and avoid $A_a\cup A_c$.
For the opposite pair the roles interchange. Disjoint solutions
give an adjacent replacement. If they overlap but their union
hits every exterior maximum and every near set missing $E$, the
nonadjacent replacement works. These last two checks are exact
for this pair of boundary choices because only $\varnothing$
and $\{p\}$ remain available in $D$.

At the other extreme, if every star contains $p$ and $E$ contains
an independent $b$-set, **all** fixed-$K$ replacements fail.
The stars meet each other at $p$, and their union misses that
$b$-set. [Example](Example.md) realises this on one sign. The
other sign admits a repair.

## The top two exterior lists can miss a decisive constraint

Even for adjacent vertices one cannot evaluate every prescribed
choice from the two labelled lists and boundary rows alone.
Take the 14-vertex graph in [Example](Example.md), keeping only
the switches $a_{01},a_{10}$ and either including or omitting
the edge between them. The two resulting 12-vertex hosts still
have safe cap five, witnessed by $v,U$ with $U$ the four guards.
Their bare edges remain bare, and all root triangles are unchanged.

On each sign the boundary and all exterior rows are identical in
the two inputs. So are the full exterior lists at sizes four and
three. The two switches together see all guards, so no independent
triple can contain both even before inserting the edge.

Consider the two disjoint stars proposed with neighbourhoods
$\{p\}\cup R$ and $B$. The only possible independent five-set
missing $B$ is
$$
                \{p,r_0,r_1,a_{01},a_{10}\}.
$$
It must contain $p$, hence has no guards, and these are all the
remaining available vertices. It exists exactly when the diagonal
is absent. Thus the answer for these neighbourhoods differs on
**both signs** and the difference first appears at $j=2$.
Both hosts admit a different choice, $\{p\}\cup B$ and $R$,
since each remaining switch sees a different vertex of $B$.

This separates the trace data needed for a prescribed pair.
It does not show that deciding existence over all pairs needs
the same depth. Retaining the entire exterior graph of course
allows recomputing the lower lists. [example.py](example.py)
checks the two labelled lists, rows, missed set and alternative.
