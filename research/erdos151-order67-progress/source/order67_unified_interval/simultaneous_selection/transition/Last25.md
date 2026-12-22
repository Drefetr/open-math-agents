# Active order 25 at original H = 33, excess 16 and large debt

Use the assumptions and notation of [Early25](Early25.md), in particular
colourability after deleting any active vertex.
For $D\ge26$ use [Incidence25](Incidence25.md). The remaining large
debts are $D=24,25$. Retain the base incidence, pure, mixed and high
root rows of [Sixteen](Sixteen.md), with the ordinary weighted
deletion inequality. Maximising $100W$ gives $W<1356,1352$ respectively.
Thus $W\le U$ with $U=1354,1350$ by parity.

## The boundary at D = 25

Let $P$ count the active vertices of bare degree five, and denote this
set by $R_5$. Here $0\le P\le20$ since the shortfall is at most five
per other vertex. Write $L$ for the omission score of
[Boundary](../../../order67_lower33/Boundary.md), i.e. the bonus
left side of [Order24](Order24.md). Both weak and bonus have lower
bound 684 since $2(D-25)<16$. If $P>0$ then $L\ge760+B(x)$ for
every $x\in R_5$, where
$$
 B(x)=\sum_{xy\text{ bare}}(F(U_y-2)-F(U_y)-76),\quad
 U_y=\begin{cases}2b_y&h_y=0,\\13+b_y&h_y>0.\end{cases}
$$
All summands are nonnegative. The row lb1 holds also when $P=0$,
$$
81(L-684)\ge\lfloor76\cdot81/21\rfloor P+3\sum_{x\in R_5}B(x).
$$
Indeed for positive $P$ use $P\le21$ and average the bounds over
$R_5$.

Use [BipWidth](../../../order67_lower33/BipWidth.md) at each $x\in R_5$.
The row bip sums the resulting comparisons using $W\le U$:
$$
 P(U-1002)+\sum_{h_y>0}(2r_y+a_y)(13-d_y)
 \ge \sum_{x\in R_5}\Big(2\sum_{xy\text{ bare}}U_y+
                          \sum_{xy\text{ marked}}U_y\Big).
$$
The added term covers all overcharges from replacing $w_y$ by $U_y$,
since $R_5\subseteq A$. No crossing extension is used for $D=25$.

## The boundary at D = 24 and up to eight crossings

Now $P\ge1$, so weak and bonus use 760. Keep also the previous
inequalities lb1 and bip. We can delete any $x\in R_5$. The inherited
marked graph then has a good colouring, and all marked crossings remain.
There are at most eight of these. Use the ordinary three exterior
selections of [Triple](../upper/Triple.md) with a surcharge of 174.
The only new input is the following extension through eight crossings.

Fix an exterior selection. In both comparisons keep that selection,
and use complementary active bits. In the notation of
[CrossCoverage](../../../order67_lower33/CrossCoverage.md), form the
triangle-free conflict graph on the $m\le8$ crossings. Chord type A
means an active chord, and O means an exterior chord. We claim the
crossings can be assigned bits in the two comparisons at cost at most
$m+1$ copies, every triangle having one or two selected edges. The
active bits may be taken from a good colouring of the surviving
marked graph and its complement.

* If all chords are active, retain also the crossing bits of that
  colouring and its complement. Changed exterior bits affect no
  crossing triangle. This costs $m$ copies.
* Otherwise enumerate conflict graphs and possible types as in
  CrossCoverage, increasing the maximum order by one. For bipartite
  O conflicts the finite test still finds a crossing vector proper
  on these conflicts satisfying all the prescribed A chord bits.
  Its complement works in the other comparison.
* For nonbipartite O conflicts let $C(c)$ be the minimum number of
  chosen crossings when the vector of chord bits is $c$. For each
  vector independently, search all subsets of crossings, requiring a
  sum of one or two on every conflict and chord. The test verifies
  $C(c)+C(c\mathbin{\mathrm{xor}} A)\le m+1$ for every vector, where
  $A$ denotes the mask of active chords. It even permits repeated
  chords to receive unrelated bits.

[CrossEight.cpp](CrossEight.cpp) uses the same necessary conditions
and graph generator as CrossCoverage. Isolates can be complemented
freely. At order eight it checks 303 graphs without isolates,
6,506 nontrivial type assignments with an exterior chord and 145,635
chord-bit tests. No assertion about keeping these assignments after
a further vertex deletion is needed.

Thus the penalty is at most $58$ per pair and $174$ for the triple.
The deletion cost in the cut column is $3\cdot546$. No rank or
starter improvements are needed here. The comparison used for the
legacy score can be chosen independently.

## Exact replay

Run `python3 -B Last25.py` with g++ available and assertions enabled.
The price files named Last24 and Last25 correspond to $D=24,25$,
both at active order 25. These are the corrected upper numerators,
scale $10^8$.

| Check | Corrected upper numerator |
|---|---:|
| LastWidth at 1356 | −14,399,261,527 |
| LastWidth at 1352 | −14,035,605,025 |
| Last24 | −61,540,679,262 |
| Last25 | −160,077,238,247 |

Together with [Sixteen](Sixteen.md), [Incidence25](Incidence25.md),
[Early25](Early25.md) and [Order25](Order25.md), this leaves only
$e=14$, $14\le D\le26$ at original $H=33$ and active order 25.
