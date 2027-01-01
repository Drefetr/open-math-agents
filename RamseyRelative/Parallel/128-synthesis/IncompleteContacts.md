# Returning labels through incomplete exterior contacts

A single surviving selection can block **every** label and still
pay for almost all of them. We omit a few points from the selection
when comparing with the input. No corresponding deletion is made
from the graph. This lets us skip the contacts which would create
triangles in [PairElimination](PairElimination.md).

Theorem 2 below keeps the entire depth of a triangle-free template
despite missing contacts at every vertex. Section 4 gives an actual
opening where **even one complete pair** costs too much at the
whole packet's price and a template with holes pays. The surviving
selection that blocks all labels is present in this very output.

## 1. A matching on each selection

Take a cleared four-clique-free graph $H$ of order $n-k$ with
independent labels $I$. As in [PacketBlocks](PacketBlocks.md),
suppose
$$
       |S-I|+\sum_{i\in S\cap I} w_i\le C-a
       \qquad(S\text{ intrinsically safe in }H)
$$
with positive integer weights and $a\ge0$. Safety excludes
triangles and bare edges. Put $m=|I|$, $B=\sum_i w_i$,
$U=V(H)-I$. For each label use a row in $U$ containing its bare
neighbours and meeting every edge in its link. Full neighbourhoods
always work. Write $L(T)$ for the labels whose rows meet $T$.

Keep $H[U]$, allow a common vertex deletion $Z\subseteq U$ and
add any edges that are bare in the final graph $J$. This preserves
four-clique exclusion and every safe selection $S$ of $J$ is safe
in $H$ (no old bare edge can acquire a tip). Match points of $S$
to incident labels, with capacity one per point and $w_i$ per label.
Then
$$
 \nu(S)=\min_{T\subseteq S}
       \left(|S-T|+\sum_{i\in L(T)}w_i\right),\qquad
 |S|\le C-a-B+\nu(S).                                           \tag{1}
$$
Indeed clone label $i$ into $w_i$ slots and apply bipartite
matching-cover duality. The uncovered points on the point side
of a cover prescribe $T$, forcing all their neighbouring slots
into the cover. Conversely each displayed choice is a cover.
Now $T\cup(I-L(T))$ is safe in $H$ simultaneously, proving (1).
The minimum is exact for this row rule. It need not be the actual
cost if a row overestimates the forbidden sets.

Thus it suffices to obstruct **matched** supports of size $s+1$,
not every contact between rows. If all safe selections have
$\nu(S)\le s$, the drop is $D=a+B-s$. For $1\le D\le C$ the test is
$$
                   k+m+|Z|<\Delta_D(C),                          \tag{2}
$$
where $M(c)$ is maximum triangle-free order at independence at
most $c$, $M(0)=0$ and $\Delta_D(C)=M(C)-M(C-D)$. At the least
failing cap with $n>M(C)$ smaller-cap comparison even requires
$k+m+|Z|\ge\Delta_D(C)+n-M(C)$. In particular one extra unit of
slack in (2) is available there.

## 2. Keeping the full template depth

Partition the surviving row union into cells $A_i$, $1\le i\le h$
(indices now refer to cells). Let $b_i$ upper-bound the matching
size from cell $i$ alone, for example by the total weight of its
incident labels. Cells can share labels. Choose a triangle-free
graph $Q$ on the cells. On each template edge $ij$ specify pairs
across $A_i,A_j$ that are to be bare in $J$, adding the missing
edges and checking bareness together. There is no completeness
condition.

For each direction $i\leftarrow j$ on a template edge define
$p_{ij}$ as the maximum over $y\in A_j$ of the matching size from
the points of $A_i$ **without a specified pair to $y$**. An empty
maximum is zero. For positive $b_i$, either hypothesis suffices.

* $Q$ has a proper $c$-colouring and $c p_{ij}\le b_i$ in every
  direction.
* $(1+\deg_Q i)p_{ij}\le b_i$ in every direction.

Zero-capacity cells can be dropped. Under either hypothesis
$$
           \boxed{\quad \nu(S)\le\alpha_b(Q)
              :=\max_{R\text{ independent in }Q}\sum_{i\in R} b_i .\quad}    \tag{3}
$$
This is the same guarantee as complete contacts.

**Proof.** Take a maximum matching for $S$. Mark the cells with
matched points. An isolated marked cell in the induced marked
graph contributes at most $b_i$. Every other marked cell has a
marked neighbour $j$. Fix one matched $y$ in that neighbour.
All matched points in $A_i$ avoid its specified pairs by safety,
so their count is at most $p_{ij}$. Take all isolated marked
cells and, among the others, a uniformly random colour class.
Under the second hypothesis instead take local minima of a random
ordering among the nonisolated marked cells. Each such cell is
included with probability at least $1/(1+\deg_Q i)$ in this case.
Either independent set has expected weight at least the matching
size. This proves (3). More generally one may use any distribution
on independent sets of the nonisolated marked graph with inclusion
probabilities at least $\min_{j\text{ marked},\,j\sim i}p_{ij}/b_i$.

## 3. An existence test using only the original common neighbours

Suppose the surviving row union is independent in $H$. For a
template edge specify **all** pairs with no common neighbour in
$H[U-Z]$. Every specified edge is bare after simultaneous insertion.
One new edge in a triangle would have had an old common neighbour,
two would require an old edge inside the union, and three would
project to a triangle in $Q$. This argument allows arbitrary
contacts from the union to the rest of the graph.

In particular take $h=M(t)$ cells with a common bound $b$.
For every two distinct cells require that at each point in one,
the points in the other sharing an exterior neighbour with it
have matching size at most $b/(t+1)$. Now take **any** Ramsey
extremizer on the cells. Its maximum degree is at most $t$ since
neighbourhoods are independent. Thus $s=bt$ works. When
$B=bh$ this recovers a fraction $1-t/M(t)$ of the label weight.
This tends to one by [triangle-free Ramsey growth](https://arxiv.org/abs/1302.6279).
The test bounds a local matching, even when the omitted pairs
themselves have a perfect matching across every pair of cells.

One may also tolerate exceptions. Draw a graph $E$ on cells
where the condition failed in either direction. Delete those
edges from the chosen template. If $E$ is $f$-colourable,
every independent set in the remaining template splits into at
most $f$ independent sets of the original one. Thus $s=bft$
works. For example this still recovers $1-o(1)$ of $bh$ whenever
$f=o(h/t)$. The price is for one graph, independent of which
selection ultimately attains its safe rank.

### Arbitrary row unions via one random greedy run

Here is an alternative to independence of the row union. Keep
the cells and any triangle-free $Q$. Put $R=H[U-Z]$. Across
template edges take any list of candidate **nonedges** of $R$
having no common neighbour in $R$. Make a conflict graph on the
candidates, joining two with a common end when their other ends
are adjacent in $R$. Write $L$ for its maximum degree (zero for
an empty list). This is at most twice the maximum degree on the
row union, and only relevant neighbours count. Any independent
sublist can be installed together as bare edges. The old common
neighbour test, conflict graph and template respectively exclude
triangles with one, two and three new edges.

Choose an integer $z\ge1$. For each $ij\in Q$ consider all pairs
of $z$-subsets in $A_i,A_j$ which together can be matched to
label slots. Omit a rectangle if an old bare edge crosses it in
$R$, as that edge will stay bare. Let $N$ count the remaining
rectangles. If $N>0$ suppose each contains at least
$$
                       2(L+1)\log(2N)                              \tag{4}
$$
candidate edges. Then a single installation works with
$$
           s=\sum_i e_i+\alpha_{b-e}(Q),\qquad
                  e_i=\min(b_i,z-1).                              \tag{5}
$$
Indeed the following lemma gives an independent sublist hitting
every rectangle. For any safe selection and any matching, the
cells contributing at least $z$ form an independent set of $Q$.
This proves (5), including $N=0$.

**Greedy lemma.** In a graph of maximum degree at most $L$,
repeatedly take a uniform remaining vertex and remove its closed
neighbourhood. The probability the chosen set misses a given
$k$-set $P$ is at most $\exp(-\lambda k)$ with
$\lambda=1/(2(L+1))$. Induct on the graph order. A first choice
in $P$ ends the miss event. For other choices $x$, put
$r_x=|N(x)\cap P|$. The induction bound after that choice is
$\exp(-\lambda k)\exp(\lambda r_x)$. Since $\lambda r_x\le1/2$,
$$
      \sum_{x\notin P}(\exp(\lambda r_x)-1)
             \le 2\lambda\sum_{x\notin P}r_x\le 2\lambda Lk\le k .
$$
Averaging gives the claim, with the empty graph immediate.
Apply the lemma to the candidate graph and union bound over $N$
rectangles. The chance of any miss is at most $1/2$.

For example with $h=M(t)$ cells of size at most $r$, $B=bh$,
common bound $b$, and at least $\eta z^2$ candidates per remaining
rectangle, it suffices that
$$
       \eta z\ge 4(L+1)\big(\log(2h)/z+\log(er/z)\big)
$$
for $1\le z\le r$, by $N\le h^2(er/z)^{2z}$.
The loss in label weight is at most $bt+h(z-1)$, hence $o(B)$
if $t\to\infty$ and $z=o(b)$. This also gives a structural
alternative when (2) would pay at (5). Every such candidate
system must have a jointly matchable rectangle with no old bare
edge across it and fewer candidates than (4). For the full list,
each missing candidate there is an old supported edge or has an
actual common neighbour in $R$.

## 4. Dispersed triangle obstructions at a fixed opening

Let $h=M(t)$, with $t$ sufficiently large. Choose an integer
$p\ge1$ and $b\ge(t+1)p$. Use $m=bh$ unit labels, $b$ per cell.
Take $r>b$ divisible by $p$. Make the following bipartite graph.

* In each cell put $r$ contact points, all adjacent to its $b$
  labels and its $r-b$ other private points. There are no other
  edges at the labels or private points.
* Divide the $r$ contact positions into blocks of size $p$ in the
  same way in all cells. For each block add $p$ tips, each joined
  to every contact in that block across **all** cells. Give each
  tip one private leaf.

The rank is $(h+1)r$. Each cell contributes at most $r$, each
tip-leaf pair at most one, and all contacts and leaves attain
equality. All labels together also occur in a maximum with the
other private points and leaves. Hence positive additive credits
are unavailable at the tight cap.

Use the contacts as cells. Two contacts in different cells have
a common neighbour precisely in the same block. Section 3 applies
with $p_{ij}=p$. The completed output on this part has rank exactly
$$
                     (h+1)r-b(h-t).
$$
For equality take all leaves, all contacts in $t$ independent cells
of the template and the $r-b$ private points in every other cell.
A maximum independent set of the template has size $t$ by strict
growth of $M$. Yet taking the contacts of **one block in every
cell** is safe and blocks every label, defeating any requirement
to return a positive number without omissions on every selection.

For contrast, every complete virtual pair of labels in the same
cell makes all $r$ contacts impossible. Across two cells the full
pins create $r$ vertex-disjoint triangles by pairing corresponding
positions and assigning a different tip per position. The two tip
edges are originally bare in the exterior. Even just this one
complete rectangle requires at least $r$ vertex deletions under
the fixed-edge rule of PairElimination. All label rows are forced
since the input is triangle-free. Even returning one fixed label
by deleting its row costs $r$.

### Pricing the opening

Fix the parameters through $b$ and let $C$ grow. Write
$u=\lfloor m/2\rfloor$, $k=\Delta_{1+u}(C)$.
Choose $C$ along a sequence with $\Delta_{1+m}(C)=o(C)$,
possible by summing the jumps on $[N,2N]$ as in
[PairElimination §3](PairElimination.md). Choose $r$ a multiple
of $p$ larger than $\Delta_{1+m}(C)+mM(m)+b$ but still $o(C)$.
Adjoin a disjoint $K_{k,k-1}$ and a triangle-free extremizer at
the remaining cap $C-k-(h+1)r$. The input has rank $C$.
Open one seed on the larger shore of $K_{k,k-1}$ by deleting it
and all its neighbours. This is an actual clearing at $a=1$ of
loss $k$ with the indicated tight labels.

Here even the price at depth $1+m$ cannot cover $r$. Recovery
of only $u$ ranks beyond the seed cannot give strict funding
at loss $k$ alone. In contrast the incomplete construction gives
$$
 D=1+b(h-t),\qquad
 \Delta_D(C)-k\ge M(b(h-t)-u)>m
$$
for sufficiently large $t$, by disjoint union, $t=o(h)$ and
$M(j)/j\to\infty$. Thus (2) holds with $Z=\varnothing$.

At this same opening the separated [PacketBlocks](PacketBlocks.md)
test also loses for sufficiently large $b$ depending on $h$.
A group using two labels of one cell needs $r$ deletions,
more than all possible gains. Otherwise each group has size
at most $h$, so total group gain is at most $mM(h)$, whereas
$k-\Delta_1(C)\ge M(u)>mM(h)$ for $b$ sufficiently large.
This is a comparison at the given opening and credits only.
The inputs are triangle-free and below first-failure order.
Other reductions, including other seeds, are not excluded.

## Remaining question

The construction spends no deletion on dispersed common tips
within its matching allowance. We lack a theorem finding cells
and a sufficiently good template at Ramsey order. In particular
many different cells can have large matching obstructions at
a single contact, and the greedy alternative needs enough
admissible contacts across every relevant rectangle.

[Regression checks](incomplete_contacts.py) test the matching
formula, both weighting bounds, and the physical family separately
from the asymptotic pricing argument.
