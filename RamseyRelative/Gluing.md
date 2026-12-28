# Restoring vertices by adding edges between neighbourhoods

Here $M(c)=M_3(c)$, with $M(0)=0$. All graphs are finite and simple.
The target is existence of **some** triangle-free comparison of the same
order. Every construction below is on actual graphs. No assertion about
the realisability of a priced histogram is needed.

## 1. A simultaneous extension lemma

Let $H$ be triangle-free on $F$ with $\alpha(H)\le C$. Choose $d$
disjoint pairs of distinct vertices $(x_i,y_i)$ in $F$. Call these
vertices anchors. Form $K$ on $F\sqcup\{z_1,\ldots,z_d\}$ by the
following operations, using the **original** neighbourhoods throughout.

1. Keep $H$. For each $i$, add every edge from $N_H(x_i)$ to $N_H(y_i)$.
   A loop makes the choice invalid.
2. Join $z_i$ to $x_i,y_i$ and to no other old vertices.
3. Join $z_i,z_j$ for $i\ne j$ if an old edge of $H$ runs between their
   pairs.

**If the resulting graph is simple and triangle-free, it is a comparison
on $|F|+d$ vertices with independence at most $C$.** Testing the
hypothesis needs just the constructed adjacency relation. No enumeration
of independent sets is required.

To prove this, write any independent set of $K$ as $S$ on the old
vertices and $Z$ on the new ones. For each $z_i\in Z$ both anchors
are outside $S$. At least one has no old neighbour in $S$, since
otherwise the two neighbours would be joined by step 1. Replace $z_i$
by such an anchor. All replacements are distinct, avoid $S$, and
are mutually nonadjacent in $H$ by step 3. This gives an independent
set **in $H$** of size $|S|+|Z|$. It need not be independent in $K$.
In particular the argument does not transfer safety across a rewiring.

For one pair the hypothesis has a simple exact test. The two anchors
must have **no walk in $H$ of length 1, 2 or 4** between them. Length 1
creates a triangle through $z$, length 2 a loop. Once those are absent,
the two open neighbourhoods are disjoint independent sets, avoiding both
anchors. A new old-vertex triangle has exactly one added edge since two
would force an edge inside one of the two neighbourhoods. Its third
vertex gives the length-4 walk, and conversely a length-4 walk produces
a triangle. Thus even a connected remainder can be used. For example
the endpoints of a four-vertex path work.

For several pairs, passing the one-pair test separately does not suffice.
On two disjoint edges $(0,1),(2,3)$ the pairs $(0,2),(1,3)$ pass
separately. Together each completion joins the other pair's anchors.
A sufficient test is to require in addition that endpoints of *different*
pairs have distance at least three. The completed neighbourhoods are then
disjoint across pairs and contain no anchor. Two new old-vertex edges
from different pairs cannot meet, and step 3 adds nothing.

### A recurrence for the full Ramsey comparison

Write $\nu(H)$ for the maximum number of pairs passing the **joint**
test, allowing zero. Write $\delta(H,C)=C-\alpha(H)$.
Disjoint union with a triangle-free graph of cap $\delta$ gives

$$
 M(C)\ \ge\ |F|+\nu(H)+M(\delta(H,C)). \tag{1}
$$

For a ledger final set $F$ with $|F|=n-k-1$, try **either** terminal side
of **any** good colouring of the same restriction. It suffices that
$\nu(H)+M(\delta(H,C))\ge k+1$. Only a lower bound on each summand
is needed. For example $\delta$ disjoint edges give $2\delta$ vertices.
If the construction overshoots, restrict to $n$ vertices. A graph
obtained by the lemma can itself be used as the next input graph.
The iterative version needs only one legal pair at a time.

There is an optional way to drop some edges of step 3. In each pair
prefer $x_i$, choosing $y_i$ only if $S$ contains a neighbour of $x_i$.
Join $z_i,z_j$ only when this rule can select adjacent old anchors for
some independent old $S$ avoiding the four anchors **after** step 1.
It suffices to test $|S|\le2$. Indeed from any witness keep just one
blocker of each first choice that was passed over. No chosen anchor
gains a neighbour. The replacement proof still applies. Test simplicity
and triangle-freeness after this change. The controls below use the
original, more restrictive rule.

## 2. A block recurrence with no neighbourhood search

Suppose $H$ is the disjoint union of triangle-free $H_i$ of orders $m_i$
and caps $c_i$. Take a simple triangle-free graph $B$ on the block indices
with $\deg_B(i)\le m_i$. At each block assign distinct vertices to its
incident edges, in any order. Pair the assigned vertices at the two ends
of each edge. The simultaneous lemma **always succeeds**.

* All added old edges go between two blocks forming an edge of $B$.
  A triangle in three blocks would yield one in $B$. A triangle in two
  blocks would have an edge in a single open neighbourhood, because
  there is only one pair between those blocks.
* The two anchors of a pair cannot be joined by the completion between
  their blocks. New vertices have disjoint old neighbours.
* Three mutually adjacent new vertices would represent three pairwise
  incident edges of $B$. These form a star since $B$ is triangle-free.
  Their three anchors at its centre would form a triangle in that block.

Define $\pi(m_1,\ldots,m_b)$ as the largest number of edges in such a
$B$. Every explicit feasible $B$ gives a lower bound on $\pi$.
Using extremal graphs as the blocks proves the uniform recurrence

$$
 M\left(\sum_i c_i\right)\ \ge\
 \sum_i M(c_i)+\pi(M(c_1),\ldots,M(c_b)).                 \tag{2}
$$

Two positive parts always give a gain of one. For $b$ parts with each
$M(c_i)\ge\lceil b/2\rceil$, a balanced complete bipartite $B$ gives
$\lfloor b^2/4\rfloor$. Using $M(c_i)\ge2c_i$ avoids unknown Ramsey
numbers in that degree test.

The block statement also applies with triangles in a simple $B$ under
a local check. For each triangle of $B$, look at the two assigned anchors
at each of its three vertices. Require that at some vertex they have
no common neighbour, and at some vertex they are nonadjacent. The first
condition prevents old triangles in three blocks and the second prevents
a triangle of the three corresponding new vertices. The other cases
above are unchanged. In particular three blocks with caps $a,b,c$,
$a,c\ge2$, $b\ge1$, can add three vertices using extremal blocks.
Choose nonadjacent anchors in the outer blocks and an edge in the
middle block. Those choices exist since $\alpha(H_i)=c_i$ for an
extremal block (else add an isolate), and $M(b)\ge2b>b$.

### An induction test that only uses smaller caps

Fix a nonempty ambient-safe $X$ of size $j<C$. Remove $X$ and all
vertices that fail to extend it singly. On the remaining vertices take a
vertex cover of the edges with a common neighbour in $X$ and remove it
too. Write $h$ for the total number removed **besides** $X$.
Every ambient-safe subset of what is left can be united with $X$,
as proved in [Contact.md](Contact.md). Smaller-cap induction supplies
a comparison of order $n-j-h$ at cap $C-j$. Pad by choosing an
extremal cap-$(C-j)$ graph if necessary. Glue this to an extremal
cap-$j$ graph by one pair. This proves the parent comparison if

$$
                     j+h\le M(j)+1.
$$

In fact the surplus $M(C-j)-(n-j-h)$ of the first block can be added
to the right. The unpadded test uses only a lower construction at
cap $j$ and the induction theorem at $C-j$. For example $M(j)\ge3j-1$
for $j\ge1$ by starting with an edge and repeating two-block gluing.
Hence $h\le2j$ suffices. At the first failing cap, every such $X$ must
have $h\ge M(j)+2-j$ even for a minimum cover. Taking parts $C-1,1$ in (2) also gives $M(C)-M(C-1)\ge3$ for $C\ge2$.

One can repeat the removal before applying induction. Take successive
nonempty anchors of sizes $j_1,\ldots,j_t$ in the remaining set, keeping
ambient bare and triangle constraints. Their union extends every safe
subset of the final remainder by induction on the removals. Let
$j_0=C-\sum_{i=1}^t j_i>0$ and let $h$ count all discarded vertices
other than the anchors. Then a sufficient condition is

$$
 h\le \sum_{i=1}^t (M(j_i)-j_i)
       +\pi(M(j_0),M(j_1),\ldots,M(j_t)).
$$

Indeed the final remainder has induced cap at most $j_0$. Apply
smaller-cap induction there, then (2) and restrict. This permits an
expensive early removal to be funded by later savings.

### A separator test for the original host

Let $D$ be any deletion set. Partition $F=V\setminus D$ into nonempty
blocks $F_i$ such that no **ambient bare edge or surviving triangle**
in $F$ meets two blocks. An ambient marked edge whose triangles all
meet $D$ can cross. Let $c_i$ be the maximum size of an ambient-safe set
contained in $F_i$. Then $\sum c_i\le C$ since these safe sets unite.
Each induced $G[F_i]$ has ordinary cap at most $c_i$.
For at least two blocks each $c_i<C$, so the smaller-cap hypothesis
gives $m_i=|F_i|\le M(c_i)$. Alternatively on a colourable terminal
restriction, either side on $F_i$ already proves this inequality, even
for a single block. The side or colouring may be chosen separately for
each block. The final graph discards old interblock edges and uses only
the comparisons within the blocks.

Put $c_0=C-\sum c_i$. It follows from (2) that the host admits a
comparison whenever

$$
 |D|\ \le\ M(c_0)+\sum_i(M(c_i)-m_i)+
              \pi(M(c_0),M(c_1),\ldots,M(c_b)).           \tag{3}
$$

An empty block of capacity zero contributes nothing. At a first failing
cap with $n=M(C)+1$, **every** such partition with smaller-cap
comparisons must violate (3). In particular a separator into two or
more nonempty parts must delete at least two vertices. Even without
smaller-cap induction, a terminal side with $b$ components can restore
$\lfloor b/2\rfloor$ vertices by a matching on its components. These
components need only be components of the chosen side, since then its
independence number adds directly.

## 3. Two connections to the paid ledger

Write $d=k+1$, $N=n-d$, $H_0,H_1$ for the two terminal sides and
$W$ for the original graph width. Let $\gamma$ denote the walk credit,
written $a$ in the Lean ledger. Then

$$
 T=\sum_{j=0,1}\sum_{v\in F}\deg_{H_j}(v)=W-p-2\gamma .
$$

The equalities use the very same walk and the two graphs of the same
good colouring. They give at least one side with at most $\lfloor T/4\rfloor$
edges and hence at least $N-\lfloor T/4\rfloor$ components. Thus

$$
 N-\lfloor T/4\rfloor\ \ge\ 2d                            \tag{4}
$$

is a sufficient scalar payment test by the matching construction.
This test is weak on dense remainders. Keeping the component orders or
the actual anchor incidences is stronger.

For a more local necessary condition, in a side $H$ put
$P(H)=\sum_{j=1,2,4}p_j(H)$ where $p_j$ counts unoriented simple paths
of length $j$. At most $P(H)$ unordered pairs fail the one-pair test,
since a nonsimple length-4 walk between distinct nonadjacent endpoints
already supplies a length-2 walk. Greedily choose legal pairs, dropping
closed distance-two balls around each chosen endpoint. With $B_H$ an
upper bound for a ball size and $L=N-2(d-1)B_H$, the conditions
$L\ge2,\ \binom{L}2>P(H)$ suffice to find $d$ compatible pairs.
One may replace the ball deduction by the sum of the largest $2(d-1)$
ball sizes. If both sides fail, put $\Delta\ge1$ an upper bound on both
maximum degrees, $B=1+\Delta^2$ and $L=N-2(d-1)B$. For $L\ge2$ one needs

$$
 4\binom L2\ \le\ T\left(\Delta+(\Delta-1)^3\right).       \tag{5}
$$

Indeed each oriented path starts with an oriented edge and then has
at most $\Delta-1$ choices per step. One may use $\Delta=C$, though
that often makes the test vacuous. A graph-specific count can give
a much better test. For example pairs in separate components suffer
no path obstruction at any length.

### A lower bound on deletion cost from smaller-cap induction

Use the partition in (3), or one block for the whole remainder. Define

$$
 \rho_F(j)=\min_{\substack{b_i\in\mathbb N\\\sum b_i\le C-j}}
                       \sum_i(m_i-M(b_i))_+,\qquad 1\le j\le C.
$$

For an ambient-safe $X\subseteq D$ of size $j$, delete from $F$ the
vertices incompatible with $X$ singly, then a vertex cover of the
conflicts $uv$ where $uv$ is an edge with a common neighbour in $X$.
The combined deletion count is at least $\rho_F(j)$.
Indeed any safe sets of the surviving blocks, measured in the original
host, unite and extend $X$. Their maximum sizes $b_i$ sum to at most
$C-j$. The induced graphs there have cap at most $b_i$, so smaller-cap
induction bounds their orders by $M(b_i)$. This proves the claim, and
also works using just the restrictions of a terminal comparison if it
is available and each block's independent sets are ambient-safe.

For $x\in D$, let $b_x^F,m_x^F$ count its bare and marked neighbours
in $F$ and let $i_x$ be the independence number inside its marked
neighbourhood in $F$ using all host edges. For $X=\{x\}$ the least
combined cost equals $b_x^F+m_x^F-i_x$. Thus, writing $w_D$ for the
number of marked edges internal to $D$ plus twice its bare edges,

$$
 \frac{p+2\gamma}{2}
 =w_D+\sum_{x\in D}(2b_x^F+m_x^F)
 \ \ge\ w_D+d\rho_F(1)+\sum_{x\in D}(b_x^F+i_x).            \tag{6}
$$

Here each erased edge is counted once in the half-width loss. Each
$i_x$ is at least the least $u$ such that $m_x^F\le M(u)$, since the
link is triangle-free. For a single block
$\rho_F(1)=(N-M(C-1))_+$. This relates the actual bill to Ramsey
differences, with no approximation by an absolute child edge table.
It need not imply (4) or the other extension tests.

## 4. The exact missing state for a fixed remainder

For a boundary $B\subseteq F$ and candidate triangle-free old graph
$H$, define
$$
 a_H(R)=\alpha(H[F\setminus R])\qquad(R\subseteq B).
$$
To add one vertex with neighbourhood $A\subseteq B$, check independence
of $A$ and $a_H(A)\le C-1$. The latter says exactly that $A$ hits
every independent $C$-set under the original cap. For a simultaneous
extension choose a triangle-free graph $J$ on the new vertices and
independent neighbourhoods $A_x\subseteq B$, disjoint for adjacent
vertices of $J$. Those are exactly the triangle conditions. The cap
condition is exactly
$$
 \max_{X\text{ independent in }J}
       \left(|X|+a_H\left(\bigcup_{x\in X}A_x\right)\right)\le C.  \tag{7}
$$
Fix the new part $X$ of an independent set and maximise the remaining
part to prove both directions. Thus for $d$ steps, traces of old
independent sets of sizes $C-d+1$ through $C$ suffice, with the old
cap and the boundary adjacency. Smaller sets cannot violate the cap.
An equivalent transition after adding $z$ with neighbourhood $A$ is
$$
 a_{H+z}(R)=\max(a_H(R),1+a_H(R\cup A)),\qquad
 a_{H+z}(R\cup\{z\})=a_H(R)
$$
for $R\subseteq B$. Keep $z$ in the boundary for subsequent steps.
For old-edge additions recompute or filter the traces on a boundary
containing both endpoints of every added edge. Deleting old edges can
create new independent sets and needs a new check.

For the first restoration $z$ in a host, put $U=N_{\rm bare}(z)\cap F$
and $W'=N_{\rm marked}(z)\cap F$. Every independent $C$-set of a side
avoiding $U$ contains a pair in $W'$ joined by an opposite-colour edge.
Otherwise adjoining $z$ would preserve safety. No vertex of $U$ has
a host edge to another neighbour of $z$. It therefore suffices to take
$U$ plus an independent transversal of those traces on $W'$. Hitting
every opposite-colour edge in the link is stronger, as the
[switch example](Obstruction.md) proves. Once old edges change, use
(7) or the replacement argument, since this safety reasoning is no
longer automatic.

## 5. Reproduction and scope

Run `python3 -B RamseyRelative/glue.py` at repository root. It checks every
labelled triangle-free graph through order six, including the one-pair
walk criterion and joint completions. It also takes the unextendible
red side of the switch example and restores **four** vertices by a
star on the five blocks, with unchanged independence, at $C=15,19,20,21$.
Only one restoration is needed in that example. The two-pair failure
on disjoint edges is a negative control. These constructions are
sufficient tests. They do not establish that a general noncolourable
host always passes one of them.
