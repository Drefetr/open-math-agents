# Paying dispersed terminal covers with grouped packet returns

There are packets where **every nonempty seed subset** loses at
its own Ramsey price in [TargetRows](TargetRows.md), even with the
minimum weighted transversal and arbitrary valid additive credits
on the rest of the packet. The obstruction can consist of private
marked edges, with vertex-disjoint stable witnesses for them all.
A grouped installation at just one of those openings nevertheless
lowers the cap and **increases** the order. The graphs approach
Ramsey order from below in ratio.

The general test uses the graph left by the actual closure. The
credits give repeated use of Ramsey graphs inside a single output.
Exterior contacts can be shared freely between groups. This is
important when the original labels have many short paths and no
single template can use the whole packet with separated rows.

## 1. Conditional credits after the cover

Let $G$ be four-clique-free of order $n$ and safe rank $C$.
Safety excludes bare edges and triangles. Take a nonempty safe
seed $Y$, independent packet $P$ outside and anticomplete to it,
and nonnegative integer credits with
$$
 |S|\le C-a-\sum_{i\in B} h_i
 \qquad (S\text{ safe in }G,\quad Y\cup B\subseteq S,\ B\subseteq P).
$$
Let $d=|Y|+a$. Use any successful TargetRows clearing, for example
a [terminal cover](TerminalCovers.md). Denote the graph **before**
copying by $H$, the physical loss by $k=n-|H|$, and the surviving
labels by $I=P\cap V(H)$. The property we use is precisely that
every intrinsically safe $S$ of $H$ projects to an originally safe
$S\cup Y$. In particular
$$
              |S|+\sum_{i\in S\cap I}h_i\le C-d.                 \tag{1}
$$
An additional common deletion in $H$ preserves this property
by restriction, increasing $k$ accordingly. No requirement on
labels deleted in the construction of $H$ is needed.

For each $i\in I$ give out $1+h_i$ tickets named $i$. Partition
them into groups, using a name at most once in a group. Within
each group require that the open neighbourhoods in $H$ of its
different names be disjoint and pairwise anticomplete. There is
**no condition between groups**, even when a name repeats.
Write $M(t)$ for maximum triangle-free order at independence at
most $t$ and put
$$
                  R(t)=\max\{t,M(t)-t\}.
$$
There is a four-clique-free graph at cap at most $C-d$ with loss
$$
 \boxed{\quad K=k-\sum_{i\in I}h_i
                  -\sum_{\text{groups }B}(R(|B|)-|B|).\quad}      \tag{2}
$$
In particular $K<\Delta_d(C)=M(C)-M(C-d)$ is a strict reduction.
The singleton partition recovers the old bill. The same statement
works with **any** graph satisfying (1), irrespective of the
method used to obtain it.

**Proof.** Remove the physical vertices $I$ from $H$. For a group
of size $t$ use $t$ isolated sites requesting one distinct name
apiece, or take a triangle-free extremizer at $t$, set aside a
maximum independent set of size $t$ identified with the names,
and keep the other $M(t)-t$ vertices as sites. The independence
number is exactly $t$ by strict growth. Each site requests its
neighbours among the set-aside names. Adjacent sites have disjoint
requests. Every independent set of sites requests at least its own
size in distinct names, since one can add the unrequested names
in the original extremizer. Use the larger option in each group.
There are no edges between groups.

Join a site to the union of the $H$-neighbourhoods of its requested
names. This uses the rule of [SparseRequests §1](SparseRequests.md).
Each such row is triangle-free since each individual neighbourhood
is, and the pieces are anticomplete. No bare exterior edge of $H$
gets a tip. Adjacent sites have disjoint rows so every site edge
is bare and no four-clique is created. A bare neighbour of a
requested label remains isolated in that site's row, so its new
contact is bare as well.

Take a safe output selection with exterior part $T$. Its selected
sites are independent. Let $A$ be the union of all their requests.
Then $T\cup A$ is safe in **$H$**. Indeed $T$ avoids all $H$
conflicts by the bare-edge check and preservation of exterior
triangles. At each requested name, bare neighbours are excluded
and choosing both ends of a link edge would form a triangle with
the requesting site. Two names cannot interact in a forbidden
clique because $I$ is independent. Each group pays for its own
selected sites in distinct tickets. Hence their total number
is at most $\sum_{i\in A}(1+h_i)$, and (1) finishes the proof.
Counting the $|I|$ removed vertices and all installed sites
gives (2). One never treats an edge newly bare in $H-I$ as a
permanent prohibition.

## 2. A common cost for making groups usable

For a proposed partition, record every length-two or length-three
path in $H$ between different names sharing a group. Its interior
avoids $I$. Take the distinct interiors as singletons and pairs.
The exact additional deletion price away from $I$ for the stated
separation is their transversal number $z$. Indeed the singletons
are common neighbours and the pairs are crossing edges of the two
neighbourhoods. Add $z$ just once in (2), even if a path is used
in every repetition.

For example let $h_i=q$ and partition $g t$ labels into $g$ blocks
of size $t$, leaving the others as singletons. Repeat the same
partition $q+1$ times. A strict reduction follows whenever
$$
 k+z-q|I|-(q+1)g\,(M(t)-2t)_+ < \Delta_d(C).                    \tag{3}
$$
This tests a construction, not just a path count. At a least
failure of order $n>M(C)$ the left side must even be at least
$\Delta_d(C)+n-M(C)$ by smaller-cap comparison.

### Consequence in one least failure

Suppose $d\ge1$, $h_i=q\ge1$, $l=|I|$ grows and
$k=O(ql)$, with $q\le\log(2l)$. In the graph $H$ before any
extra path deletions let $p$ be the size of **any maximal**
packing of two- and three-edge paths between labels, with distinct
unordered endpoint pairs and pairwise disjoint interiors. Then
$$
              p=\Omega\left(l^{3/2}\sqrt{q/\log(2l)}\right).     \tag{4}
$$
This gains a factor $\sqrt q$ over the unweighted scale in
[SparseRequests](SparseRequests.md) under the credit hypotheses.

Indeed if $p\ge l^{3/2}$ we are done. Otherwise delete the at
most $2p$ internal vertices. Every remaining short path uses one
of the packed label pairs, by maximality. In the graph of these
pairs keep at least half the labels of degree at most $4p/l$.
Greedily extract independent groups of size
$t=\lfloor l/(8(1+4p/l))\rfloor$ until fewer than $l/4$ of
these labels remain. While at least that many remain, greedy
independence gives at least $2t$ choices in an independent set.
Thus $gt\ge l/4$ and $t=\Omega(\sqrt l)$. These groups now
satisfy (3). Failure of strict payment implies
$$
 k+2p\ \ge\ \Omega(qlt/\log(2l)).
$$
Since $k=O(ql)$ and $t/\log(2l)$ diverges, we get
$p(l+p)=\Omega(ql^3/\log(2l))$, proving (4).

For instance if [PacketOwners §6](PacketOwners.md) supplies
a singleton optimizing seed with $q=\Theta(\log C/\log\log C)$
and $l=\Theta(C/q)$ remaining labels, take $H$ after its terminal
cover. The seed and all deleted points cost at most $C+1$, since
the original open neighbourhood is safe and the cover lies there.
All other labels survive. The packing bound in this actual
remainder is $\Omega(l^{3/2}/\sqrt{\log\log C})$. One can
even use the full closed neighbourhood deletion. This is conditional
on obtaining that packet, and does not assume a singleton optimizer
in general.

## 3. Private stable supports at low total rank

We give a way to create many private supported targets without
spending one cap unit per block. Use the 17-vertex graph $B$
from [TerminalCovers §3](TerminalCovers.md), with a distinguished
edge $ab$. Recall that its triangle family is stable with just
$ab$ protected. Let $F$ be a triangle-free extremizer of cap $r$
with maximum independent set $T$.

Make 17 copies of $F$, indexed by the positions of $B$. At each
index $v\in V(F)-T$ install the edges of $B$ across the 17 copies
of $v$. Do nothing across copies at indices in $T$. Assign to
each label of this column a private independent set $U_i$ of
$b$ indices outside $T$, disjoint across labels. Join $i$ to
the two positions $a,b$ at every assigned index.

Edges within a copy of $F$ stay bare. No two adjacent indices
share a label, and an edge changing index cannot be in a triangle
with an edge changing position, except possibly via a label,
which independence excludes. The only new triangles besides the
blocks have one label with its distinguished pair. In particular
there is no four-clique. The column contributes at most $17r$
nonlabels to any safe set, attained simultaneously with **any**
labels by taking all 17 copies of $T$.

For every opened label its $b$ assigned blocks remain stable
subfamilies unless physically touched, regardless of the other
labels opened. The distinguished pair is the sole target in
each such block. Its other triangles and all their second tips
inside the block persist. Conversely deleting one endpoint of
each of those targets clears them. All the blocks in this lower
bound are disjoint, even across columns.

**Supply of indices.** For large $b$ take $r=\lceil K_0 b\rceil$
with $K_0$ a sufficiently large absolute constant. We can serve
$o(b/\log b)$ labels per column. After excluding $T$ and earlier
allocations, $\Omega(r^2/\log r)$ vertices remain. As in
[CriticalPackets §2](CriticalPackets.md), the induced graph
has a vertex of degree $\Omega(r)$ and its neighbours are independent.
For completeness, sample a uniform independent set and condition
outside each closed neighbourhood. If $j$ neighbours remain
available the options are the centre alone or any of $2^j$
subsets of them. For $j\le(\log_2 r)/2$ the conditional centre
probability is at least $1/(1+\sqrt r)$. The sum of probabilities
of this low event is at most $r(1+\sqrt r)$, negligible compared
with the order. Otherwise the conditional expected neighbour
count is at least $j/4$. Summing gives the claim since the
sample has size at most $r$. All constants are uniform when
at least half of $F$ remains.

## 4. Every seed bill fails, one grouped opening wins

Use $t$ columns, $g$ labels per column plus one extra label $x$
in the first column. These $m=gt+1$ labels form an independent
packet $J$. For each $i\in J$ add $q+1$ private edges $zw$,
joining $z$ to every label except $i$ and $w$ to $i$.
All these contacts and the private edges are bare. Add a disjoint
triangle-free extremizer of cap $c$.

If exactly one label is selected, every private edge contributes
one point. With $l\ge2$ selected, precisely the $(q+1)l$ edges
of the selected labels lose both options. Together with the
column bound this gives
$$
 C=c+17rt+(q+1)m+1,\qquad
 \delta(A)=
 \begin{cases}
 0&|A|\le1,\\
 q|A|+1&|A|\ge2,
 \end{cases}                                                       \tag{5}
$$
where $\delta$ is the deficit of the largest original safe set
through $A\subseteq J$. In particular the optimizing nonempty
seeds for $q|A|-\delta(A)$ are exactly the singletons.

Take **any** nonempty $A\subseteq J$ as seed, $s=|A|$, with any
allowed additive credits on remaining packet labels. Necessarily
$d\le(q+1)s+1$ and the sum of credits is at most $qm+1$, by
testing the full packet. None of the mandatory singleton exclusions
hits a block. Thus the ungrouped TargetRows cost, even optimizing
the full weighted transversal, is at least
$$
                         sb-qm-1.                                 \tag{6}
$$
This lower bound uses only the marked supports, not the extra
cost of the bare neighbours.

Now open just $x$. Delete **all** private $z$ points and the $q+1$
private $w$ points at $x$. Delete one distinguished endpoint
at each of its $b$ indices. This covers the bare exclusions and
all the targets. Take the induced remainder after removing $x$.
It satisfies (1) at $d=1$ with $q$ per surviving label by (5).
Here $k=1+(q+1)m+q+1+b$. Form $g$ groups by taking one label
from each column, exhausting $J-x$. Within a group the rows
are separated because the columns are disjoint and the surviving
private $w$ points have a single neighbour. Contacts **between**
different groups may still interact inside their common column.
Equation (3) applies with $z=0$.

## 5. Simultaneous choice of parameters

Write $L=\log N$, $u=\log L$. Use the
[disjoint jumps argument](PacketBarrier.md#2-choosing-one-cap-for-all-drops)
to choose $N\le C\le2N$ with $\Delta_j(C)\le B_0 j N/L$
for every $1\le j\le C$. This follows by stepping left from $2N$
by a violating length until none exists. Crossing below $N$ would
spend more than $B_0N^2/L$ in disjoint jumps, exceeding $M(2N)$
by classical Ramsey growth for large fixed $B_0$. Set
$$
 q=\lfloor L/u\rfloor,\qquad
 b=\lceil 4 B_0(q+2)N/L\rceil,\qquad t=\lfloor u^{3/4}\rfloor,
 \qquad g=\left\lfloor\frac{N}{t L u^{2/5}}\right\rfloor .
$$
Then $b=\Theta(N/u)$ and $g+1=o(b/\log b)$, so all the allocations
exist. Also $rt=O(N/u^{1/4})=o(N)$ and $qm=\Theta(N/u^{7/5})=o(b)$.
Choose $c$ by (5), which leaves $c=C-o(N)>0$. For every $s\ge1$
the bound (6) exceeds $\Delta_d(C)$ since $\Delta_d(C)\le sb/4$.
Yet $k=O(b)$ while
$$
         (q+1)g(M(t)-2t)
          =\Theta\left(\frac{N}{u^{13/20}\log u}\right)
          =\omega(b).
$$
Thus the grouped output has **negative net loss at drop one**,
strictly beating the exact jump. The order of the input is at
least $M(c)=(1-o(1))M(C)$ by the same simultaneous jump bound.
It is strictly below $M(C)$ for large $N$. Indeed the nonpadding
order is $17tM(r)+O(qm+m)=o(M(C-c))$ by $C-c\ge17rt$ and
Ramsey growth, and $M(c)+M(C-c)\le M(C)$.

This separates two constructions on one family, not all possible
repairs. The input has cheap separations and does not model
minimum markedness or all hypotheses used to find packets in
positive-density regions. What is still missing in a first failure
is a choice of seed and groups whose **joint** separation and
target-clearing cost is paid by (2). Dispersed private stable
supports alone cannot preclude this gain.

[Checks](packet_blocks.py) test the column, conditional ranks,
grouping and common path cost. The general proof is on paper.
