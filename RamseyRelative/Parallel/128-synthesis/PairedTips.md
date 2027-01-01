# Balanced group charges and a return through shared edges

We compute the expected cost proposed for [PacketBlocks](PacketBlocks.md)
exactly for every fixed orientation. There is also a different
construction for dispersed contacts. On one family **no partition
or common deletion pays the separation bill at any packet seed**,
even optimizing the credits. A choice of one endpoint per supported
edge lowers the cap and increases order on the same input.

## 1. The balanced test

Use the actual cleared graph $H$ of PacketBlocks, obtained at
physical loss $k$ from order $n$, with independent labels $I$ of
size $l\ge2$. Every intrinsically safe $S$ in $H$ satisfies
$$
                     |S|+q|S\cap I|\le C-d,                       \tag{1}
$$
where safety forbids bare edges and triangles, $q\ge0$ is integral
and $1\le d\le C$. Write $M(t)$ for maximum triangle-free order
at independence at most $t$, $\Delta_d(C)=M(C)-M(C-d)$.

Fix group sizes $s_1,\ldots,s_h$ summing to $l$. Use a uniform
permutation of the labels in these slots and repeat the partition
$q+1$ times. Orient the edges of $H-I$ arbitrarily. For exterior
$v$ put
$$
 L_v=N_H(v)\cap I,\quad
 B_v=\left(\bigcup_{v\to w} L_w\right)-L_v,\quad
 a_v=|L_v|,\quad b_v=|B_v|.
$$
Delete $v$ if two of its labels occur in one group or a label of
$L_v$ occurs with a label of $B_v$. This hits every two-edge path
within a group. For a three-edge path its oriented middle edge
charges its tail, including when the label at the head also belongs
to the tail's list. The resulting rows are separated.

Let $(x)_j$ count ordered samples of $j$ distinct points from $x$,
zero for $j>x$. The probability of **no charge** at a vertex with
parameters $a,b$ is
$$
 U(a,b)=
 \frac{a!\displaystyle\sum_{D\subseteq[h],\,|D|=a}
       \left(\prod_{j\in D}s_j\right)
       \left(l-\sum_{j\in D}s_j\right)_b}{(l)_{a+b}}.             \tag{2}
$$
Indeed the first $a$ labels must take different groups, and the
next $b$ must avoid those groups but have no mutual restriction.
For $g$ equal groups of size $t$ this becomes
$(g)_a t^a(l-at)_b/(l)_{a+b}$ when $a\le g$, and zero otherwise.
For $g$ groups of size $t$ and $r$ singletons use
$\binom gj\binom r{a-j}t^j(l-jt-a+j)_b$ for the summand aggregated
over $j$ large groups, omitting impossible indices.

Thus a strict reduction follows whenever
$$
 \boxed{\quad
 k-ql+\sum_{v\notin I}(1-U(a_v,b_v))
 -(q+1)\sum_j(M(s_j)-2s_j)_+ <\Delta_d(C).\quad}                 \tag{3}
$$
The sum runs over $H-I$. One permutation costs at most the mean,
and its actual deletion works across every repetition by
[PacketBlocks §2](PacketBlocks.md#2-a-common-cost-for-making-groups-usable).
At a least failing cap the left side must be at least
$\Delta_d(C)+n-M(C)$. There is no independence assumption between
vertices. One can find a permutation with cost at most the mean
by conditional expectation. With some positions filled, a vertex
already charged stays charged. Otherwise prohibit groups already
used by its placed $B_v$ or $L_v$ for the remaining $L_v$,
and prohibit groups used by placed or newly assigned $L_v$ for
the remaining $B_v$. Count as in (2) with free slot counts,
accumulating the number of chosen groups and their total free
capacity by a subset-sum recurrence. Pick a next label with no
increase in conditional mean.

A simpler upper bound per vertex for maximum group size $t$ is
$$
 \min\left(1,\ \frac{t-1}{l-1}
                 \left[\binom{a_v}{2}+a_v b_v\right]\right).
$$
For $a_v=1$ and equal sizes the exact charge is
$1-(l-1-b_v)_{t-1}/(l-1)_{t-1}$. In particular ten thousand
outgoing neighbours with the same other label cost exactly as
much in expectation as one.

**A funded regime.** Suppose $k=O((q+1)l)$, $l\to\infty$, and
outside $O((q+1)l)$ exceptional vertices some orientation has
$$
              \sum_v\left[\binom{a_v}{2}+a_v b_v\right]
                           =o((q+1)l^2).                           \tag{4}
$$
Take a sufficiently large **constant** $t$ and leave fewer than
$t$ singletons. By Ramsey growth $(M(t)-2t)/t$ can exceed the
combined constants in the two order bills by any fixed margin.
The remaining expected charge is $o((q+1)l)$, so (3) gives
negative loss. The exceptional vertices can have arbitrary
incidences. At packet scale $ql=\Theta(C)$ and $k=O(C)$ this
already works with any fixed multiple of $C$ exceptions.

For an example of the path multiplicity effect, give each label
$q+1$ private leaves. For every ordered pair of different labels
$i,j$ add a private hub seeing $i$ and arbitrarily many private
spokes each seeing that hub and $j$. Give each hub and spoke
a private leaf too. The graph is triangle-free. Relative to the
all-leaf maximum, choosing a label costs at least $q$ net points,
so (1) holds with $C-d$ the leaf count. Orient from hubs to spokes
and towards pendant leaves. The charge sum is $l(t-1)$ for equal
groups. This particular dense example need not satisfy (4).
Instead keep only $o(l^2)$ ordered pairs, with multiplicities as
large as desired even on all retained pairs. Then (4) applies,
while the sum of the individual path probabilities can exceed the
entire gain by an arbitrary factor.

## 2. Changing contacts instead of separating rows

Here is an alternative certificate, still using (1). Use the
same groups of tickets as in [PacketBlocks §1](PacketBlocks.md),
including its nonuniform version with credits $h_i$. For each
group install a triangle-free graph of sites requesting names
from the group. Require that any independent set of sites requests
at least its size in distinct names. Take no edges between groups.
For each site $s$ and exterior point $v$ let $X_{sv}$ mean that
the site sees $v$. Impose the following simultaneous clauses.

* At each site forbid taking both ends of any exterior edge.
* On each site edge forbid taking the same point at both ends.
* For each name $i$ requested at $s$, require each bare neighbour
  of $i$ at $s$. For each triangle $iuv$ require
  $X_{su}\vee X_{sv}$.

This is one 2-SAT instance, with no requirement that two sites
requesting the same name use identical contacts. One can drop
the last pair clause when $uv$ is bare in $H-I$. Indeed it
will stay bare by the first clause.

Remove $I$ and use the chosen rows. All site edges and site
contacts are bare by the first two clauses, and no old exterior
edge gains a tip. Hence a safe selection uses independent sites,
and its exterior part can take every requested name in $H$ by
the last clauses. These names coexist since $I$ is independent.
The distinct-ticket count and (1) prove cap at most $C-d$, at
loss $k+l$ minus the total site count. In particular, the same
gain as in (3) is available with **zero** separation charge if
the Ramsey requests pass these clauses. This is sufficient, not
a characterization of unrestricted recovery.

**A useful case.** Suppose the requested links consist of bare
neighbours and a common list of pairwise vertex-disjoint edges,
each name using some of the edges. Within a group suppose the
bare neighbours are private and that the union of these contacts
and edges induces only the listed edges. For each edge take the
sites requesting at least one user of that edge. If their induced
graph is bipartite, the two shores can take opposite endpoints.
Bare neighbours are included as required. This always works when
each edge has at most two users in the group and adjacent sites
request disjoint names. Sites asking for just the first or just
the second user take opposite ends, while sites asking for both
have no neighbour using this edge. Different groups make these
choices independently. The same rule permits a single chosen
endpoint for edges with just one user.

## 3. Dispersed contacts that defeat all separated partitions

We modify the [private columns of PacketBlocks §§3–4](PacketBlocks.md).
Here are the full parameters and the additional component. Take
$N$ large and $L=\log N$. Choose $C\in[N,2N]$ with
$\Delta_j(C)\le B jN/L$ for all $1\le j\le C$ using the
[disjoint jumps argument](PacketBarrier.md#2-choosing-one-cap-for-all-drops).
Put
$$
 q=\lfloor L^{1/20}\rfloor,\quad
 t=\lfloor L^{17/20}\rfloor,\quad
 g=\lfloor N/(tL^{17/10})\rfloor,\quad m=gt+1,\quad
 b=\lceil 4B(q+2)N/L\rceil .
$$
Use $t$ columns and $g$ independent labels per column plus $x$
in the first, forming the packet $J$. Each column has 17 copies
of a triangle-free extremizer of cap $r=\lceil K_0 b\rceil$
as there. At every index outside its fixed maximum put the
17-vertex block of [TerminalCovers §3](TerminalCovers.md).
Each label sees one distinguished edge in each of $b$ private
blocks with independent indices. This is possible since
$g+1=o(b/\log b)$. The columns contribute $17rt$ to the safe
rank, simultaneously attainable with all label choices.
For each $i\in J$ use $q+1$ private edges $zw$ with $z$ seeing
all other labels and $w$ seeing $i$, as before.

Fix $g$ intended groups of $t$ names each, one per column,
and treat $x$ as a separate singleton. For **each** unordered
pair of distinct labels make $q+1$ private indices named by
that pair. There are $n_0=(q+1)\binom m2$ indices. We need a
triangle-free graph $R$ on them with the following properties.

1. Two indices involving a common intended group are nonadjacent.
2. $\alpha(R)\le \lceil N/L^{1/10}\rceil=o(N)$.

**Construction by random assignment.** Start with a triangle-free
graph of order $n_0$ and independence number
$A=O(\sqrt{n_0\log n_0})=O(N/L^{47/40})$ by Ramsey growth.
Assign the indices by a uniform bijection and erase edges
violating property 1. For a fixed set of $K=\lceil N/L^{1/10}\rceil$
original vertices take a spanning forest in the graph they
induced **before** assignment. The number of components is at
most $A$ by choosing one vertex per component. If the set becomes
independent then every forest edge was erased. Expose roots first,
then each child after its parent. At most $2t(m-1)(q+1)$ indices
can share a group with its parent, out of at least $n_0-K$
remaining. Thus the probability of any such independent set is
at most
$$
                  (e n_0/K)^K (8t/m)^{K-A}=o(1).
$$
Indeed $n_0t/(Km)=O(L^{-7/10})$ and $A\log m=o(K)$.
The forest is chosen independently of the assignment.

Build 17 copies of $R$ and put a 17-vertex block across the
positions at **every** index. Edges changing index are bare, so
the resulting rank $r_0$ is at most $17\alpha(R)$. Fix one actual
safe maximum here. In each block choose an edge whose two ends
are not both in that maximum, possible since the block contains
triangles. Join **both** labels naming the index to the two ends
of this edge. Property 1 forbids any other triangles through
these new contacts. No edge changing index gains a tip. Thus the
same maximum contributes $r_0$ with every choice of labels. The
graph remains four-clique-free. In particular the pair attachments
can be dense without consuming a linear fraction of the cap.

Finally add a disjoint triangle-free extremizer of cap
$c=C-17rt-r_0-(q+1)m-1$. This is positive since $rt=O(N/L^{1/10})$
and $qm=o(b)$. By the private-edge calculation of PacketBlocks
the safe rank is exactly $C$ and the deficit of the largest safe
set through $A'\subseteq J$ is
$$
 \delta(A')=0\quad (|A'|\le1),\qquad
 \delta(A')=q|A'|+1\quad (|A'|\ge2).                              \tag{5}
$$
The order approaches $M(C)$ in ratio by the simultaneous jump
bound and $c=C-o(N)$. It is strictly below $M(C)$ for large $N$,
since the nonpadding order $17tM(r)+17n_0+O(qm+m)$ is
$o(M(C-c))$ using $C-c\ge17rt$ and Ramsey growth.

## 4. The comparison on that very graph

First use the separated PacketBlocks construction at any
nonempty seed $A'\subseteq J$ of size $s$, with any permitted
additive credits on other labels, including after discarding
labels. Use TargetRows closure and arbitrary common vertex
deletions. The $sb$ private column blocks of the seed must each
be hit because their triangle families are stable with the
distinguished edge protected. This alone costs $sb$.

For any pair of surviving labels that share even one group,
all their $q+1$ pair blocks must also be hit. Indeed in an
untouched block, its internal triangles are stable even with
no pins, by the odd-link proof in TerminalCovers. Its designated
edge remains supported. For either surviving label, the original
triangle on that edge and the label has no target edge (the
only two label tips are the pair itself). If it disappears by
closure, a retained bare edge of this triangle must survive.
That cannot be the designated edge. Therefore each label
retains at least one spoke to the edge. The two neighbourhoods
still intersect or have adjacent members. This argument survives
subsequent vertex deletions missing the whole block and the two
labels. Thus peeling at the labels before grouping cannot evade
the charge.

Let $f$ count the different pairs ever grouped. From (5) we have
$d\le(q+1)s+1$, $\sum h_i\le qm+1$ and
$\sum (h_i-q)_+\le qs+1$ by testing just the labels of positive
excess together with the seed. For a group of size $j$ its bonus
$(M(j)-2j)_+$ is at most $\binom j2$ by the elementary jump bound
$M(i)-M(i-1)\le i+1$. The total pair occurrences in groups are at
most $(q+1)f+m(qs+1)$, by designating tickets beyond $q+1$ as
extra. Each pair occurs at most $q+1$ times without extra tickets,
and each extra ticket meets at most $m$ other tickets in its group.
Thus loss for this construction is at least
$$
 sb+(q+1)f-(qm+1)-(q+1)f-m(qs+1)
             \ \ge\ sb-o(sb)>\Delta_d(C).
$$
The estimate is uniform in $s$ since $qm=o(b)$ and
$\Delta_d(C)\le sb/4$. In particular no orientation or balanced
choice in (3) can rescue this construction.

Instead use the singleton $x$. Delete it, every private $z$,
its $q+1$ private $w$ points, one distinguished endpoint per
private column block of $x$, and **both** distinguished endpoints
in every pair block involving $x$. This costs
$$
         k=1+(q+1)m+q+1+b+2(q+1)(m-1)=O(b).
$$
The induced remainder satisfies (1) at $d=1$ by (5), since every
safe set there can take $x$. Use the intended groups $q+1$ times.
In each group the remaining bare contacts are private $w$ points.
The marked links within its columns are separated. In the added
component property 1 ensures that the only edges among the
group's contacts are the designated pairs themselves. Each has
at most two users. Thus §2 installs all $M(t)-t$ nonlabels per
group from the Ramsey template in PacketBlocks, without any
further deletion. The bonus alone is
$$
       (q+1)g(M(t)-2t)
          =\Theta\left(N/(L^{4/5}\log L)\right)=\omega(b).
$$
This lowers cap by one while increasing order. It works despite
a supported shared edge for every pair of surviving labels.

The separation concerns the stated constructions. This family
has cheap separations and is not a first failure. What remains
open is forcing an affordable combination of clearing and
compatible site contacts in an actual first failure. Neither
the packet assumption nor (4) is automatic there.

[Checks](paired_tips.py) test the balanced probabilities,
shared-edge choices, induced conflicts and pair accounting.
