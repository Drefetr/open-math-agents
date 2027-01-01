# Growing menus, a deeper price and mixed sites

The fixed-menu limit of [RowCapacity](RowCapacity.md) is **not
uniform** even for successful rows from actual graphs. The
fractional chromatic numbers can tend to infinity while at most
two sites per ticket are available under the per-label rule,
net of arbitrary deletions among the original contacts. Rows
can be chosen afresh under the local test in §4. In the very same opening a
construction using several labels at one site gains order at
smaller cap with no additional deletion.

There is nevertheless a direct use for the fractional number
at Ramsey order. A large value makes some successful row small.
Deleting such rows buys a joint drop without needing any finite
approximation to the fractional optimum. One can spend just
part of the labels this way.

## 1. A common formula

Use one four-clique-free graph $H$ of order $n-k$ with independent
labels $I$ of size $l$, exterior $V$ and cap bound $c=C-d$,
$1\le d\le C$. A trace $S\subseteq V$ avoids bare edges and triangles
of $H$ with all witnesses frozen there. Write $j=c-|S|$.
Choose integer tickets $b_i>0$ with $\sum b_i\le c$, and
nonnegative charges with
$$
                         \sum_i a_i(S)\le j.                      \tag{1}
$$
For example assume $|T|+(p-1)|T\cap I|\le c$ for every safe
$T$ in $H$. Then $pl\le c$. Use $b_i\le p$ and
$a_i(S)=(p-\tau_i(S))_+$, where $\tau_i(S)$ is the cost of
hitting the bare neighbours and opposite triangle pairs of $i$
in $S$. To prove (1), delete the union of minimum covers for
the positive terms, then insert all those labels together.

A row $R\subseteq N_H(i)$ is successful for $i$ if every trace
with $j<\sum b_i$ and $a_i(S)<b_i$ contains an isolate of
$H[R]$ or both endpoints of an edge there. In particular such a
trace meets the row. Full neighbourhoods work for the displayed
example. Empty rows are allowed when the test is vacuous.

Choose a set $P$ of labels to spend directly. Delete a set
$Z\subseteq V$ containing a successful row for each $i\in P$.
Remove $I$. Use a triangle-free graph $Q$ of sites, with each
site $s$ requesting a nonempty set $D_s\subseteq I-P$.
Require
$$
 |J|\le\sum_{i\in\bigcup_{s\in J}D_s} b_i
                       \quad(J\text{ independent in }Q).         \tag{2}
$$
For each request at each site choose a successful row and
restrict it outside $Z$. At a given site require the restricted
rows to be mutually disjoint and anticomplete, and join the site
to their union. Adjacent sites must use disjoint unions.
Additional points for these conditions can be included in $Z$.
Keep all exterior edges on surviving points.

Writing $b(P)=\sum_{i\in P}b_i$, this achieves
$$
       \boxed{\text{cap}\le C-d-b(P),\qquad
                   K=k+l+|Z|-|Q|.}                              \tag{3}
$$
Indeed each row is in a neighbourhood in $H$, hence triangle-free
and giving no original bare edge a tip. This persists on taking
the specified unions. All site edges are bare and no four-clique
arises. A safe selection has a trace $S$ and independent sites
$J$. For $j\ge\sum b_i$ the bound follows from (2).
Otherwise every directly spent label has charge at least $b_i$
because $S$ misses its deleted row. Every label requested in
$J$ also has charge at least $b_i$. An isolate witnessing failure
of this assertion still belongs to $S$ and remains isolated
in its site's union, giving a bare contact. An edge witness
would form a triangle with the site. Thus (1) pays simultaneously
for $b(P)$ and $|J|$. This proof uses the actual exterior trace
in the one output. It allows a different successful row at
every occurrence of a label.

Write $M(t)$ for maximum triangle-free order at independence at
most $t$, with $M(0)=0$, and $\Delta_t(C)=M(C)-M(C-t)$.
A loss below $\Delta_{d+b(P)}(C)$ pays at $n>M(C)$. At a first
failure the loss must actually be at least $n-M(C-d-b(P))$.

## 2. A bound uniform over all menu sizes

For each label take any nonempty finite menu of nonempty successful
rows and put $\rho_i=\chi_f(D_i)$ for the fractional chromatic
number of its disjointness graph. Let $U_i$ be the union of its
rows. For any common mask $Y\subseteq V$ there exists a row with
$$
                         |R-Y|\le |U_i-Y|/\rho_i.
$$
Indeed normalize the optimal dual weights in RowCapacity §2 to a
probability distribution. Rows containing a fixed point form
an independent set of $D_i$ and so have mass at most $1/\rho_i$.
Summing off the mask proves the assertion. If an empty successful
row is available use cost zero directly.

Use (3) with $b_i$ independent singleton sites carrying one
successful row at every label outside $P$. At a first failure,
writing $b(I-P)$ for the sum of those tickets, for every $P$
$$
 n-M(C-d-b(P))-k-l+b(I-P)
 \ \le\ \sum_{v\in V}\min\left\{1,\sum_{i\in P:v\in U_i}1/\rho_i\right\}
 \ \le\ C\sum_{i\in P}1/\rho_i.                                  \tag{4}
$$
For the first inequality take $Y$ where the inner sum is at
least one and include it in $Z$ along with the chosen outside
parts. For the last, $U_i$ is in a safe neighbourhood.
Independent draws even give the smaller upper bound on the
necessary cost obtained by summing
$1-\prod_{i\in P:v\in U_i}(1-1/\rho_i)$ over $v$.

For equal $b$ order the values $\rho_1\ge\cdots\ge\rho_l$.
The entire menu can be used, without any support cut-off:
$$
       \rho_s\le \frac{Cs}{n-M(C-d-bs)-k-l+b(l-s)}                       \tag{5}
$$
whenever the denominator is positive. With $pl=\Omega(C)$,
$b=\lfloor p/2\rfloor$ for $p\ge2$, $k=O(C)$ and fixed
$0<\eta<1$, take $s=\lceil\eta l\rceil$. By disjoint union
$\Delta_{d+bs}\ge M(d+bs)=\Omega_\eta(C^2/\log C)$ using
[Ramsey growth](RankLoss.md). Thus
$$
                 \rho_s=O_\eta(\log C/p).
$$
In particular at the [PacketOwners](PacketOwners.md) scale
$p=\Theta(\log C/\log\log C)$ the bound is $O_\eta(\log\log C)$.
This argument directly uses the smaller-cap price. Formula (5)
does not assert a uniform approximation of site capacity by
$\rho_i$.

## 3. When several labels can share a site

For clarity take equal $b$. Partition labels outside $P$ into
groups. For each group of size $t$ choose one successful row per
label and make them disjoint and pairwise anticomplete by including
further points in the common $Z$. This suffices to install
$$
                         b\max\{t,M(t)-t\}
$$
sites per group. Use $t$ singleton requests or set aside a
maximum independent $t$-set in a triangle-free extremizer at $t$.
Use its other points as sites requesting their neighbours in the
set-aside labels. No site has an empty request. An independent
set of sites requests at least its size in labels, by adding
unrequested labels back. Adjacent requests are disjoint. Use
$b$ copies as in [PacketBlocks](PacketBlocks.md), now with
trace-tested rows in place of full neighbourhoods. Equation (2)
follows even with repeated requests.

Here is a robust consequence. Suppose $k+l\le A bl$, $A\ge1$
fixed, $l$ sufficiently large. Fix $0<\eta<1$ and any mask
$Y$ of size at most $Abl$. Choose fixed $t$ so
$(M(t)-t)/t> 8A/\eta$. For every such mask in a first failure
there is a set of more than $(1-\eta)l$ labels on which **every**
$t$ distinct labels and **every** choice of successful rows
cost more than $Abt$ further deletions for separation outside
$Y$. Indeed greedily take disjoint affordable groups. If they
cover at least $\eta l$ labels, take $P$ empty, pay the mask
and all group costs at most once, and use just those groups.
The order gain is strict by (3), impossible. Otherwise the
unused labels have the claimed property. The mask, group choices
and further deletions may be optimized in that order.

On this remainder choose rows arbitrarily. Join two labels when
their rows outside $Y$ need more than $Abt/\binom t2$ deletions
to separate. This graph has independence below $t$, since one
may take the union of pair repairs. Thus a positive fraction
of pairs are expensive by the elementary greedy independence
bound. Each such pair requires a large common neighbourhood or
a large matching of crossing edges between the private parts:
delete the intersection, then a minimum bipartite vertex cover.
These are actual contacts of the chosen rows.

## 4. Why a large fractional number alone does not settle the site test

For every sufficiently large integer $p$ choose a graph $D$
of girth above $2p+1$ with at least one edge and
$|D|/\alpha(D)>p$. For completeness, fix $g=2p+1$ and sample
on $s$ vertices at rate $s^{-1+1/(2g)}$. The expected number
of cycles of length at most $g$ is $O_g(\sqrt s)$, while a
union bound over $2^s$ sets rules out independent sets of size
$\lceil s/(3p)\rceil$ with high probability as $s$ grows.
Remove one vertex per short cycle and keep at least half the
vertices. This proves existence without a uniform size estimate.

For any graph $Q$ mapping homomorphically to $D$ with
$\alpha(Q)\le p$ one has $|Q|\le2p$. Otherwise $Q$ is
nonbipartite. A shortest odd cycle is induced, so its length
is at most $2p+1$. Its image is an odd closed walk, impossible.
The bound is attained by $K_{p,p}$ using one edge. In contrast
$\chi_f(D)\ge |D|/\alpha(D)>p$. This already rules out uniformity
in the abstract formula. The following step makes the separation
persist under physical contact deletions.

### Resilient trace menus

Use the [RowCapacity §4](RowCapacity.md) symbol construction
with the following enlargement. Take one private symbol per
vertex and one shared symbol per unordered nonedge. Write $R_v$
for the symbols of $v$ so that their disjointness graph is $D$.
Replace every symbol by a class of
$$
                          W=2p+M(p)
$$
points and let $U$ be the union, $m=|U|$. Write $R_v^*$ for the
union of all classes in $R_v$. For every transversal of the
symbol sets prescribe every choice $T$ of $p$ points per symbol
in that transversal, and none elsewhere.

Use an auxiliary independent $U$, a separate independent group
of $m-|T|$ points seeing $U-T$ for each $T$, and one empty
option of $m-p$ points seeing all of $U$. Make all different
groups completely adjacent. Subdivide each auxiliary edge twice,
giving a triangle-free private graph $F$. Write $P_0=m+e$ for
$e$ the number of auxiliary edges. Exactly as in RowCapacity,
the independence number is $P_0$, each $T$ occurs as the exact
intersection of a maximum with $U$, avoiding $R_v^*$ costs at
least $p$, and avoiding all of $U$ costs exactly $p$.
Indeed before subdivision an independent set uses at most one
group and each prescribed $T$ meets each $R_v^*$ in at least
$p$ points. After subdivision a selection of old points $X$
admits $e-e(X)$ path interiors at maximum, where $e(X)$ counts
auxiliary edges within $X$. Dropping one endpoint per such
edge proves the upper bounds and independent old selections
give equality for the prescribed traces and empty option.

Crucially, deleting any points of $U$ preserves **all** the
prescribed maxima whose chosen $T$ avoids the deletion, and the
empty option. If at most $M(p)$ points are deleted, each class
still has at least $2p$ points. A row meeting all those surviving
$T$ must take more than half of every surviving class of some
$R_v$. Otherwise the symbols on which it takes at most half
form a transversal, and one could choose a disjoint $T$.

### One opening and arbitrary contact deletions

Use $l$ independent labels each with a separate $F_i$ as above,
seeing its $U_i$. Add a triangle-free Ramsey extremizer at $b_0$
with a maximum independent set $A_0$ and a disjoint independent
$A_1$ of size $\lfloor b_0/2\rfloor$. The latter exists since
$M(\lfloor b_0/2\rfloor)\le M(b_0)/2$. Join all labels to
$A_1$. Take a seed $x$ seeing only $3pl$ points of $A_1$.
There are no further edges. Parameters below ensure room.
The graph is triangle-free with
$$
          C=b_0+lP_0+1,\qquad k=1+3pl,\qquad d=1.
$$
Use $A_0,x$ and private maxima for equality. Selecting a label
costs at least $p$ points in its private graph. Open $x$ by
deleting its closed neighbourhood. With $c=C-1$ take charges
$a_i(S)=P_0-|S\cap F_i|$ and $b_i=p$. This proves (1), and
every $R_v^*$ at its own label is successful. Each original
menu therefore has fractional value above $p$.

Allow an arbitrary further deletion $Z$ in the union of remaining
label neighbourhoods, including the whole shared part. Remove
the labels and use arbitrary triangle-free sites, each with a row
in one surviving label neighbourhood, disjoint on adjacent sites.
Allow edges between labels' sites. Under the RowCapacity rule
the sites assigned to $i$ have independence at most $p$ and
must block the original low-charge traces that avoid deletion.
For clarity, we impose success of the original rows before
restriction, as in the sampling rule, or the following weaker
**local** condition: the row must meet each prescribed $T$ of
its own label disjoint from $Z$. Original success implies this
by combining that $T$ before deletion with $A_0$ and private
maxima elsewhere. Rows may be chosen afresh under the local
condition. The number of sites is at most
$$
                             2pl+|Z|.                            \tag{6}
$$
Indeed at every label with at most $M(p)$ deleted private
contacts, the surviving majority property maps the sites at
that label to $D$. Adjacent rows cannot use two vertices with
a common symbol because their strict majorities would meet.
So this label contributes at most $2p$ sites by the
odd cycle argument. Any other label contributes at most $M(p)$
sites by triangle-freeness and the independence allowance, paid
entirely by its own deleted private contacts. This proves (6)
for every mask regardless of its concentration or how the
assignments are correlated. In particular the expected-cost
test of RowCapacity cannot pay either.

If every private graph retains at least one prescribed maximum
avoiding $Z$, the two local conditions are **necessary** for
the actual output cap $C-1$. A site missing a surviving $T$
could be added to $A_0$ and private maxima with that $T$.
Using the empty option at one label instead leaves exactly $p$
slack and admits every independent set of its sites. These
arguments use independent sets, so no projection after deletion
is being presumed.

### Two ways to gain on the same graph

First use **no** additional deletion. Choose one $R_v^*$ per
label. They are disjoint and anticomplete across labels, despite
the shared $A_1$. Section 3 installs at least $p(M(l)-l)$ sites,
so (3) is negative for large $l$. This uses actual trace success
in place of the full neighbourhoods, which collide at every
pair of labels.

Second, even the need for mixed rows disappears if one pools
the capacity released by a deletion. Delete the entire private
$U_i$ at $h=\lceil l^{2/3}\rceil$ labels. This destroys every
private maximum there and loses exactly $p$ ranks per affected
label, by the empty option. In (3) take those labels as $P$
and use no sites. This gives cap $C-1-ph$. One can spend the
$ph$ units on a disjoint triangle-free extremizer at $ph$, still
at cap $C-1$. The loss is at most
$$
                        k+l+hm-M(ph)<0                           \tag{7}
$$
at the scale below, even though $hm=o(pl)$. Such sites with
empty rows need not satisfy the per-label independence allowances.
This is why (6) is **not** a bound on arbitrary installations
after arbitrary deletions. In fact once a region has lost rank,
testing another region against simultaneous private maxima can
become invalid. Formula (3) uses only charges on the surviving
traces and credits the loss globally.

### Parameters and limitations

For each $p$ construct $D$ and the private graph first. Then
take $N$ sufficiently large depending on them and put
$l=\lfloor N/(P_0\sqrt{\log N})\rfloor$, $f=lP_0+1$.
Choose $C\in[N,2N]$ simultaneously with
$\Delta_1(C)=O(N/\log N)$ and $\Delta_f(C)=O(fN/\log N)$
by telescoping over the interval and taking four times each
mean. Set $b_0=C-f$. Taking $\sqrt{\log N}\ge pP_0$ gives
$\Delta_1(C)=o(pl)$, and $3pl\le\lfloor b_0/2\rfloor$.
Increase $N$ before choosing $C$ so $hm/(pl)\le1/p$ and
$M(ph)/(pl)\ge p$. This is possible by Ramsey growth for
each fixed private graph. Thus (6) loses at least $k+l-2pl$
which exceeds the exact jump, whereas (7) pays.
The order ratio tends to one since $M(b_0)/M(C)\to1$ and the
input is strictly below $M(C)$ by the larger triangle-free
output at smaller cap.

The comparison family has $pl=o(C)$ and is no first failure.
Its large private regions also permit other reductions. What
remains open at the actual packet scale is to force a common
choice of spent and mixed labels with affordable total loss.
Large fractional capacity without a size condition cannot do
this via the fixed per-label limit alone. [Checks](mixed_capacity.py)
test the mask, the two kinds of slack and the mixed projection.
The general proofs are on paper.
