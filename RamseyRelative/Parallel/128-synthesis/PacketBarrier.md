# A total-budget barrier for packet returns, and a funded exchange

[PacketClearing](PacketClearing.md) separated the incremental prices
of adaptive and permanent clearing. Both total bills there still paid.
Here **no total bill pays** in the direct model below. This holds on
one connected triangle-free graph, simultaneously for all packet
seeds, deletions and site lists. Every vertex belongs to a maximum.
The order ratio to Ramsey order can be made arbitrarily close to one
from below. Yet replacing part of each answer before returning the
labels gives a **linear order gain on that same graph**.

This separates two proof mechanisms. The graphs are below first
failure and have redundant edges. Nothing here rules out a proof
using essentiality or the freedom to choose a different packet.

## 1. The test being separated

Work in a triangle-free graph $G$ of order $n$ and independence
number $C$, so safety is independence. Fix independent labels $J$,
$m=|J|$. For $A\subseteq J$ put
$$
 H(A)=|A|+\delta(A)=C-\max\{|U|:U\subseteq V-A,\ U\cup A
 \text{ independent}\}.
$$
Thus $\delta(A)$ is the deficit of a largest independent set
containing $A$. Additional labels are allowed in $U$.

Delete $J$ and an arbitrary exterior set $D$, then install $z$
mutually independent sites with independent exterior rows. This
includes keeping labels and copying them by using their surviving
neighbourhoods. No order credit is given twice. Write $R_I$ for
the union of rows on a sublist $I$. An answer $T$ is any independent
subset of the surviving exterior avoiding $R_I$.

To certify drop $d\ge0$ by **direct return**, require
$$
            d+|I|\le H(A)-|T\cap N(A)|                         \tag{1}
$$
for some $A\subseteq J$ on every answer. For $I=\varnothing$ and
$d>0$ require one common $A$ on that list. On every nonempty
list $A$ may depend on the entire answer. At $d=0$ the empty
list is automatic. Indeed delete the indicated neighbours from
$T$ and return $A$ to obtain $|T|+|I|\le C-d$.

This includes the direct [partition-rank test](PacketRank.md)
when old labels are viewed as sites. Add their represented labels
to the requested set, at zero omission cost, and use
$\delta(A)\ge q|A|-p$. It also includes the uniform fixed-seed
test of [PacketClearing §1](PacketClearing.md) here. Add the
represented labels to the seed and apply its conditional deficit
bound. The empty list uses the seed itself. We do not require an
actual output to admit (1) merely because its cap is small.

Write $M(c)$ for maximum triangle-free order at independence at
most $c$, $\Delta_d(C)=M(C)-M(C-d)$. The net cost is
$k=|D|+m-z$. We will prove that (1) forces

* $k>\Delta_d(C)$ at every positive drop,
* $k\ge0$ at unchanged cap, with equality only if after renaming
  sites the output contains every original edge.

Thus even bare-edge minimization at unchanged order cannot help.

## 2. Choosing one cap for all drops

Use only $M(t)=\Theta(t^2/\log t)$, the standard Ramsey growth
input of [PacketOwners](PacketOwners.md). There is an absolute
constant $B$ such that in every sufficiently large integer interval
$[N,2N]$ some integer $C$ satisfies
$$
             \Delta_j(C)\le B j N/\log N \quad(1\le j\le C).     \tag{2}
$$
To see this, start at $2N$ and, if the current endpoint violates
(2), step left by one offending length. The discarded intervals
are disjoint in jumps. Leaving the range would discard at least
$N$ jumps costing more than $BN^2/\log N$, impossible for $B$
larger than the upper growth constant at $2N$. This uses no
monotonicity of individual jumps.

Take $m$ a growing power of two, $q=\lfloor\log m/\log\log m\rfloor$,
$s=qm$, $N=Ks$ for a sufficiently large fixed integer $K$, and
choose $C$ by (2). Put
$$
 b=32s,\qquad r=C-2b-2m(2q+1)-1,\qquad
 L=\lceil 4B(q+2)N/\log N\rceil .
$$
Take an edge-minimal triangle-free extremizer $F$ at cap $r$ and
fix a maximum $T_*$ there. Its rank is $r$ by strict growth.
Every vertex lies in a maximum, since deleting an essential incident
edge gives an independent $(r+1)$-set from which the other endpoint
can be dropped. Isolates cause no problem. Also $F$ is connected.
Otherwise two positive-rank components can be joined by the
[one-vertex gluing](DistanceRecovery.md#2-one-operation-in-an-arbitrary-host)
at unchanged cap, contradicting maximal order.

Choose disjoint private sets $P_i$ of size $L$ outside $T_*$,
one per label, with $P_{2j}\cup P_{2j+1}$ independent for each
pair (indices start at zero). Greedily choose two at a time.
Indeed $r\ge N/2$, $mL=O(N^2/(K\log N))$ with absolute constant
for large $m$, and $2L=o(N)$. After excluding $T_*$ and all
previous choices the remaining order is still
$\Omega(N^2/\log N)>M(2L)$ for large fixed $K$ and sufficiently
large $m$. This is why the private sets need not cost additional
order.

## 3. A single original graph

Join label $i$ to $P_i$ and join a new point $y$ to all labels.
Add the following disjoint components on nonlabels, with only the
specified label contacts.

* For each $i$ use $q+1$ paths on four vertices. Join the first
  point to $i$, the last to every other label.
* For each $i$ use $q$ pentagons and join position zero to $i$.
* Use $b$ further pentagons as binary coordinates. Identify
  labels with distinct binary vectors of length $\log_2 m$.
  Use the inner products modulo two with all $m$ vectors, repeated
  $32q$ times. At each coordinate join a label to the point
  indexed by its bit, zero or one, on that pentagon.

Positions on pentagons are cyclic from zero. Positions two and
four are a common independent pair avoiding both code endpoints.
Distinct words differ on $16s$ coordinates by balance of a
nonzero binary linear form. All label neighbourhoods are
independent. The graph is connected and triangle-free.

With exactly $A$ selected among labels, the maximum size is
$$
 C-1+|A|+1_{A=\varnothing}-(q+1)|A|\,1_{|A|\ge2}.
$$
Use $T_*$, a neutral pair on every code pentagon and two points
on each private pentagon. Each path contributes two unless both
endpoints are forbidden, when it contributes one. This proves the
formula and hence
$$
 H(\varnothing)=0,\qquad H(\{i\})=1,\qquad
 H(A)=(q+1)|A|+1\quad (|A|\ge2).                                \tag{3}
$$
All nonlabels occur in maxima without labels, and all labels in
singleton maxima. One maximum without labels uses first and third
path points and positions zero and two on private pentagons.
It supplies $2q+1$ disjoint private blockers per label. The
nonempty maximizers of $q|A|-\delta(A)$ are exactly singletons.

Here $n=M(r)+O(s)$. Disjoint union gives
$M(C)-M(r)\ge M(C-r)$, so $n<M(C)$ eventually. By (2) at
$j=C-r=O(s)$, $n/M(C)\ge1-O(1/K)$ with absolute constant.
The packet scales are $m=\Theta_K(C\log\log C/\log C)$ and
$q=\Theta_K(\log C/\log\log C)$. Choose $K$ before taking $m$
large. No first-failure hypothesis is attributed to these graphs.

## 4. All positive drops lose on the total bill

Put $H_*=H(J)=(q+1)m+1$. Testing all sites on the empty answer
gives $z+d\le H_*$. On the empty site list let $A$ be the
common witness in (1), necessarily nonempty. Write $h=H(A)$.
Every independent subset of $N(A)-D$ has size at most $h-d$,
so by triangle-freeness
$$
 |D|\ge |N(A)|-M(h-d).
$$
At least one endpoint of each path is seen, in addition to
the private sets. Thus $|N(A)|\ge m(q+1)+L|A|$. Consequently
$$
 k\ge m-1+d+L|A|-M(h-d)>\Delta_d(C).
$$
Indeed $L|A|\ge\Delta_h(C)$ by (2) and (3), and
$\Delta_h(C)-\Delta_d(C)\ge M(h-d)$ by disjoint union.
This counts every deleted vertex once and even grants the full
site budget regardless of row compatibility.

## 5. At unchanged cap even answer-dependent labels cannot pay

Assume $k\le0$. Then $|D|\le H_*-m=s+1$. Fix a single site
with row $R$. For each label count its code contacts outside
$D\cup R$. At most one label has count at most $4H_*$, since
the sum for two distinct labels is at least $16s-|D|>8H_*$
for large $m$. An independent row cannot take both endpoints
of a differing coordinate.

If this exceptional label $i$ exists and $R$ misses any surviving
neighbour of $i$, prescribe one such point. Omit its coordinate
from the following sampling if it is a code point. For every
other coordinate independently choose a uniform available endpoint
outside $D\cup R$ if any. If there is no exceptional label,
sample all coordinates with no prescription. The union with
the prescribed point is an independent answer. For each
nonexceptional label, at least $4H_*$ available contacts before
sampling remain after the possible single exclusion. Each is
picked with probability at least half independently across
coordinates. The probability of at most $H_*$ hits is at most
$\exp(-H_*/4)$ by the binomial lower tail. A union bound gives
one answer hitting every nonexceptional label more than $H_*$
times. The exceptional singleton, if present, loses its one
unit to the prescribed neighbour. No $A$ satisfies (1).

Therefore each site covers the entire surviving neighbourhood
of a unique label. Two sites cannot cover the same $i$. On their
joint list select every surviving code endpoint opposite the
bit of $i$ where the bit endpoint itself survives. Neither row
can take that opposite endpoint. This independent answer hits
every other label at least $16s-|D|>H_*$ times, and the
singleton $i$ supplies only one unit for two sites. Thus $z\le m$,
forcing equality, $D=\varnothing$ and a bijection retaining all
contacts, as claimed.

## 6. One simultaneous exchange pays on the very same graph

Keep the entire graph. For each designated pair install $2q$
new independent sites seeing the union of the pair's neighbourhoods
**outside the code pentagons**. These rows are independent by
the paired choice in $F$, by nonadjacency of the two path ends
and by the single contact in each private pentagon. The new
graph is triangle-free.

For a selection using new sites let $A$ be the union of their
represented pairs. Replace the old selection on every code
pentagon by positions two and four, without loss. Now insert
all missing labels in $A$. Their remaining neighbours were
excluded by the selected sites. This gives one original
independent set through $A$ of at least the old size, which
is therefore at most $C-q|A|-1$ by (3). At most $q|A|$ new sites
were selected. Hence the cap stays $C$ and the order grows by
**$qm$**. This is a funded move on the control, not an inference
of a funded move in a first failure.

The separation isolates two distinct escapes. At reduced cap a
proof could vary the empty-list seed with the answer or use
only near-maximal answers. At unchanged cap varying the requested
labels on its own already fails here. The successful exchange
changes the answer itself. The missing universal step is forcing
a comparable replacement or exploiting constraints absent from
this control.

[Finite checks](packet_barrier.py) verify the construction identities,
a deterministic version of the answer test on small codes, and the
price arithmetic. The asymptotic proof is on paper.
