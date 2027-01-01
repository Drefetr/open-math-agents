# Every edge can be essential in the total-budget barrier

The redundant edges of [PacketBarrier](PacketBarrier.md) are
dispensable to its negative conclusion. There are **connected
triangle-free edge-critical graphs** of order arbitrarily close in
ratio to $M(C)$ from below, with the packet scales and a singleton
optimizing seed, where the same direct test loses simultaneously
at every drop. Here critical means that erasing **any** edge
raises the independence number. In particular all its erasure
witnesses and maximum sets exist in one graph.

There is also a funded conversion on these graphs. A simultaneous
exchange increases order by $2qm$ at the same cap. Alternatively,
one common deletion of linear size drops the cap by $(2q+1)m$
and costs strictly less than the exact Ramsey difference. The
proof identifies a sufficient replacement condition that survives
arbitrary pruning of auxiliary contacts.

These controls have no marks and violate the actual first-failure
deletion prices. They distinguish edge essentiality from the
order hypothesis. They do not decide the comparison.

## 1. Target and parameters

Use the direct test [there, §1](PacketBarrier.md#1-the-test-being-separated).
For independent labels $J$ of size $m$ set $H(A)=|A|+\delta(A)$,
where $\delta(A)$ is $C$ minus the largest independent size through
$A\subseteq J$. Open all labels, delete any exterior set $D$,
and install $z$ independent sites on independent exterior rows,
including any retained labels as sites. For a sublist $I$ the
answers are all independent surviving exterior sets $T$ avoiding
its rows. The certificate for drop $d$ asks for
$$
             d+|I|\le H(A)-|T\cap N(A)|.                         \tag{1}
$$
At positive drop a common $A$ is required on the empty list.
Otherwise $A$ can depend on the answer. We prove (1) forces
$|D|+m-z>\Delta_d(C)=M(C)-M(C-d)$ for $d>0$. At zero drop
the cost is nonnegative and a tie retains every original edge
up to renaming. Here $M$ is maximum triangle-free order at the
given independence cap.

Take $m$ a growing power of two, $q=\lfloor\log m/\log\log m\rfloor$,
$s=qm$, $t=2q+1$, $b=64s$, $N=Ks$ for a sufficiently large fixed
integer $K$. Use [the disjoint-jumps argument](PacketBarrier.md#2-choosing-one-cap-for-all-drops)
to take $C\in[N,2N]$ with
$$
 \Delta_j(C)\le BjN/\log N\quad(1\le j\le C),\qquad
 L=\lceil 4B(t+1)N/\log N\rceil
$$
for an absolute $B$. The growth input throughout is the same
$M(u)=\Theta(u^2/\log u)$ as there. Put
$$
 f=tm+b+m,\qquad r=C-1-7tm-4b-3(f-1)-m.
$$
In particular $r\ge N/2$ for large $K$.

## 2. A Ramsey part with essential private contacts

Take an edge-minimal Ramsey extremizer $F$ of rank $r$ and fix
one maximum $T_*$. As in PacketBarrier it is connected, and every
edge $vp$ has an independent $(r+1)$-set after erasure. Removing
$v$ gives a maximum avoiding $v$ and meeting $N_F(v)$ exactly at
$p$.

Choose distinct roots $v_i$ in $F$ so the sets
$P_i=N_F(v_i)-T_*$ contain disjoint allocations of $L$ points
each. Overlap outside the allocations is harmless. At each step
exclude $T_*$, previous roots and allocated points. The remainder
has $\Omega(N^2/\log N)$ points since $mL=O(N^2/(K\log N))$
with absolute constant. It has a vertex of degree $\Omega(N)$,
enough since $L=o(N)$.

Here is a short proof of that degree claim. In the remainder take
a uniform independent set $S$. For each vertex condition outside
its closed neighbourhood. With $k$ available neighbours the local
options are the centre alone or any subset of those neighbours.
If $k\le(\log_2 N)/2$ the conditional centre probability is at
least $1/(1+\sqrt N)$. Summing over centres, the sum of the
probabilities of this low event is at most $(1+\sqrt N)r$,
negligible compared to the order. On the other event the expected
number of selected neighbours is at least $k/4$. Thus the sum of
expected neighbour counts is $\Omega(N^2)$, at most $r$ times
the maximum degree.

Join label $i$ to all of $P_i$. Introduce a representative $a_i$
adjacent to **all other labels** and to $N_F(v_i)\cap T_*$.
Join $a_i$ to $v_i$ by its own path of length three. These paths
contribute at most one interior point each. If the Ramsey part
and all interiors are full and $a_i$ is selected, $v_i$ is
absent, so the maximum in $F$ must meet $P_i$. Therefore this
activation bars every label. Conversely, for any $p\in P_i$
the maximum just constructed at $v_i p$ bars $i$ through $p$
alone in $F$. The partition by $T_*$ prevents triangles even
though $a_i$ sees all the other labels.

## 3. Two kinds of cycle leaves

A cycle on $2u+1$ vertices has rank $u$. After forbidding a
nonempty set $Q$ the rank is $(2u+1-o(Q))/2$, where $o$ counts
odd cyclic distances between consecutive forbidden points.
This follows by summing the path ranks in the gaps.

Each leaf has a cycle, a guard $g$ seeing an independent triple
$W$ on it and a representative $a$ adjacent to $g$. Each label
sees one of two independent triples $U,V$ on the cycle. There
are no other contacts to the cycle. Number positions from zero.

| cycle | $U$ | $V$ | $W$ | neutral size $u$ |
|---|---|---|---|---|
| 15 | 0,3,6 | 7,10,13 | 0,3,8 | 7 |
| 9 | 0,3,6 | 1,4,7 | 0,3,6 | 4 |

Each of $U,V,W$ has three odd gaps. The full leaf has rank $u+1$,
requiring $a$ and a cycle maximum, hence hitting both label
triples. For any prescribed member of either triple a cycle
maximum hits that triple only there, since forbidding the other
two leaves rank $u$. With $a$ absent use $g$ and the cycle
outside $W$. Forbidding either $U$ or $V$ additionally still
gives total $u$. Forbidding both gives $u-1$ on the 15-cycle
and $u$ on the 9-cycle. These statements follow from the gap
formula. The 15-cycle also has a neutral choice containing
position 6, for example $g$ together with $1,4,6,9,11,13$.

Give each $i$ exactly $t$ leaves of length 15. Label $i$ sees
$U$, all other labels see $V$. The $b$ leaves of length 9 use
the binary inner products of [PacketBarrier §3](PacketBarrier.md),
now with $64q$ repetitions of all $m$ columns. Bit zero uses
$U$, bit one uses $V$. Distinct words differ on $32s$ coordinates.
The edge $01$ at each coordinate will suffice for the row test.

## 4. One activation and the actual witnesses

Combine the $f$ representatives (including the $a_i$ in §2)
by a full binary tree using [PacketRank §4](PacketRank.md).
For clarity, join child representatives $u,v$ by a length-three
path. Add a complete bipartite graph between $\{z,z'\}$ and
$\{y_u,y_v\}$, with edges $uy_u,vy_v$, and use $z$ as parent
representative. Count the Ramsey representatives as leaves of
neutral size zero, accounting for $F$ and their path interiors
separately. All edges have now been specified. The graph is
triangle-free.

Each internal node adds three to the neutral size. A subtree
can gain at most one above neutral, requiring its representative
and a gaining leaf. Indeed two gaining children lose the path
interior, and with either child representative present a full
two-point switch must take $z,z'$. Neutral children without
representatives can take $y_u,y_v$ and one interior point.
A single chosen leaf gain propagates with neutral siblings,
as does an extra unit at that leaf after edge erasure.

The exterior rank is exactly $C$, with a full Ramsey part, all
$m$ interiors and one tree gain. Such equality excludes every
label by §§2–3. With one label use neutral leaves throughout,
$T_*$ and all path interiors, attaining $C$ including the label.
With at least two labels each represented index loses one on
each of its $t$ long cycles even relative to neutral. Indeed
the cycle alone has rank five outside $U\cup V$, and at most
one of $a,g$ is selected. No other leaf can gain (an active
Ramsey representative sees another selected label). Thus the
rank is $C$, and neutral choices give
$H(A)\le t|A|+1$ for $|A|\ge2$.

The following edges are individually essential **before** any
pruning.

* For a label-to-cycle contact, activate that leaf with its
  unique prescribed hit and insert the label after erasure.
  Use neutral choices compatible with the label everywhere else,
  using $T_*$ and leaving the Ramsey representatives absent.
* For a label-to-$P_i$ contact use §2 with only $a_i$ active,
  neutral cycle leaves compatible with $i$, and insert $i$.
* For a cycle edge, erase it and use the resulting one-point
  gain on the odd cycle with its representative selected. Propagate
  both units. For an edge of $F$ use its erasure gain and activate
  any cycle leaf, with no labels.

In all cases the witness has size $C+1$.

## 5. Prune without losing the joint deficit

Take an inclusion-minimal spanning subgraph of rank at most $C$.
Its rank remains $C$, and the preceding edges necessarily remain.
Other edges may disappear. The critical point is that the cost
of simultaneously requesting many labels survives this operation.

In any selection with label set $A$ of size at least two, delete all
selected labels. On every long cycle indexed by $A$, the old
selection had at most five cycle points. Keep all exterior choices
including its guard fixed. With the labels gone at least six
cycle points are possible, even if every guard edge remains.
These replacements are simultaneous. Thus for the exact set $A$
of represented labels the old size was at most $C-(t-1)|A|$.
The bound also holds through a prescribed subset of size at least
two. The original lower witnesses for the size remain, giving
$$
 H(\{i\})=1,\qquad t|A|\le H(A)\le t|A|+1\quad(|A|\ge2).          \tag{2}
$$
Consequently the nonempty maximizers of $q|A|-\delta(A)$ are
exactly singletons. A maximum without labels activating a short
cycle and using the indicated position 6 on every long cycle
supplies $t$ disjoint private blockers per label.

Here is an optional connectedness repair, included so no unused
component is needed. One component contains $F$, all labels and
all cycles by the protected contacts. Discard all other components,
of total rank $j$, and replace one edge of $F$ by a path with
$2j$ new interior vertices. This restores rank $C$ and preserves
all conditional deficits on labels. Indeed a double subdivision
adds one to any such constrained rank. For the upper bound,
selecting both old endpoints costs the interior point and one
endpoint can be dropped without losing a label. For the lower
bound complete any original choice. The discarded components
contributed exactly $j$ to every constrained optimum.

Double subdivision preserves edge criticality here. For any
other erased edge extend its witness by one. Erasing an end
edge of the new path permits both old endpoints from the old
erasure witness and one interior. Erasing the middle edge permits
both interiors with an old maximum avoiding both endpoints. Such
a maximum follows by erasing another edge incident to one endpoint
and dropping that endpoint from its witness. The other old
endpoint is excluded by the surviving edge to the dropped endpoint.
The subdivided edge lies in a connected critical component larger
than a single edge, so an endpoint of degree at least two exists
at every step. The same completion preserves the prescribed
blockers in a maximum.

The result remains triangle-free. The resulting graph has order $M(r)+O(s)$ and contains the old
Ramsey vertices. As in [PacketBarrier §3](PacketBarrier.md),
disjoint union at $C-r$ and the regular jump choice give
$1-O(1/K)\le n/M(C)<1$ eventually. Both packet scales persist.
Every vertex occurs in a maximum by incident edge criticality.

## 6. The direct obstruction survives

Use $H_*=tm+1$. On all sites and the empty answer (1) gives
$z+d\le H_*$. If $d>0$, take the common empty-list seed $A$,
$h=H(A)\ge d$. Every independent subset of $N(A)-D$ has size
at most $h-d$, so
$$
 |D|\ge L|A|+3b-M(h-d).
$$
Here even one label has three protected contacts on every short
cycle. Since $L|A|\ge\Delta_h(C)$ and
$\Delta_h(C)-\Delta_d(C)\ge M(h-d)$, the net cost exceeds
$\Delta_d(C)$.

For $d=0$ and nonpositive cost, $|D|\le H_*-m=2s+1$. Apply
[the one-row argument](PacketBarrier.md#5-at-unchanged-cap-even-answer-dependent-labels-cannot-pay)
using only the matched positions 0 and 1 on short cycles.
For detail, the counts of surviving matched contacts missed by
one row sum on any two labels to at least $32s-|D|>8H_*$.
At most one label has count at most $4H_*$. If it exists and
the row misses any surviving neighbour of it, prescribe that
point, skipping its short cycle if applicable. Independently
sample one uniform available matched endpoint per remaining
coordinate when possible. These endpoints never conflict with
the prescription, since outside the labels a cycle sees only
its own guard, which is not a label neighbour. With no exceptional
label sample without prescription. Each ordinary label has at
least $4H_*$ available trials with hit probabilities at least
one half. The binomial tail and union bound give an answer hitting
each ordinary label more than $H_*$ times. This contradicts (1)
also for the exceptional singleton by the prescription.

Hence every site covers an entire surviving label neighbourhood.
Two covering the same one fail together by taking surviving
opposite matched endpoints where both endpoints survive. This
hits every other label at least $32s-|D|$ times. Thus $z\le m$,
and a nonpositive cost requires a bijection and no deletion,
retaining all old contacts.

## 7. A funded replacement surviving auxiliary edge deletions

Here is the general operation. In a graph of safe rank $C$ open
$J$. Suppose disjoint regions in the remainder have independent
rows $S_i$ internal to them. Require each intrinsically safe
selection avoiding $S_i$ to admit a gain of one inside its region
with the rest fixed. For a simultaneous use require the changes
to compose, for instance by anticompleteness of the regions.
Install one independent site seeing each row. For a general
four-clique-free host the rows are independent, so old bare
edges remain bare. The old part of a safe output selection
avoids every used row. Replacing on those regions pays for every
used site in the graph before installation. Thus $p$ regions
give net order $p-|J|$ at cap $C$. Alternatively delete $J$
and all rows, giving drop $p$ at cost $|J|+\sum_i|S_i|$.
Indeed intrinsic selections after deletion remain safe before
deletion. In both arguments the induced graph after opening
has rank at most $C$.

Use each long cycle as a region and $S=\{0,9,12\}$ as its
independent row. With the exterior fixed the cycle is restricted
by some $W'\subseteq W$, empty if the guard is absent. For a
proper subset the cycle still has rank seven, whereas avoiding
$S$ leaves at most six. For $W'=W$ the rank is six, and
$W\cup S$ has five odd gaps, leaving five. This proves the
one-unit gain in every boundary state. All long cycles are
anticomplete to one another after opening the labels.

The two concrete outputs therefore have
$$
 n+tm-m=n+2qm\quad\text{at cap }C,\qquad
 n-m-3tm\quad\text{at cap }C-tm .
$$
The latter costs strictly less than $\Delta_{tm}(C)$ eventually
by $M(tm)\le\Delta_{tm}(C)$ and superlinear growth. The regions
are in the actual pruned graph. No incompatible completions
were combined.

The general open question is whether maximum order forces
profitable replacements of some kind. Essentiality of every edge,
even together with the packet deficits and near-order, does not
force payment by direct label return. These graphs already have
cheap local deletions and are not putative first failures.

[Checks](critical_packets.py) test the leaf, switch, root,
subdivision and replacement identities. The asymptotic argument
and universal quantifiers are paper proofs.
