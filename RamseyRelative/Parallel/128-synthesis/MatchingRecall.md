# Protecting a matching of lost supports across all recalled labels

There is a funded smaller-cap construction without a bipartiteness
condition on the supported links. It uses **one common binary matrix**
to keep a matching of exterior pairs bare. The new rows can themselves
carry marks, so we use strict funding throughout.

In the example the same opening misses the direct Ramsey price at
every available positive depth. Any full copy prevents a cap drop.
The new rows give both a one-rank drop and a growing order gain.
The example approaches Ramsey order from below and has a cheap
different opening. The existence question in a first failure remains.

## 1. A binary matrix lemma

For every sufficiently large $r$ there is an $r$ by $r$ binary
matrix with the following property. Choose any set $B$ of $b$ rows
and prescribe one bit in each column. One can discard at most
$$
                     r-b+{\bf1}_{b=1}                              \tag{1}
$$
columns so that every remaining prescribed bit is seen in $B$
and every two remaining prescriptions occur **together** in
some row of $B$. The witnessing row can depend on the pair.
For $b=0,1$ discard everything. The extra unit at one row is
necessary for this statement by prescribing its complement.

**Proof.** Use independent fair bits. With probability tending to
one every two rows have distance at least $r/3$, and every prescribed
pattern on two columns occurs in at least $r/6$ rows, by binomial
concentration and a union bound. For $2\le b\le r/8$, one of any
two chosen rows agrees with at least $r/6$ prescriptions, so keep
$b$ agreements. For $b\ge7r/8$ every pair pattern survives.

For the intermediate sizes draw the graph on columns whose edges
are the missing prescribed pairs. The probability that some such
graph contains a matching of size 100 is bounded by
$$
                2^r r^{200}4^{100}(3/4)^{100r/8}=o(1).
$$
Choose $B$, the pairs and their own bits. Disjointness gives
independence in each row. Outside that event discard the endpoints
of a maximal matching, at most 198 columns. The remaining columns
are pairwise compatible and there are at least $b$ of them for
large $r$. Pairwise compatibility gives the singleton condition
as well. This proves the simultaneous assertion.

For $h\ge0$ pairs use $\min(h,r)$ columns, dropping $s=(h-r)_+$
pairs from this encoding. On fewer columns pad the prescriptions
arbitrarily before applying the lemma. For extra pairs keep a
fixed endpoint throughout, budgeting one correction each.

## 2. The installation and its price

In one four-clique-free graph $G$ of safe rank $C$, delete
$D=P\sqcup R$, where $P$ is an independent packet of $m>0$
labels. Write $E=G-D$. Original safety avoids triangles and
edges having no tip in $G$. Pick a matching $F$ of $h$ edges of
$E$ which have lost all their original tips. Use the following
two hypotheses for integers $t\ge0$ and $r$ as in §1,
$d=r+t\le C$.

* Every originally safe exterior selection avoiding complete
  pairs of $F$ has size at most $C-d$.
* Every originally safe set with $l\ge2$ labels has deficit at
  least $q(l-1)$, where
  $q\ge 2(r-1)+t+s+1$ and $s=(h-r)_+$.

The first test can use original safety with only the labels and
exterior retained as witnesses, provided the second still uses
original safety. Indeed output triangles on these vertices project
into that smaller host. The matching need not exhaust all lost
supports, but the rank test grants the other pairs their tips.

**Theorem.** There is a four-clique-free output with cap at most
$C-t$ and net order loss
$$
               K=|R|-m(r-1)-M(r)+r .                              \tag{2}
$$
Here $M(r)$ is maximum triangle-free order at independence cap
$r$. At a [maximum-order first failure](DistanceRecovery.md) a
negative $K$ at $t=0$ gives a contradiction. At $t>0$ the concrete
strict test is $K<M(C)-M(C-t)$. Consequently on any such funded
opening with the packet price, **for every proposed matching**
of the allowed size some exterior selection beats the first test.
It can depend on the matching.

**Proof.** Use [shared anchors](PacketAnchors.md), with one group
and $r$ anchors of a triangle-free graph of order $M(r)$ and
independence number $r$. Replace each anchor by one independent
copy of every label, keeping its template neighbours. At anchor
$i$ copy every label's exterior contacts except to the endpoints
excluded by row $i$. Namely, on each encoded pair keep only the
endpoint named by that row, and on each extra pair only its
fixed endpoint. This is one simultaneous installation. The
nonanchors have no exterior contacts. All template edges remain
bare and all other triangles project to original triangles, so
there is no four-clique. Each edge of $F$ stays bare because no
row includes both endpoints. Original bare contacts remain bare.

Take a safe output selection with exterior part $U$. It satisfies
the first test. Write $L$ for the represented labels, $l=|L|$,
$A_x$ for the selected anchors of $x\in L$, $c_x=|A_x|$, and
$u=|\bigcup A_x|$. At most $r-u$ nonanchors occur. For $l\le1$
this suffices.

For $l\ge2$ use the **intersection** $B=\bigcap A_x$ in §1.
Prescribe the endpoint in $U$ whenever present. There is at most
one per pair. Discard from $U$ its points on discarded columns
and on the extra pairs, costing at most
$r-b+1+s$ points in total. The remainder can take all of $L$
in $G$. Indeed a triangle with one label and two exterior points
would be present at a common selected anchor matching both points.
For just one encoded point use the singleton guarantee. With
neither point encoded use any selected copy of that label, even
when $B$ is empty. Bare contacts are covered in the same way.
There are no conflicts with two labels by independence.

The sharper bound needed for the count is
$$
        r-b\le \sum_{x\in L}(r-c_x)-(r-u).
$$
An anchor missing at some label contributes at least one on the
right, even if missing at every label since $l\ge2$. Thus the
selection has order at most
$$
 C-q(l-1)-l+(r-b)+1+s+\sum c_x+r-u
 \ \le\ C-q(l-1)+(r-1)l+1+s\ \le\ C-t.
$$
The last step uses the price at $l=2$ and its slope thereafter.
Counting vertices gives (2). In particular the correction for
missed pairs was charged **once across the labels**, even when
all labels use the same pairs. No near-bipartite link was needed.

**Arbitrary lost supports.** Let $F$ now be any graph of lost
edges required for the first test, including all lost edges for an
intrinsic drop. Take a set $Z$ such that $F-Z$ is a matching of
at most $r$ edges and use $s=|Z|$ in the price. Omit contacts
to $Z$ at every representative, then encode the matching as above.
All edges of $F$ stay bare. In the common correction discard
$U\cap Z$ once in place of the extra pairs. The proof is unchanged.
One can even substitute the maximum possible $|U\cap Z|$ in the
first test for $|Z|$ in the price, for example using
$\alpha(F[Z])$. No vertex of $Z$ is permanently deleted.

In particular on an actual intrinsic chain with a funded bill and
the packet price, every such $Z$ must have
$$
              \alpha(F[Z])\ge q-2(r-1)-t
$$
when $F$ lists all lost edges. Otherwise the installation applies.
For $Z=\varnothing$ this excludes a matching of at most $r$ lost
edges at $q\ge 2(r-1)+t+1$. Only endpoints in the surviving
neighbourhood of at least one packet label need be considered,
since a lost pair touched by no common label cannot regain a tip
in this installation. More explicitly, one may leave such pairs
out of the encoding while still requiring the output exterior
selection to avoid them.

## 3. A smaller-cap gain where all full recalls fail at that target

Use the interval choice of [DistributedAnchors §2](DistributedAnchors.md)
for large $N$. Take $C\in[N,2N]$ with
$\Delta_i=M(C)-M(C-i)\le AiN/\log N$ through $N/2$, for an
absolute $A$. Let $d=\lfloor(\log N)^{1/5}\rfloor$, $r=d-1$,
$t=1$, and $m=\lceil 3AN/\log N\rceil$.

Use $d$ independent packets, all labels mutually nonadjacent.
The first packet $P$ has $m$ labels. Divide $(d-2)m$ further
labels as evenly as possible between the other $d-1$ packets.
In each packet give each label $2d$ private four-vertex paths.
The owner sees the first end and all other labels of that packet
see the last end. No other label sees those paths. One selected
label can keep full path rank, two per path. With $l\ge2$
selected in a packet precisely their paths lose both ends, for
a loss of $2dl$ path points.

Add $d$ disjoint edges seen at both ends by all labels.
Also use $d^2$ disjoint pentagons, each with its own centre
seeing the cycle. Join all labels to every cycle point, avoiding
the centres. Give each centre and each cycle point a private
leaf. The six bare leaf edges per module give rank at most six,
attained by all leaves. These are the modules of
[SplitRecall §3](SplitRecall.md). The links are triangle-free
and the whole graph is four-clique-free.

Write $B_0=4drm+2d+6d^2=o(N)$. Use a triangle-free extremizer
of rank $C-B_0$ for the remaining core. Join one path point to
one core point outside a fixed maximum by a bridge, giving a
connected graph by [gluing](AdjacentClasses.md). All simultaneous
lower bounds use that maximum. The order ratio tends to one from
below by the interval bound at $B_0$ and the fact that the noncore
has order $O(B_0)<M(B_0)$ by [Ramsey growth](RankLoss.md).

The cap is $C$. Without labels take both points of every added
edge. With labels one loses $d$ points there, offset by at most
one per packet. One label from each packet achieves equality.
For $l\ge2$ labels in $P$ the deficit is at least
$1+(2d-1)l$, enough for $q=2d-1$.

Open all $rm$ labels. Protect the $h=d$ added edges. The first
test holds exactly, and $s=1$ so the price hypothesis holds.
The supported part of each label link still has $d^2$ disjoint
odd cycles. The direct bill $rm$ exceeds every $\Delta_i$ for
$1\le i\le d$. Yet (2) gives
$$
                 K=r-M(r)<0<\Delta_1 .
$$
Even $r$ disjoint template edges in place of the extremizer give
gain $r$ and the same cap drop.

With any full copy of any label the added edges regain tips,
and an exterior selection of size $C$ is available. This rules
out every positive drop even with arbitrary further sites, so
long as exterior edges are unchanged. With no copies and auxiliary
sites having no exterior contacts, their independence number at
target $C-1$ is at most $r$. Four-clique freedom bounds their
order by $r(1+M(r))$ by successive closed-neighbourhood deletion.
This is too little to bring the bill below $\Delta_1$.

The comparison concerns the same opening at a positive target.
It does not exclude full-copy gains at unchanged cap, or other
deletions. Removing the entire noncore already costs strictly
less than $\Delta_{B_0}$. The missing first-failure step is to
find an affordable opening and a matching certifying the needed
rank loss in that graph.

[Checks](matching_recall.py) test the matrix guarantee on small
instances, the common correction and the installation. The
asymptotic existence proof is on paper.
