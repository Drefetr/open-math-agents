# Distributed anchors when direct deletion fails

One common opening can require **both** copying and different
label sets at different anchors. On the connected family below
the order gain is $\Theta(M(j))$ for an opening of depth $j$.
Direct deletion misses the exact Ramsey price. Even allowing any
multiplicities on all opened labels cannot give strict gain by
ordinary copying. The same holds for a single repeated anchor
pattern with any additional ordinary copies. These comparisons
allow the choice of which original labels to leave untouched.

The restriction in the negative results is explicit. The auxiliary
vertices draw their contacts from one independent row of original
labels. There is no restriction on their number of different rows
*within* that set. Only original labels are opened. This is not a
barrier over deletions of arbitrary path or core vertices.

## 1. A common installation test

Let $G$ be four-clique-free of safe rank $C$. Safety excludes bare
edges and triangles. Delete $D$ once, keeping $E=G-D$. Choose
disjoint nonempty groups $P_i$ in $D$ with independent union.
Allocate $r_i\ge1$ distinct anchors to group $i$, disjoint across
groups, with $a=\sum_i r_i$. Use a triangle-free graph $Q$ of
order $M(a)$ and independence number $a$ and a maximum independent
set of anchors. Replace each anchor of group $i$ by one independent
copy of every label of $P_i$, keeping the anchor's template neighbours
and each label's own contacts to $E$.

For $L_i\subseteq P_i$ and $U\subseteq V(E)$ such that
$U\cup\bigcup_i L_i$ was safe in $G$, require
$$
        |U|+\sum_i r_i(|L_i|-1)_+\le C-t-a.                         \tag{1}
$$
Then the output has cap at most $C-t$ and net loss
$$
          |D|-\sum_i r_i|P_i|-M(a)+a .                              \tag{2}
$$
Indeed all edges at nonanchors are bare. Remaining triangles
project to old triangles, and there is no four-clique. A safe
selection projects off the nonanchors to such a safe set in $G$.
If it uses $b_i$ anchors in group $i$, it takes at most $b_i|L_i|$
representatives there and at most $a-\sum b_i$ nonanchors in total.
This gives (1). For $t>0$ the required strict price is (2) below
$\Delta_t=M(C)-M(C-t)$. For $t=0$ a negative loss gives order gain.

This combines the repeated fibres of [PacketAnchors](PacketAnchors.md)
with the different classes of [DeficitColouring](DeficitColouring.md).
For example, for a common multiplicity $r$ and $k$ groups, a
sufficient test at $t=0$ is exterior loss $kr$ plus $r$ further
omissions for each label beyond the first in each group. The
Ramsey credit is taken at $kr$ in one graph, even if no label
can afford $kr$ copies.

## 2. A cut at which the combined test pays

Use $k$ growing, $j=k^2$ and
$$
             \lambda=\left\lfloor (M(j)-j)/(2j)\right\rfloor.
$$
Thus $\lambda=\Theta(j/\log j)$ by [Ramsey growth](RankLoss.md).
Use $j$ packets, each with $m$ labels on two independent shores
joined completely across. In the first $k$ packets the sizes
are $m-\lambda,\lambda$. In the others they are
$\lfloor m/2\rfloor,\lceil m/2\rceil$.

In packet $i$ set $r_i=k$ for the first $k$ packets and $r_i=1$
elsewhere. In **each shore separately**, give every label $r_i$
private four-vertex paths. Join the owner to the first end and
every other label of that shore to the last end. No path sees
the other shore. The graph is triangle-free. The paths alone
give $2mr_i$ independent points. A singleton label costs no path
points. Selecting $l\ge2$ labels on one shore costs exactly $r_i l$
path points, since precisely the selected owners' paths lose both
ends and keep an edge. Thus each packet contributes exactly
$2mr_i+1$ to the rank.

Choose parameters as in [PacketAnchors §3](PacketAnchors.md).
For large $N$ use $k=\lfloor(\log N)^{1/5}\rfloor$ and take
$C\in[N,2N]$ with $\Delta_t\le AtN/\log N$ for $1\le t\le N/2$.
Indeed start at $2N$ and step back along any violating interval.
Passing below $N$ would charge more than $M(2N)$ for a sufficiently
large absolute $A$. Set $m=\lceil 2AN/\log N\rceil$.
The packet rank $B=\sum_i(2mr_i+1)=O(mj)=o(N)$.
Use a triangle-free Ramsey extremizer of cap $C-B$ for the rest.
It is connected by [gluing](AdjacentClasses.md). Join one path
point per packet to a common core point outside a fixed core
maximum. This preserves triangle freeness and all the rank
calculations, by always taking that maximum in lower bounds.
The connected order approaches $M(C)$ in ratio by the interval
bound at $B$. It is strictly below for large $N$ since the
packet order is $O(B)$ and $M(B)$ is superlinear.

Open all labels at cost $jm$. The surviving rank is $C-j$,
so direct deletion fails at every possible positive target.
Use just the large shores of the first $k$ packets as the $P_i$
of §1, with $k$ anchors each. Formula (1) holds at $a=j,t=0$
by the actual path losses. Hence the gain is
$$
             M(j)-j-j\lambda\ \ge\ (M(j)-j)/2 .                    \tag{3}
$$
In particular the gain survives the cost of **all** discarded
shores, including the balanced packets.

## 3. Why the same opening needs distributed copies

Allow any number of independent copies per label, including zero,
keeping at most the old exterior contacts and at most the old
adjacencies between fibres. Untouched labels count as single
copies. Add an arbitrary triangle-free graph $F$ with no exterior
contacts. Require all its contacts to copies to project to an
independent set of original labels, hence to at most one shore
per packet. Allow arbitrary subsets of those contacts. Write
$f=|F|$, $g=\alpha(F)$, $p$ for the total copy count and $h_i$
for the largest multiplicity in packet $i$. All lower bounds
below use independent sets and thus also apply to safe cap.

The whole exterior maximum takes $g$ auxiliary points, or can
be chosen to take the largest fibre from every packet at once,
by the singleton path calculation. Consequently
$$
             g\le j-t,\quad \sum_i h_i\le j-t,\quad
             p\le m(j-t),\quad f\le M(g).
$$
Thus plain copies never gain. Even with $F$, at $t>0$ the net
loss is at least $mt-M(j)>\Delta_t$ for large $N$.

At $t=0$ suppose there is a strict gain. The total unused copy
capacity satisfies
$$
                0\le jm-p<f\le M(j)=o(m).
$$
In particular $\sum h_i=j$. No $h_i$ can exceed $r_i$.
Indeed take all copies of the larger shore in that packet,
omitting $F$ and the other packets' labels. Avoid both ends of
every path of that shore and take full path rank elsewhere.
For shore size $s_i\ge m/2$ the copies there number at most
$r_i s_i+j$. So $h_i>r_i$ wastes at least $m/2-j$ copies,
impossible. Here and below waste is summed in the nonnegative
quantities $h_i$ minus each label's multiplicity.

For each packet choose a shore untouched by $F$ and write $u_i$
for its largest multiplicity. In balanced packets take such a
shore of size at least $\lfloor m/2\rfloor$. These packets have
$u_i=h_i$ or the waste exceeds $M(j)$. Taking all $g$ auxiliary
points together with those untouched fibres gives
$$
       g\le\sum_i(h_i-u_i)=\sum_{i\le k}(h_i-u_i),\qquad
       \lambda g\le jm-p<M(g).                                    \tag{4}
$$
Each unit of the difference costs at least $\lambda$ missing
copies. By Ramsey growth, (4) forces $g=\Omega(j)$, since
$M(g)/g=O(g/\log(2g))$ and $\lambda=\Theta(j/\log j)$.
In particular $\Omega(k)$ different packets must contribute,
and some multiplicity is $\Omega(k)$.

This excludes **all single-copy row installations**, including
arbitrary auxiliary wiring on the independent row. It also
excludes any [shared template](PacketAnchors.md) using the same
nonempty set of labels on every anchor, even with arbitrary
additional ordinary copies. Such a template of rank $a$ has
$g\le a$ and some $h_i\ge a$, contradicting $g=\Omega(j)$ and
$h_i\le k$. More generally a template with a nonempty label set
at each anchor needs $\Omega(k)$ distinct label sets, as each can
recur at most $k$ times. The construction in (3) attains these
orders of magnitude.

## 4. Scope at first failure

The mixed price and order gain concern exactly the same label
opening. They do not establish that an actual maximum-order
first failure supplies (1) at an affordable cut. For example
the entire packet region in this family costs $O(B)<M(B)\le
\Delta_B$ to delete, leaving the core. Also all original edges
are bare. This gives a strict separation of recovery mechanisms
on one cut and an independent reason the host cannot be extremal.
No tie-break or numerical endpoint is claimed.

[Checks](distributed_anchors.py) test the simultaneous path choices,
the installation with original triangles, and the waste inequalities.
