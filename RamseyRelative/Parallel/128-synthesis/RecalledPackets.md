# Recalling deleted packet labels at a later rank

A cut can pay for sites whose centres have **already disappeared**
from the rank chain. At the singleton packet price, the same order
bound holds whether the cut misses the packet or has swallowed it
entirely. This uses a frozen-rank test. Section 2 gives a version
with fewer frozen witnesses.

The construction converts a later drop into order in the original
graph. On an infinite family approaching Ramsey order from below,
every displayed prefix fails the direct smaller-cap price. Even
unrestricted multiplicities on all **surviving packet labels** fail
to repay any prefix. Recalling just the first packet gives a strict
gain, growing linearly in the total bill. Each cut is an
inclusion-minimal transversal with private optima. The control
does not assert minimum cardinality.

## 1. One bill for all ranks and all returning sites

Fix a four-clique-free graph $G$ of order $n$ and safe rank $C$.
Safety excludes bare edges and triangles. Write $M(c)$ for maximum
triangle-free order at independence cap $c$,
$\Delta_t=M(C)-M(C-t)$. Choose independent labels $J$, $m=|J|>0$,
and an original deficit bound
$$
       C-|S|\ge f(|S\cap J|)\qquad(S\text{ safe in }G),
       \qquad f(0)=0 .
$$
For instance take $f(l)=\max(0,ql-p)$ from
[PacketOwners §6](PacketOwners.md), with **any** maximizing seed size.

Let $D$ be any deletion, possibly a union of successive cuts.
Put $k=|D|$, $r=|D\cap J|$. Assume every originally safe set
avoiding $D$ has size at most $C-d$. The same $D$ is used throughout.
For an integer $0\le t\le d$ put
$$
 h_t=\min_{1\le l\le m}
 \left\lfloor
 \frac{\max\{d,\ f(l)+(l-m+r)_+\}-t}{l}
 \right\rfloor .                                                 \tag{1}
$$

**Reconstruction.** Keep $G-D$. For every $x\in J$ install $h_t$
sites with its original contacts to the surviving exterior
$V(G)-(D\cup J)$. Make no edges between sites or to surviving labels.
In particular an erased label gets exactly $h_t$ representatives
and a surviving label gets $1+h_t$. The output has
$$
              \text{order } n-k+mh_t,\qquad
              \text{safe rank at most } C-t .                     \tag{2}
$$

Indeed this is a partial independent blow-up of the original graph.
A clique projects injectively. A safe selection projects to an
originally safe $S$, since every original triangle on its images
lifts and an original bare edge cannot acquire a tip. Let
$l=|S\cap J|$, $a=|S\cap D|$. The latter counts only recalled
labels, so $a\ge(l-m+r)_+$. Deleting these labels from the projection
leaves an originally safe set outside $D$. Thus
$$
 |S|-a\le C-\max\{d,f(l)+a\}.
$$
The selection has size at most $|S|-a+h_t l$, which proves (2),
including the empty trace. This subtraction is why a deleted label
can receive the **same number of newly installed sites** without
paying again for an original representative.

At maximum order a positive $mh_0-k$ is impossible. At a least
failing cap an actual funded smaller-cap reduction results whenever
$k-mh_t<\Delta_t$ with $t>0$. Both tests use strict inequalities.
A necessary screen on every covered deletion is therefore
$$
                  k\ge\max_{0\le t\le d}(\Delta_t+mh_t).          \tag{3}
$$
The smaller-cap terms in fact have at least the original order
excess in reserve. No monotonicity of individual jumps is used.

For $p=q$ and $2d-t\le q$, take $h=d-t$. Indeed for $l\ge2$,
$(d-t)l+t\le q(l-1)$. In particular through depth
$\lfloor q/2\rfloor$ each prefix bill $k_d$ must satisfy
$$
              k_d-md\ \ge\ \max_{0\le t\le d}(\Delta_t-mt).       \tag{4}
$$
The right side retains the largest earlier surplus. It does not
follow that individual cuts cost $m$. One can choose the packet
**after** the prefix, including a packet wholly within an earlier
cut. The same proof applies to every run of
[ExchangeCovers](ExchangeCovers.md) with the empty seed and frozen
ranks. For a nonempty seed include its final clearing in $D$ and
use the certified original rank bound on the cleared remainder.

## 2. The triangle issue and the exact test

One cannot simply use intrinsic rank on $G-D$ in (1). A bare
surviving pair may acquire a tip from a recalled label. It suffices
to take $K=G[(V-D)\cup J]$ and bound the size of subsets of $V-D$
safe **in $K$**, retaining tips from the labels but no other deleted
vertices. The projection is safe in $K$, and hence in $G$.
In particular the intrinsic rank of $G-D$ suffices when no newly
bare pair has a recalled tip.

For nonuniform installation numbers $h_x\ge0$, let $K$ retain only
the recalled labels with $h_x>0$, together with $V-D$. The precise
test at target $C-t$ is
$$
        \sum_{x\in S\cap J}h_x\le C-t-|S-D|
                    \qquad(S\text{ safe in }K).                    \tag{5}
$$
All representatives over every point of $K$ are present. Thus
every safe projection lifts using all its representatives, because
every supporting tip in $K$ has a representative too. Conversely
every safe selection projects to such a set. Equation (1) avoids
solving this full integer problem. For $h_t=0$ no label need be
recalled.

A strict erroneous prediction is obtained from
a vertex joined to both ends of each of $s\ge3$ disjoint edges,
with no further edges. Its deletion leaves intrinsic rank $s$.
The original rank is $2s$ and the deficit through the centre is
$s-1$. Using the intrinsic drop $s$ and $t=1$ would allow $s-1$
sites by (1), with $f(1)=s-1$. But all $2s$ endpoints are safe
after recall, defeating the proposed cap $2s-1$.

## 3. Testing entire earlier cuts

There is a useful generalization when no independent packet has
been found. Drop independence of $J$ and use complete bipartite
adjacency between fibres over **every** original edge, including
edges within $J$. The projection and full lifting proofs are
unchanged. Thus (1)–(5) still hold whenever the stated deficit
bounds hold. Here is a consequence that needs no packet premise.

Start at any stage of an intrinsic rank chain, with remaining host
$G_0$ of rank $c=C-i$, already missing $k_0$ points. One can also
use frozen ranks from the original graph throughout, with $c$
the current frozen rank. Delete a further $k$ points $D$ for a
drop of $d$, including a specified earlier cut $J\subseteq D$
of size $m$. Put $h=d-t>0$ for $0\le t<d$ and
$$
                B=k_0+k-\Delta_{i+t}(C).
$$
Assume the starting graph at cap $C$ has maximum order at a
least failure. Necessarily $B\ge0$ by direct comparison.
For any $A\subseteq J$ install $h$ representatives of **each**
member of $A$ on the remainder, with the adjacency just specified.
When $h|A|>B$ this must fail at cap $c-t$. Therefore there exists
one safe $S$ in $G_0$ (originally safe in the frozen version)
avoiding $D-A$, with $L=S\cap J\subseteq A$ satisfying
$$
        |S-D|+h|L|>c-t,\qquad |L|\ge2,\qquad
        c-|S|<t+(h-1)|L| .                                      \tag{6}
$$
Indeed $|S-D|\le c-d$ rules out zero or one. In the intrinsic
version one may require safety after deleting $D-A$ as well,
by projection to the support of the constructed graph.

Remove $L$ from the available labels and repeat while $h|A|>B$.
This gives actual selections with disjoint label traces covering
at least
$$
                       m-\lfloor B/h\rfloor                      \tag{7}
$$
members of the earlier cut. They need not have disjoint exteriors.
They all avoid the **same later cuts**. The selections can depend
on the active labels. Only those labels are charged as sites at
a given test. The argument never unions their exterior choices.

There is a useful comparison with ordinary minimality. Suppose the
first cut $J$ has minimum cardinality $m$ at rank $C$, $i=k_0=t=0$,
and the later cuts cost $u=k-m$. Restoring any $A\subseteq J$ with
$|A|>u$ while retaining all later deletions leaves fewer than $m$
deletions. Thus an original maximum survives (intrinsically if
using intrinsic minimality) and uses at least $d$ points of $A$.
Greedy removal already covers at least $m-u$ labels this way.
For two unit drops this dominates (7). For longer horizons the
new test remains nonvacuous even when
$$
                  m\le u<(d-1)m .
$$
In that interval the old minimum alone gives no such comparison.
The new witnesses can have positive deficit but they all avoid
the entire later deletion. For nonminimum cuts the reconstruction
also applies to two drops, as in the following family.

## 4. A separation with private witnesses at every step

Take $b\ge2$ packets of respective sizes $m_1>m_2=\cdots=m_b=m$,
where $m_1=2m$, $m\ge2$. Take $q\ge2b$. Build the following
triangle-free graph separately for each packet of size $u$.
There are $u$ independent labels. Give each label $q+1$ private
paths on four vertices. Join their first ends to the owner and
their last ends to every other label. Use no further edges.
Take disjoint union over the packets, allowing an additional
triangle-free component of any fixed rank for this construction.

The paths in a packet alone have rank $R=2u(q+1)$.
With one specified label the maximum is $R+1$. With $l\ge2$
specified labels and no other labels it is
$$
                R+l-(q+1)l=R-ql .
$$
Exactly the paths owned by selected labels lose both ends, and
all others still supply two points. Thus every maximum of a
packet uses exactly one label, every label occurs, and the
singleton price $p=q$ holds for each packet in the whole graph.
Against the base taking the first and third path points, each
owner has $q+1$ disjoint bare blockers, disjoint across owners.

Delete the packets' label sets in order, keeping every path.
These are inclusion-minimal transversals. Each label has a private
maximum, and after removing that label the rest of this witness
is a maximum at the next rank. At prefix $j$ the drop is exactly
$j$ and the cost is $(j+1)m$.

* In each still intact packet a maximum can use any nominated
  label. Thus if the largest extra multiplicity there is $a_i$,
  one selection attains all these largest extras together.
  At target $C-t$ one needs $\sum a_i\le j-t$. Even arbitrary
  copies of surviving packet labels add at most $(j-t)m$ sites.
* Recalling the entire first label set with $j$ sites per label
  adds $2jm$ sites by (2). At cap $C$ this gains $(j-1)m$
  for every $j\ge2$. No subsequent packet needs to be restored.
  At $j=1$ recall just ties.

The proof does not assume that independently found optima in an
unknown graph coexist. Here their compatibility follows from the
explicit disjoint union. The example separates the moves on the
specified cuts. Other cuts, including inexpensive path deletions,
are available.

## 5. Putting the control close to Ramsey order

The following choice makes every direct price fail, even allowing
the surviving copies above and every intermediate target. It
uses only $M(N)=\Theta(N^2/\log N)$ as in
[RankLoss](RankLoss.md). Let $N$ grow, let
$b=\lfloor(\log N)^{1/4}\rfloor$, $q=2b$. There is a
$C\in[N,2N]$ such that
$$
                 \Delta_j(C)\le A j N/\log N\qquad(1\le j\le\lfloor N/2\rfloor)   \tag{8}
$$
for a fixed sufficiently large $A$. To see this start at $2N$.
Whenever (8) fails move back by a violating $j$. If the walk
crossed below $N$, the disjoint intervals would consume more than
$A N^2/\log N$ of $M(2N)$, impossible.

Take $m=\lceil 2A N/\log N\rceil$. The total packet rank
$R_* = 2(q+1)(b+1)m+b$ is $o(N)$.
Use a triangle-free Ramsey extremizer of rank $C-R_*$ for the
additional component. The total order is $(1-o(1))M(C)$. Indeed (8) at $R_*$ gives $M(C)-M(C-R_*)=o(M(C))$.
The order is strictly below $M(C)$ since the packet part has
order $O(R_*)<M(R_*)$ and disjoint union gives superadditivity.

One may make the control **connected**. A Ramsey extremizer of
positive rank is connected by [positive-cap gluing](AdjacentClasses.md).
Choose one vertex outside a fixed core maximum and join it to
one path point per packet. This creates no triangle. Upper bounds
continue to hold by dropping these edges, and all required lower
bounds use that same core maximum. Each packet starts connected
and only the initial graph needs to be connected.
No edge minimality is claimed.

For $0\le t\le j\le b$ the loss after any surviving-label
installation is at least $(t+1)m>\Delta_t(C)$. Hence neither
pure deletion nor any such mixed move pays on any prefix.
In contrast recall at the last prefix gains $(b-1)m$ at unchanged
cap. The paths give cheap alternative transversals, so this says
nothing about minimum-cardinality chains on the control.

The remaining question is whether some actual first-failure cut
can violate (3) or (5). At present the construction does not force
the packet supply in an expensive minimum cut. This is a paper
result with [finite checks](recalled_packets.py).
