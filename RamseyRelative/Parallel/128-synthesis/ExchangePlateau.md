# Simultaneous exchange after undoing a veto

[CriticalPackets §7](CriticalPackets.md) uses many regions on which
a replacement always gains, with no interference between regions.
Here a **single** gain somewhere suffices at each test. Its location
and the entire new selection can change. Regions may overlap, share
contacts and have arbitrary edges between them.

The converse at first-failure order is a common obstruction. After
one preliminary deletion, an adversary may veto further points.
There is a near-maximum avoiding the veto which is **still optimal
after every vetoed point is released**, even with any small batch
of further regions available. Optimality is simultaneous, including
for batches chosen after seeing the selection. Section 3 gives
lossless Hall matchings against the very same selection even at
positive deficit. Section 4 applies the result to the packet scales.

## 1. The finite alternative

Fix a four-clique-free graph $G$ of order $n$ and safe cap $C$.
A safe set avoids bare edges and triangles. Permanently open $J$,
and in $G-J$ specify a family $(Y_i)_{i\in P}$ of regions. Put
$Y=\bigcup_iY_i$, $X=V(G)-(J\cup Y)$ and $K=|J|+|Y|$.
Use $Y_B=\bigcup_{i\in B}Y_i$. There is no restriction on the
number of regions. Write
$$
             F(D,B)=(X\cup Y_B)-D .
$$
Choose **one** of the following rank functions on vertex sets.

* Intrinsic rank uses the induced graph, recomputing all tips.
* Frozen rank uses the original forbidden cliques of $G$.
  One can instead freeze in $G-J$.

All are monotone under inclusion and dominate intrinsic rank.
The alternatives below hold separately for each choice, without
identifying their optimizing sets.

Let $M$ denote triangle-free Ramsey order at the indicated
independence cap and $\Delta_d(C)=M(C)-M(C-d)$. Take an integer
$1\le d\le C$, and real $h,\lambda>0$ with
$$
                        K+\lambda d\le\Delta_d(C).                \tag{1}
$$
Then one of the following holds.

**Funded deletion.** There is an actual induced graph on $X-D$
of intrinsic rank at most $C-d$ with
$$
       n-|X-D|=K+|D\cap X|<\Delta_d(C).
$$

**Simultaneous obstruction.** There is a single $D\subseteq V-J$
with $|D|\le\lambda(d-1)$ such that for **every**
$Z\subseteq V-(J\cup D)$ of size less than $\lambda$ there are
a list $B\subseteq P$ and a safe selection $T$ in $F(D\cup Z,B)$
satisfying, with $a=C-|T|$,
$$
                        a+|B|/h\le d-1.                            \tag{2}
$$
For every $I\subseteq P-B$ simultaneously,
$$
 r(F(D,B\cup I))-|T|
                \le |I|/h+|Z|/\lambda .                           \tag{3}
$$
In particular if $|I|/h+|Z|/\lambda<1$, $T$ is a maximum on
$F(D,B\cup I)$ after **undoing** $Z$. Monotonicity includes all
intermediate hosts in which $T$ remains present and safe.
In the intrinsic version this even accounts for support restored
by points used only as tips. In (2) and (3) one may require the
following exact additional condition for every list $A$,
$$
        r(F(D,A))-|T|\le (|A|-|B|)/h+|Z|/\lambda .                \tag{4}
$$
Thus an alternative can also trade away entire previously
restored regions. The bound pays for their **net** count.

At the least failing cap with $n>M(C)$ only the second outcome
is possible by smaller-cap comparison. Conversely, in a proof
by reduction it suffices, for every candidate $D$, to find one
veto such that **each** candidate $(B,T)$ in (2) admits one
exchange violating (4). Neither a fixed family of gains nor a
way to compose separately valid gains is required.

## 2. Proof and adaptive deletion algorithm

Use the score
$$
                  v(D)=\max_B\{r(F(D,B))-|B|/h\}.
$$
Initially $D$ is empty and $v(D)\le C$. Whenever $r(X-D)\le C-d$
stop with the induced graph in the first outcome. Otherwise,
if possible, take any nonempty $Z$ as above with
$$
                     v(D\cup Z)<v(D)-|Z|/\lambda                   \tag{5}
$$
and add it permanently to $D$. No point is paid twice. Each
noninitial state satisfies $|D|<\lambda(C-v(D))$ by summation.
At each nonterminal rank test $v(D)\ge C-d+1$, so
$|D|\le\lambda(d-1)$. Even the final step leaves $|D|<\lambda d$.
This proves the strict price, including if the rank test
succeeds initially. Points of $D$ inside $Y$ were already
paid for in $K$.

Otherwise finiteness gives a state where (5) is impossible.
Choose $B$ optimizing $v(D\cup Z)$ and $T$ attaining its rank.
We have
$$
 |T|-|B|/h\ge v(D)-|Z|/\lambda\ge C-d+1-|Z|/\lambda .
$$
To get the promised **unrounded** (2), also test
$r(X-(D\cup Z))$. If this is at most $C-d$, immediately take
that funded deletion, again with $|D\cup Z|<\lambda d$. Otherwise
the empty list already gives score at least $C-d+1$. This
extra test can be done for every veto at the stopping state.
Finally $r(F(D,A))-|A|/h\le v(D)$ gives (4), including (3).

The procedure is a finite existence proof. It makes no efficiency
claim about optimizing the score. The same proof with $|B|$
replaced by any nonnegative list cost zero on the empty list
uses the corresponding cost difference in (4). In particular
one may charge for a union of shared resources only once.

## 3. Exact matchings on a deficient selection

Use frozen conflicts in $G$, and keep $D,Z,B,T$ from the
obstruction. Let $S$ be **any** originally safe set inside
$F(D,B\cup I)$. Project each original forbidden clique of
$T\cup S$ to any pair across $S-T,T-S$. Such a pair exists
because both sets are safe. The bipartite graph of these pairs
admits a matching leaving at most
$$
               \left\lfloor |I|/h+|Z|/\lambda\right\rfloor
$$
vertices of $S-T$ unmatched, irrespective of projection.
Indeed for $U\subseteq S-T$ discard its projected neighbours
from $T$ and insert $U$. Every new conflict would have retained
a projected pair, impossible. Apply (3) and Hall's theorem.

This improves the usual allowance $a=C-|T|$ of
[RestorationTable §1](RestorationTable.md) to zero for small
batches even if $a$ is large. For example, let $R$ be a core
of an original edge-erasure witness, or that core together with
either endpoint. Use $S=R\cap F(D,B\cup I)$. The **same** $T$
works for every such witness, projection and batch. The
matchings themselves need not coexist. No rank from deleting
an edge is being treated as intrinsic rank in a different host.

There is a useful strengthening when $|Z|h<\lambda$.
Every $i\in B$ is compulsory in the following sense. By (4)
with $A=B-\{i\}$ the rank after dropping the region is strictly
less than $|T|$, even with the veto undone. In the frozen version
$T$ therefore uses a point exclusive to $i$ among $B$. In the
intrinsic version if it uses no such point then some selected
edge has **all** its tips in the released host exclusive to $i$.
Indeed otherwise $T$ itself survives. Here the released host
means $F(D,B)$, not the entire original graph.

## 4. The scale in an actual first failure

Let $K=O(C)$, allowing the entire linear bank of bounded rows
in CriticalPackets, or arbitrary overlapping regions with the
same union bill. Choose
$$
 d=\lceil A\sqrt{C\log C}\rceil,\qquad \lambda=C/d
$$
with a sufficiently large fixed $A$. Condition (1) holds
eventually by disjoint union and the [Ramsey growth input](RankLoss.md).
We get $|D|\le C$, with $|D\cap X|$ the only additional cost
if a reduction succeeds. For any $0<\epsilon<1/2$ take
$h=C^{1/2-\epsilon}$. After every further veto of at most
$\lambda/3$ points one selection has deficit $O(\sqrt{C\log C})$,
uses at most $O(C^{1-\epsilon}\sqrt{\log C})=o(C)$ restored
regions in (2), and is optimal through **every** further batch
of at most $h/2$ regions. The veto allowance is
$\Omega(\sqrt{C/\log C})$. All estimates concern the original
cap. They require no independence preprint.

If $|P|=\Omega(C)$ this gives a common optimality test on all
but $o(C)$ indices. If the regions overlap, points of the other
regions may already be available through $B$. No assertion of
physical disjointness is implicit. One may fix $h$ smaller to
reduce the exceptional count, or let it grow to admit coordinated
exchanges of increasing size.

## 5. Test against the essential-edge control

Apply the intrinsic version to [CriticalPackets §7](CriticalPackets.md)
with the labels opened and one region per triple $\{0,9,12\}$.
Here $p=tm=\Theta(C)$, $K=m+3p$, and the parameters of §4 work.
To leave room for a pristine cycle, take instead $\lambda=p/(4d)$, which still gives
the same asymptotic veto scale. Then $|D|\le p/4$.

Use the empty veto. At most $|D|$ long cycles meet $D$, and
$|B|=o(p)$. Choose any untouched long cycle outside $B$.
Release its triple. For the fixed guard state the cycle rank
rises by one by the gap calculation in CriticalPackets. Replacing
only the cycle selection therefore gains at least one, whereas
(3) permits at most $1/h<1$. Thus the algorithm certifies
a paid reduction. The explicit all-cycle construction there gives
a larger drop. Here just one adaptive improvement at each test
suffices. Even arbitrary new edges outside the long cycles
preserving the stated cap and boundary behaviour would not require
a common choice of improving cycle.

## 6. When deleting all regions initially loses no rank

Here is a separate control for the veto step. Let $F$ be any
connected triangle-free graph of rank $r$, and take a connected
triangle-free graph on $p$ points $y_i$, with arbitrary internal
edges subject to these conditions. Join the two graphs by one
edge through $y_1$. Give each $y_i$ a private leaf $x_i$.
The resulting cap is $C=r+p$ by the matching bound and the
choice of all leaves. Use no opening and the singleton regions
$\{y_i\}$. Deleting all regions leaves rank **exactly $C$**.
Even the full list of regions cannot improve the all-leaf maximum.

Take $h>1$, $\lambda>h$, $1\le d\le p$ satisfying (1). For
example take $p=r$ growing, $d$ as in Section 4, $h=C^{1/4}$
and $\lambda=C/d$. At step $j<d$ let $D$ consist of $j$ leaves.
Veto any further leaf $x_i$. The score falls by at least $1/h$.
Indeed from an optimum after the veto, if $y_i$ is selected,
exchange it for $x_i$ and drop its region from the list.
If $y_i$ is absent, simply add $x_i$ back. Both comparisons
are made before the veto. Thus (5) holds whatever interactions
occur among the $y_i$. After $d$ steps the deletion costs
$p+d<p+\lambda d$ and the rank on $X-D$ is precisely $C-d$.
No joint insertion of the vetoed leaves' partners was required.
The control has cheap vertices and does not model first failure.

The missing universal step is to defeat the simultaneous
obstruction in a genuine first failure. The theorem does not
deduce a supply of improving regions from edge criticality.
Its purpose is to avoid demanding many compatible improvements
before one can charge a single deletion.

[Checks](exchange_plateau.py) compare the stopping test to exact
ranks, exercise intrinsic support restoration and check the
projected matching assertion on small systems.
