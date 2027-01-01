# Linear simultaneous omissions from a weighted selection

In [LoadedForests](LoadedForests.md) two events may have incompatible
triggers. Here we can dispense with those events for the **payment**
question under a local sparsity hypothesis. We keep the original
contacts, allow arbitrary overlap between the initial lists, and
penalize overlap only between owners actually selected together.

At Ramsey order, in any fixed positive fraction of the graph, this
gives a simultaneous **linear** omission bill against any fixed
number of prescribed near-maxima unless triangles or certain
four-cycles concentrate. The obstruction applies to *every*
projection and every sufficiently balanced choice of the lists.
The finite inequality is elementary. The asymptotic supply of lists
uses the independence estimate assumed in [LinkSplitting](LinkSplitting.md).
We isolate that input in §3.

## 1. Finite selection inequality

Let $H$ be any simple graph on $N>0$ candidates, of maximum degree
at most $D$. Put symmetric nonnegative weights $w_{xy}$ on distinct
pairs, zero on edges, with maximum weighted degree $B$. Write
$d_H(x,y)$ for common-neighbour count, and set
$$
 P_\beta=3\,\#\{\text{triangles of }H\}
      +\sum_{\{x,y\}\notin E(H)}(1-e^{-\beta w_{xy}})d_H(x,y).
$$
The sum uses distinct unordered nonedges. For $\lambda,\beta>0$
sample an independent set $I$ with mass proportional to
$$
             \lambda^{|I|}\exp\Big(-\beta\sum_{\{x,y\}\subseteq I}w_{xy}\Big).
$$
If $m=\mathbb E|I|$, then
$$
 \boxed{\quad \log\frac{\lambda N}{(1+\lambda)m}
 \le \big[\beta B+(1+\lambda)^2D\big]\frac mN
                 +\frac{2\lambda^2}{N}P_\beta .\quad}             \tag{1}
$$
For any $a>0$ there exists an independent $J$ with
$$
 |J|\ge m-N\lambda e^{-\beta a},\qquad
             \sum_{y\in J-\{x\}}w_{xy}\le a \quad(x\in J).         \tag{2}
$$
Indeed, conditioned on all other sites, the probability of an
occupied site with load above $a$ is at most $\lambda e^{-\beta a}$.
Delete such sites and average.

**Proof of (1).** At $v$ fix the configuration $A$ outside its
closed neighbourhood. Give each neighbour $x$ activity
$u_x=\lambda\exp(-\beta\sum_{y\in A} w_{xy})$ if it has no neighbour
in $A$, and zero otherwise. The activity $u_v$ uses the same formula
and is positive. Let $Z$ be the partition sum on the open
neighbourhood with these activities and the original pair penalties.
Conditional occupation of $v$ has probability
$$
 \frac{u_v}{Z+u_v}\ \ge\ \frac{\lambda}{1+\lambda}
       \exp\Big(-\beta\sum_{y\in A}w_{vy}-\sum_{x\in N_H(v)}u_x\Big),
$$
since $1\le Z\le\exp(\sum_x u_x)$.

To charge the second sum, work first in the law defining $Z$.
For neighbours $x,y$ set $c_{xy}=1$ on edges and
$c_{xy}=1-e^{-\beta w_{xy}}$ otherwise. Given the other occupied
neighbours $Q$, the odds at $x$ are
$u_x\prod_{y\in Q}(1-c_{xy})$. The probability is at least these
odds divided by $1+\lambda$. Using the product lower bound
$1-\sum_{y\in Q}c_{xy}$ and each marginal at most $\lambda$ gives
$$
 \sum_x u_x\le (1+\lambda)\mathbb E_Z |Q_{\rm all}|
              +2\lambda^2\!\!\sum_{\{x,y\}\subseteq N_H(v)} c_{xy},
$$
where $Q_{\rm all}$ denotes the full occupied neighbourhood.
Restoring the option of occupying $v$ shrinks that expectation
by a factor $Z/(Z+u_v)\ge1/(1+\lambda)$. Average over $A$ and
uniform $v$. The mean occupied neighbour count is at most $Dm/N$,
the mean exterior weight at most $Bm/N$, and the pair sums total
$P_\beta$. Jensen's inequality for the exponential proves (1).

## 2. Using the actual blockers

Safety in a four-clique-free graph $G$ excludes original bare edges
and triangles. Take safe bases $T_1,\ldots,T_h$, possibly overlapping,
and candidates $X$ outside them. On each base give every $x\in X$
a list of $k$ disjoint blockers, each a bare neighbour or two base
points completing a triangle with $x$. Let $L_i(x)$ be the union
of its listed points on $T_i$. Suppose each point occurs in at most
$R$ lists on each base.

Take **any** $H\subseteq G[X]$ containing every original bare edge
in $X$ and at least one edge of every triangle in $X$. On nonedges set
$$
              w_{xy}=\frac1k\sum_{i=1}^h |L_i(x)\cap L_i(y)|.
$$
Thus $B\le 2hR$. For $J$ in (2) with $a=1/2$ discard at each
owner every blocker touching any other selected owner's list on
that base. At least $k/2$ remain per owner per base, disjoint
across owners there. $J$ is originally safe. For **every** $U\subseteq J$
and every $i$,
$$
 p_i(U):=\min\{|A|: A\subseteq T_i,\ (T_i-A)\cup U\text{ safe}\}
                 \ \ge\ (k/2)|U|.                                \tag{3}
$$
Even if $H$ drops marked edges, each listed blocker is still a
forbidden clique with its owner in $G$. No simultaneous extension
across different bases is asserted.

## 3. At Ramsey order

Let $G$ have rank $C$ and $n>M(C)$ at the least failing cap,
where $M(C)$ is maximum triangle-free order at independence
number at most $C$. Write $l=\log C$, $t=\log l$.
Then $n=\Theta(C^2/l)$ and $\Delta(G)\le C$ by neighbourhood
safety and the [smaller-cap bound](LoadedForests.md#3-finite-test-and-scale).

Fix a positive regional fraction and $h$. For any safe bases of
sufficiently small fixed fractional deficit and any such region
there is $X$ of order $N=\Omega(n)$ in that region with
$$
                  k=\Theta(l/t),\qquad R=O(C/t).                   \tag{4}
$$
For clarity, the only additional input is the near-maximum blocker
bound [LinkSplitting (1)](LinkSplitting.md#1-a-finite-sampling-rule),
which relies on the preprint cited there. After excluding up to
$\xi C$ points of a base, all but a sufficiently small fixed
fraction of outsiders have a packing of at least $4k$ blockers
there, for suitable $\xi,k$. Allow slack for the initial deficit.
Apply this to the final saturated set in the
[greedy construction](RequestGraph.md#2-selecting-the-labels).
On each base store $k$ disjoint blockers avoiding points already
used $R=\lceil 2kn/(\xi C)\rceil$ times. At most $\xi C$ points
saturate. For any failure the fewer than $2k$ attempted points
hit every blocker outside the final saturated set. Thus failures
are exceptional. Remove them across all bases and remove the bases.
This also allows a small common preliminary deletion on the bases
and an arbitrary constant fraction of candidates provided a fixed
positive fraction remains. All surviving contacts are measured in $G$.

**Dichotomy.** Fix any $\gamma>0$. For any lists satisfying (4)
on such a positive fraction and any permitted $H$, put
$\beta=\gamma t$. If
$$
                   P_\beta\le NC^2/l^\gamma,                      \tag{5}
$$
there is a single originally safe $J$ of size $\Theta(Ct/l)$
with (3). In particular $p_i(J)-|J|=\Omega(C)$ simultaneously.
Taking $H=G[X]$ also gives independence when (5) holds there.

Indeed set $\lambda=l^{\gamma/4}/C$. The last term of (1) is
$o(1)$ and the bracket is $O(C)$. If $m/N\le c t/C$, the left
side is at least $(\gamma/4)t-O(\log t)$, impossible for sufficiently
small constant $c$. The loss in (2) is at most $N/(Cl^{\gamma/4})$.
Trim to the stated size and use (4).

**What failure costs.** In the absence of this payment, every such
choice violates (5). In particular, for each fixed $\gamma>0$
either $H$ has more than $NC^2/(6l^\gamma)$ triangles or
$$
 \sum_i\sum_{z\in T_i}
 \sum_{\substack{\{x,y\}\notin E(H)\\ z\in L_i(x)\cap L_i(y)}}
             d_H(x,y) > \frac{kNC^2}{2\beta l^\gamma}.            \tag{6}
$$
This follows from $1-e^{-u}\le u$. Each summand counts four-cycles
$z,x,v,y,z$ in the original graph, with the opposite point $v$
in $X$. Chords are allowed. A cycle can be charged once for each
base containing that listed point. The total number of indexed
pairs before counting $v$ is at most $hkNR$, so in the second
case the mean common-neighbour count is $\Omega(C/l^\gamma)$.
Both the shared point and the two edges to $v$ must occur in
the same assignment. The test is hereditary on positive-density
subregions with lists restricted there.

## 4. A covering by small dense regions in the original graph

There is a consequence with **no lists in the obstruction**.
For any fixed $\epsilon,\rho>0$ choose the initial deficit tolerance
sufficiently small. Either there is a selection as in §3, with
linear simultaneous net payment, or disjoint regions of at most
$2C$ vertices each cover at least $(1-\epsilon)n$ vertices of
$G$. In every region the induced graph has minimum degree at least
$$
                            C/(\log C)^\rho.                       \tag{7}
$$
More generally the same alternative holds inside any prescribed
candidate domain with at most $\epsilon n$ uncovered, using any
one graph of original edges on it meeting every original forbidden
clique there. The selection in that case is independent in this
graph. With all original edges it is independent in $G$.

To prove this take $\gamma=\rho/2$. While at least $\epsilon n$
candidates remain, apply §3 there with $H$ the restriction of the
chosen graph to the successful candidates. If the triangle count
exceeds the threshold before (6), some open neighbourhood in $H$
spans more than $C^2/(2l^\gamma)$ edges, by counting each triangle
at its three points.

Otherwise use (6). For each indexed point let $A$ be its users
and write $d_A(v)=|N_H(v)\cap A|$. The total of $|A|$ is at most
$2hkN$. Counting also pairs that are edges only increases the
left side of (6). Thus for some nonempty $A$,
$$
              \sum_v d_A(v)^2 > |A|C^2/(2h\beta l^\gamma).
$$
Take $Q$ to be the $C$ largest entries (all if fewer), with sum
$S$. The squares on $Q$ sum to at most $|A|S$. Each remaining
entry is at most $S/C$ and all entries sum to at most $C|A|$.
Therefore $S>C^2/(4h\beta l^\gamma)$. The union $A\cup Q$ has
at most $2C$ vertices since $A$ lies in an original neighbourhood.
It spans at least $S/2$ edges even with double counting.

In either case the resulting set has more than $2C^2/l^\rho$
edges for large $C$. Peel points of current degree below (7).
The entire peeling could remove at most $2C^2/l^\rho$ edges,
so a nonempty induced region survives. Set it aside and repeat.
All constants are uniform for the fixed remaining fraction.
In particular if the uncovered set is nontrivial at the prescribed
scale the same test still applies there, without requiring any
consistency between the successive lists.

For a triangle-free chosen graph this forces a covering by dense
triangle-free regions. For a general projection it explains why a
locally sparse residual alone cannot prove the payment. The graph
must still hit the original forbidden cliques on the candidates.
Also (3) controls insertions into the given bases. It does not
guarantee a high-rank extension through $J$ in the whole graph or
a cap-preserving order gain.

[Finite checks](weighted_owners.py) sum the law exactly up to
floating-point evaluation on small instances and test all subsets
of the retained owners against the original graph.
