# Returning the missing labels and the deleted points together

In [ActiveClearings](ActiveClearings.md) the comparison seed was
disjoint from the copied labels. We can also return the missing
labels themselves. Every such label releases its unused bonus as
well as one place. Points of the common deletion can be returned
in the same comparison.

There is a limit to what this buys. At the least failing cap,
**every fixed cover** of the seed conflicts has an overweight
selection on its own side of the cut. For the local return test
to succeed, a minimum cover must supply a matching of actual
crossing triangles at a Ramsey price. This applies before choosing
a particular extremizer for any smaller-cap problem.

## 1. One return set with variable participation

Let $G$ be four-clique-free of safe rank $C$ and order $n$.
Freeze the original triangles and bare edges as forbidden sets.
Fix a nonempty originally safe $J$, and write
$$
 r=\max\{|S-J|: S\supseteq J,\ S\text{ originally safe}\},
 \qquad D=C-r=|J|+\delta(J).
$$
Choose a deletion $K\subseteq J$ and integer bonuses $h_x\ge0$
on $J-K$, extended by zero elsewhere. Put $h(A)=\sum_{x\in A}h_x$.
The labels $X$ are the positive support. Replace each surviving
vertex $x$ by $1+h_x$ independent twins, with complete adjacency
along the edges of $G-K$. The resulting order is
$n'=n-|K|+h(J)$. Safe sets project to intrinsically safe sets
of $G-K$, and each such projection lifts with full multiplicity.
Here intrinsic safety recomputes bare edges in the indicated graph.

Let $N=N_G(J)-J$. For each $v\in N$ mark it compulsory if
$J+v$ is unsafe. Denote the compulsory set by $A$. On $N-A$ form
the graph $H$ of pairs forming a triangle with a point of $J$.
These pairs have actual tips even if all their tips are subsequently
deleted. Put $L=J\cup N$.

For $T\subseteq L-K$ safe with witnesses frozen in **all of $G-K$**, define
$$
             c(T)=|T\cap A|+\tau(H[T-A]),
$$
with vertices outside $H$ ignored and $\tau$ the minimum vertex
cover size. This is exactly the number of exterior points of $T$
one must omit to restore all of $J$ in $G$. Any new conflict
uses a restored point, so the only possible projections onto the
exterior are the stated singletons and pairs.

For a desired drop $0\le j\le C$, the following local test suffices:
$$
 \boxed{\quad c(T)\le |J-T|+h(J-T)+\delta(J)-h(J)-j
                         \qquad\text{for all such }T.\quad}          \tag{1}
$$
Equivalently
$$
             |T|+h(T)\le D-j+\alpha(H[T-A]),                       \tag{2}
$$
where the independence number is taken on $T\cap V(H)$ only.
At $j=0$ empty-label selections in the **global** output are safe
at cap $C$ anyway. Thus it suffices to test (1) on $T$ meeting
$X$ for that conclusion. We specify below where the full local
test matters.

**Proof.** For a projected safe set $S$ of the output let $T=S\cap L$.
The same forbidden sets of $G-K$ are used on $S$ and $T$.
Recomputing bare edges inside $L-K$ here would be invalid. In the original graph restore $J$ after the
$c(T)$ omissions. All points of $S$ outside $L$ remain, and all new
conflicts were tested on $L$. Thus $|S|+|J-T|-c(T)\le C-\delta(J)$.
Adding $h(T)=h(J)-h(J-T)$ proves the output cap $C-j$ by (1).
The equivalence with (2) uses $\alpha+\tau=|V|$.

In particular at $h(J)=\delta(J)$ and $j=0$, each missing point
has allowance $1+h_x$. All labels can be installed at once. The
proof uses a bound on extensions of **one** set $J$. It does not
require every subset of the labels to have additive conditional
deficit. The test runs on the closed neighbourhood, so is sufficient
even if a locally expensive selection cannot extend far outside it.

## 2. What Ramsey order forces across this cut

Assume $C$ is the least failing cap, $n>M(C)$ and $M(i)$ is the
maximum triangle-free order at independence number at most $i$,
with $M(0)=0$. The smaller-cap comparison applies to every
four-clique-free graph of intrinsic safe rank less than $C$.
Take $n'>M(C)$, as holds in particular for an order gain.
Suppose $0\le D-j<C$. Put
$$
     s=\min\{i\in[0,C]\cap\mathbb Z:
             i=C\ \text{or}\ M(i)\ge n'-M(r)\},
       \qquad e=s-(D-j).
$$
Then $e\ge j+1$ when $D<C$, since
$n'-M(r)>M(D)$ by disjoint union. When $D=C$ one has $s=C$
and $e=j$.

For **every** vertex cover $P$ of $H$, write $B=J\cup A\cup P$.
There exists an intrinsically safe $T$ in $G[B-K]$ with
$$
                    |T|+h(T)\ge D-j+e.                            \tag{3}
$$
Indeed on $G-B$ every intrinsic selection can take back $J$ in
the original graph. Thus its rank is at most $r<C$, giving
$|V(G)-B|\le M(r)$. The output over $B-K$ alone has order at least
$n'-M(r)$. Its intrinsic rank is at least $s$ by smaller-cap
comparison. Project a maximum there. Neither side needs to attain
its upper bound.

Any such $T$ is also safe with witnesses frozen in $G-K$, since
passing to the larger graph can only restore tips on those vertices. If (1)
passes on it, (2) forces at least $e$ vertices in $T\cap P$
independent in $H$. Select $I$ of exactly $e$ of them.
Then $I\cup J$ is originally safe. Indeed $I$ inherits original
safety from $T$ and no mixed conflict is left.

If $P$ is minimum, these vertices have **distinct partners**
in $V(H)-P$ along edges of $H$. For any $I'\subseteq I$,
replacing $I'$ in the cover by its outside neighbours covers
all edges since $I'$ is independent. Minimal size gives Hall's
inequalities. Each matched pair has an original tip in $J$, possibly
reused or deleted. Thus the matching crosses the cut of the
very cover that supplied $T$. Its left ends can all accompany $J$
together. In particular under the full test,
$$
 \tau(H)\ \ge\ \max\{e,\ n'-M(r)-M(D-j)\}.                        \tag{4}
$$
For the second term apply (2) on $J\cup A$ alone, which contains
no vertices of $H$, and use smaller-cap comparison there.

This is a screen on a proposed proof by local returns. If (1)
is required only for active selections, (3) still holds, but the
witness may be inactive. In that case the restricted test need
not give the matching or (4). When $D<C$ the full test cannot
beat the comparison just by counting all selected members of a
fixed cover as omissions. In particular a compulsory-only
construction then fails at first-failure order. The unresolved
case requires real savings on pairs, extra information about
extensions of the local selections, or a change of return set.


## 3. A shared deletion at both ends of every edge

Let $F$ be any finite simple graph on $m$ vertices with $p>0$
edges. Make labels $x_v$ with private leaves $d_v$. For each edge
$e=uv$ make two cells indexed by $i=0,1$. In each cell join two
ports (one per endpoint), add two nonadjacent tips $c,w$ seeing
both ports, and attach a private leaf $b$ to $w$. Join each port
to the label of its endpoint. All cell vertices are private to
that cell. There are no further edges.

The only triangles are the two per cell on the port edge, so the
graph is four-clique-free. The label spokes are bare. We have
$$
                  n=2m+10p,\qquad C=m+6p.
$$
Each label and its leaf contribute at most one. In a cell $w,b$
contribute at most one, and the ports with $c$ at most two.
All label leaves together with both ports and $b$ per cell attain
the bound. With labels indexed by $S$ required, the deficit is
exactly $2|E(F[S])|$, even if **all** the $c$ tips are required.
Take the leaves at missing labels and both tips in each cell,
adding one port when available. When both endpoints participate
neither port is available. In particular no singleton label has
positive deficit even with any subset of these tips prescribed.
Thus the additive premise of ActiveClearings (3) fails here for
every such seed and positive singleton bonus.

Take $J$ to consist of all labels and all $c$ tips. Then $r=2p$,
$\delta(J)=2p$. Delete the $c$ in cell zero of each edge, and
give $x_v$ bonus $\deg_F(v)$. The order increases by $p$.

**Local verification.** Here $N=A$ consists of the ports and
the label leaves. A missing label pays one for its leaf and one
per incident edge. If $a$ endpoints of an edge are missing, its
two cells together have at most $a$ plus the number of missing
$c$ tips in selected ports. For $a=0$ no port is available.
For $a=1$ at most two are available and one tip was deleted.
For $a=2$ at most four are available, at most three if the
surviving $c$ is selected. This pays (1) in full at $j=0$.
The original selection of leaves, ports and $b$ still works
because $w$ remains as a tip even outside $L$. This is exactly
where recomputing bare edges locally would lose a real selection.

**Optimality in this menu.** Delete any $k$ of the $c$ tips,
and let $k_v$ count deleted cells incident with $v$. For arbitrary
nonnegative bonuses on labels the output cap is at most $C$
if and only if
$$
                         h_{x_v}\le k_v\quad\text{for every }v.     \tag{5}
$$
In fact with exactly $S$ active, a deleted cell loses one place
per active endpoint, as it can use both available ports whenever
both are available, together with $b$. An intact cell loses one
place only for two active endpoints. The label pairs can always
be filled. Thus the largest lifted selection at $S$ has size
$$
 C+\sum_{v\in S}(h_{x_v}-k_v)
   -\#\{\text{intact cells with both endpoints in } S\}.
$$
Singletons prove necessity and the formula gives sufficiency.
So the optimal gain at each deletion count is exactly $k$, since
$\sum k_v=2k$. In particular the prescribed degree bonuses require
at least $p$ deletions and one per edge suffices. Larger budgets
can give larger gains.

This family has $n<2C\le M(C)$ and empty $H$. It illustrates the
joint conversion, and §2 explains why this compulsory-only example
cannot model success of the full local test at the least failing
cap. A disagreement in [SharedCompletion](SharedCompletion.md)
alone does not certify a cell or an incident loss in (5). To
apply the construction to actual nomination supports one must
still exhibit an originally safe joint return set and certify its
omissions against surviving selections. No universal order gain
is proved.

[Finite checks](participating_labels.py) use frozen local witnesses,
compare with brute temporary omissions and test the exact cell
formula. The general proofs above are on paper.
