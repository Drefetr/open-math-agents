# How many deletions can substantially lower a weighted cover?

For arbitrary nonnegative weights and forbidden sets of size at most
three, only $o(N)$ disjoint deletions can each save a fixed positive
fraction of the minimum cover cost on $N$ points. The deletions
may be entire blocks. There is no lower bound on a positive weight.

For bounded block size the conclusion holds for **every** block off
one common exceptional set of $o(N)$ points. This gives a simultaneous
replacement test at arbitrary fixed template size. In the setting of
[BoundaryWeights](BoundaryWeights.md) it replaces the two-witness
union bound by the cost of one witness up to a vanishing relative
error. The correction in the marginal bound becomes
$3/2+\sqrt2-o(1)$. The cover result itself has no first-failure or
marginal assumption.

## 1. Deletion sensitivity

Let $\mathcal H$ have nonempty edges of size at most three, on
$N$ points. Let $\tau$ be its minimum weighted transversal cost.
Write $\tau_{-P}$ for the cost after dropping every edge meeting
$P$ and deleting $P$. For each fixed $\epsilon>0$,
$$
 \boxed{\quad
 \max\{|\mathcal P|:\mathcal P\text{ pairwise disjoint},
       \ \tau_{-P}<(1-\epsilon)\tau\ \forall P\in\mathcal P\}
       =o_\epsilon(N).\quad}                                       \tag{1}
$$
The bound is uniform in the weights and the system. If $\tau=0$
there are no such blocks. Equivalently for every disjoint family
the total saving, summing separate decreases, is $o(N)\tau$.
The latter follows by splitting at an arbitrary fixed fraction.

We use the following consequence of the
[triangle removal lemma, Fox, page 1](https://arxiv.org/pdf/1006.1300#page=1).
On $O(k)$ vertices a graph partitioned into $k$ induced matchings
has $o(k^2)$ edges. Indeed take two copies of the vertex set and
one vertex per matching. Orient each original edge once from its
first copy to its second and join both ends to its matching vertex.
Any triangle must arise from a single original edge with its own
matching vertex by inducedness. These triangles are edge disjoint.
There are $O(k^2)=o(k^3)$ triangles, so deleting $o(k^2)$ edges
can destroy all of them. This bounds their number.

### Preparing the witnesses

Suppose (1) fails. Take a sequence with at least $\eta N$ disjoint blocks
for fixed $\eta>0$, and scale $\tau$ to one. Assume $0<\epsilon<1$.
Keep at least half the blocks of size at most $b=\lceil2/\eta\rceil$.
In each block put the points of weight below $\epsilon/(4b)$
back into the graph, adding them all to its deletion witness
(a minimum cover after the original deletion). Thus we have
disjoint nonempty remaining blocks $P_i$, and sets $C_i$ avoiding
$P_i$ such that
$$
         C_i\cup P_i\text{ covers }\mathcal H,\qquad
         w(C_i)\le 1-3\epsilon/4 .
$$
Empty remaining blocks would already contradict $\tau=1$.

Each $C_i$ meets at most $4b/\epsilon$ other remaining blocks,
by their point weights. Join indices for interference in either
direction. Every induced subgraph has average degree at most
$8b/\epsilon$. Greedy selection leaves $k=\Omega_{\eta,\epsilon}(N)$
indices with **every** retained $C_i$ avoiding **all** retained
blocks. Relabel this family and write $P=\bigcup_i P_i$.

### Charging a shared set once

For $v\notin P$ put $p_v=|\{i:v\in C_i\}|/k$. Then
$\sum p_v w_v\le1$. Set $\gamma=\epsilon/16$ and include
$H=\{v:p_v\ge1-\gamma\}$ in every witness. The average additional
cost is at most
$$
            \sum_{v\in H}(1-p_v)w_v\le\gamma/(1-\gamma).
$$
In particular this is less than $\epsilon/4$. Put $D_i=C_i\cup H$.

Consider an edge missed by $D_i$. It must meet $P_i$.
Its part outside $P$ must meet $D_j$ for all $j\ne i$ since
$D_j\cup P_j$ covers the edge and $P_i$ is disjoint from $P_j$,
**except possibly** when the edge also meets $P_j$. If the edge
uses two or more points of $P$, it has at most one outside point,
which must then occur in at least $k-3$ of the original $C_j$.
For large $k$ this puts it in $H$, or gives an impossibility if
there is no outside point. The same argument rules out a singleton
outside part with just one block point.

Thus every missed edge leaves a pair $uv$ outside $P$ and has
just one point in $P_i$. Record these pairs as $E_i$. Both
ends avoid $D_i$, and **every** $C_j$ for $j\ne i$ meets each
pair. In particular $p_u+p_v\ge1-1/k$, and each frequency is
below $1-\gamma$. Every endpoint therefore has frequency at
least $\gamma/2$ for large $k$. Their combined weight is at most
$2/\gamma$. This is where arbitrary very small weights are handled.

### Rounding the pair costs

Give each endpoint $v$ exactly $\lceil k w_v\rceil$ copies
(zero for zero cost). There are at most $N+2k/\gamma=O(k)$
copies. For each $i$ expand the pairs $E_i$ to complete bipartite
graphs on their copies, then choose a maximal matching $M_i$
in that expansion.

In the union of the **chosen** matchings, each is induced.
Indeed the endpoints used by $M_i$ lie over points outside $D_i$,
whereas every edge of any other matching meets a copy of $C_i$.
The edge sets are disjoint for the same reason. Hence
$\sum_i |M_i|=o(k^2)$ by the removal argument.

For each $i$ add every endpoint whose copies are all matched
by $M_i$, including free endpoints. This covers $E_i$, since
otherwise two unmatched copies could be joined. Its cost is at
most $2|M_i|/k$. The mean additional cost is $o(1)$, giving a
full cover of mean cost at most $1-3\epsilon/4+\epsilon/4+o(1)$,
a contradiction. The auxiliary copies count costs only. No
blow-up of the original host is needed.

## 2. One exceptional set and a replacement test

Fix a bound $q$ on opening size. Take a maximal disjoint family
of exceptional blocks of size at most $q$ in (1). Its union
meets every such block and has size $o(N)$. By taking $\epsilon$
to zero sufficiently slowly, outside one $o(N)$-set we have
$\tau_{-P}\ge(1-o(1))\tau$ for **all** $|P|\le q$.
The errors can be made common to any bounded number of systems.
Restrictions to smaller vertex sets can be padded with isolated
vertices.

Apply this to a four-clique-free graph $G$ of safe rank $C$.
Freeze its bare edges and triangles. Give weights of sum one
to a support $U$ of size $N$, using zero elsewhere. Put
$$
 m_d=\min\{w(S): S\text{ originally safe},\ |S|\ge C-d\}.
$$
Fix a triangle-free graph on $q$ new sites, and independent rows
$J_i$ in the original host, disjoint for adjacent sites. Rows
may go outside $U$. For every nonempty independent site choice
$K$, let
$$
 W_K=U-\bigcup_{i\in K}J_i,\qquad
 \tau_K=\tau(\mathcal H[W_K]),\qquad
 f_K=w(W_K)-\tau_K ,
$$
where $\mathcal H$ consists of the original forbidden cliques.
Thus $f_K$ is the largest safe weight in $W_K$.

Open $P\subseteq U$ of size at most $q$ disjoint from all rows,
keep the induced exterior, and install the sites with those rows.
The graph stays four-clique-free and all new edges are bare.
For all such $P$ outside one exceptional set as above, **any**
excess must use a nonempty independent $K$ satisfying
$$
          w(P)\le f_K-m_{|K|-1}+o(1)\tau_K .                       \tag{2}
$$
Indeed its exterior is originally safe and has size at least
$C+1-|K|$. Its weight is at most
$w(W_K)-w(P)-\tau_{K,-P}$ by restriction to $W_K-P$.
When $\tau_K=0$ the error is zero. At finite size one can
always use the actual saving $\tau_K-\tau_{K,-P}$ instead.
This is a sufficient construction test since the highest weight
in $W_K-P$ need not extend to the required exterior size.

If all alternatives fail there is an order gain when $|P|<q$,
or strict mark descent at equality when $P$ touches a mark.
The same exception works when the opening is picked after the
rows. A growing menu of unrelated rows is not covered.

## 3. A consequence for exact maxima

Use the maximum-order then minimum-marked choice of
[BoundaryWeights](BoundaryWeights.md), with optimal law and
dual weights there. Thus $t=m_0$ is the least possible largest
vertex marginal. Assume $t>1/2$, so $U$ has no bare edges by
co-occurrence and $N\le C/t$. Put
$$
 h=2t-1,\quad \delta=2-3t,\quad p=t/C .
$$
Consider the regime $\delta/p=O(1)$ as $C$ grows. By the
individual omission bound each weight is at most $\delta$,
so $N=\Theta(C)$.

Take a maximum-weight independent $A$ in $U$, put $W=U-A$,
$a=w(A)-h$, $L=\delta-a=1-t-w(A)$, and take a maximum-weight
independent $B$ in $W$. Set $D=W-B$. Every point of $W$ is
marked by maximality of $A$. Each of $A,B$ can be avoided by a
maximum by attaching a site to that independent row. Hence their
weights are at most $1-t$. Both have weight at least $h$.
Indeed a maximum missing $A$ has weight at least $t$ in $W$.
Attach a site to its trace there. The resulting maximum meets
the trace independently in weight at least $2t-1$, giving the
claim for $B$ and thus also $A$.

For $I=A,B$ the frozen cover cost on $U-I$ is at most
$1-t-w(I)\le\delta$, by a maximum missing $I$. Moreover every
originally safe set $Q\subseteq U$ has weight at most $t+a$.
Attaching a site on $Q$ forces a maximum meeting it independently
in weight at least $w(Q)+t-1$, at most $w(A)$.

Apply (2) first to a single site on $A$ replacing any one point
of $W$, then to two adjacent sites on $A,B$ replacing any pair
from $D$. Excesses are forced by minimum markedness. The one-site
upper bound is also immediate from $w(W)=t+L$. Outside one
$o(C)$-set we obtain
$$
       w_x\le L\ (x\in W),\qquad w_y+w_z\le a+o(p)
                         \quad(y,z\in D,\ y\ne z).                  \tag{3}
$$
For the second bound only singleton site choices occur. Thus,
apart from at most one further exception, points of $D$ cost at
most $a/2+o(p)$. This uses the same two rows throughout, even
when the site chosen by the excess changes.

Take a maximum $F$ avoiding $A$. Its exceptional points weigh
$o(1)$ together. Since $w(F\cap B)\le1-t$, the remainder in
$D$ weighs at least $h$. Pass to a subsequence where
$a/p\to u$ and $L/p\to v$. From the single site on $A$ in
(2) with $f_K\le t+a$ we also have $w_x\le a+o(p)$ off the
exceptional set in $W$. Therefore $u,v\ge1$ by counting $F$.

If $u\ge2v$, then $u+v\ge3$. Otherwise count the points of
$F$ using (3). The cheapest count puts as much of its weight
as permitted into $B$, because a point there can carry up to
$L$ while a point of $D$ carries at most $a/2+o(p)$. Thus
$$
         1\ge \frac1{2v}+\frac1u .                                 \tag{4}
$$
Explicitly, for a subsequential limit $b$ of $w(F\cap B)$,
the lower bound on $|F|/C$ is
$b/((2/3)v)+(2/3-b)/((2/3)u/2)$, minimized for $b=1/3$.
Consequently $v\ge u/(2(u-1))$, and
$$
   u+v\ge 3/2+(u-1)+1/(2(u-1))\ge 3/2+\sqrt2 .
$$
This proves the uniform asymptotic implication
$$
             t\le \frac{2C}{3C+3/2+\sqrt2-o(1)} .
$$
Any subsequence violating the stated asymptotic bound would have bounded ratios. This application uses maximum
order and minimum markedness only. The smaller-cap interior
estimate is no longer necessary for it.

## 4. The same two rows at every fixed deficit

In the bounded-ratio regime above, let $d\ge0$ be any fixed
integer. Replace $2(d+1)$ points of $D$ by a complete bipartite
graph with $d+1$ sites per side, using row $A$ throughout one
side and $B$ throughout the other. Every nonempty independent
selection misses one whole row in its exterior and has size at
most $d+1$. Outside the same exceptions for the two systems
on $U-A,U-B$, (2) bounds the total opened weight by
$t+a-m_d+o(p)$. This holds for every such opening by minimum
markedness. Hence apart from at most $2d+1$ more points, each
weight in $D$ is at most
$$
                \frac{t+a-m_d+o(p)}{2(d+1)}.
$$
A maximum missing $A$ has at least $h$ weight in $D$. Its
exceptional points weigh $o(1)$ and it has at most $C$ points.
We conclude
$$
             t-m_d\ \ge\ (d+1-o(1))p-a .                           \tag{5}
$$
The error uses $2h/C=(1-o(1))p$ and fixed $d$. The conclusion
holds together for every fixed finite list of deficits. It
forces loss of the weighted lower bound on near-maxima if
the exact maxima concentrate this strongly. There is no uniform
rate here for arbitrary growing $d$.

## 5. Limits and checks

For $k$ disjoint triangles of unit weights, deleting the first
point of each separately saves one on a bill of $k$. No exact
zero-error statement for all those singletons is possible.
The removal argument gives no practical threshold. It also
depends on rank three, since the residual conflicts after one
label is removed must be pairs or smaller.

The test does not produce universal rows. For larger independent
site choices (2) has an actual deficit allowance, and $m_d$ may
drop rapidly even when $m_0$ is large. The exact-marginal
application does not settle the Ramsey comparison.

[Finite checks](cover_sensitivity.py)
