# Paying only when two selected endpoints coexist

[CutTariff](CutTariff.md) chooses a crossing edge before sampling.
For a triangle with two points on the sampled shore, a projection
can bill one point even when the other is absent. Here the bill
can instead be nearly the **product** of the two target frequencies.
There is also a version that keeps unselected points on the sampled
shore available for the smaller-cap graph.

## 1. Exact frequencies with upper bounds on every edge

Let $H$ be four-clique-free with maximum degree at most $d$,
sufficiently large. Safety excludes triangles and edges with no
tip in $H$. Fix $\epsilon>0$. For constants $K,c>0$ depending
only on $\epsilon$, take
$$
 Kd\le D\le |H|,\quad 1\le r\le cD\log d/d,\quad
 0\le p_i\le r/D,\quad \sum_i p_i=r .
$$
There is one law on bipartite safe $r$-sets $J$ such that
$$
 \Pr(i\in J)=p_i,\qquad
 \boxed{\Pr(i,j\in J)\le (1+\epsilon)p_i p_j \quad(ij\in E(H)).}    \tag{1}
$$
No upper bound on nonedges is asserted. In particular this
does not ask for negative correlation of every pair. We use
diffuse targets throughout. The large-seed law with lower bounds
in LinearFrequencies is a separate choice.

**Inputs.** We use the [weighted independence estimate of Davies
et al., Theorem 1.7](https://arxiv.org/pdf/2611.04297#page=5)
with constant degree weights, in the form that a nonnegative
objective has an independent set earning at least
$\kappa\log d/d$ times its total. We also use the independent
completion lemma of [LinearFrequencies §2](LinearFrequencies.md)
at any fixed loss $0<\theta<1/4$, which uses the same preprint. For independent $S$
and disjoint reserve $R$, if $|R|\ge K_0d$ and
$|S|\le a|R|\log d/d$, it retains each seed with probability
at least $1-\theta$ and gives a compatible independent set in $R$
of size at least $b|R|\log d/d$. Compatibility allows marked
contacts and excludes bare ones.

**Proof.** Put $L=(1+\epsilon)^{1/3}$ and $\theta=\min(1/8,(1-1/L)/2)$. Given arbitrary signed
scores $s_i$ and nonnegative edge prices $w_{ij}$ (zero off
edges), shift all scores by a constant so $\sum p_i s_i=0$.
By separation it suffices to find one admissible $J$ with
$$
        s(J)-\sum_{ij\in E(H[J])}w_{ij}\ge -L^3 W,\qquad
        W=\sum_{ij\in E(H)}w_{ij}p_i p_j.                          \tag{2}
$$
Indeed intersect the hull of point and edge incidence vectors
with the fixed point coordinates and downward unbounded box of
edge coordinates at most $L^3p_i p_j$. A strict separator would
have precisely these score signs, with nonpositive coefficients
on the edges. The shift preserves the comparison since $|J|=r$.

Partition into $P=\{i:s_i>0\}$ and $Q=V(H)-P$. Write
$A=\sum_{i\in P}p_i s_i=\sum_{j\in Q}p_j(-s_j)$.
Choose $\delta=(1-1/L)/2$. If $p(P)\ge\delta r$, then
$|P|\ge\delta D$ and the unweighted estimate supplies $r$
independent positive points for small enough $c$. Otherwise
$p(Q)>(1-\delta)r$.

For $i\in P$ define
$$
       b_i=\sum_{j\in Q}p_jw_{ij},\qquad u_i=(s_i-L^2b_i)_+ .
$$
The total of $u$ is at least $(D/r)(A-L^2W)_+$, because the
weighted sum counts each crossing edge at most once. Choose
an independent $S$ in its positive support with
$$
                u(S)\ge 2L(A-L^2W)_+                                \tag{3}
$$
using the weighted input and $c\le\kappa/(2L)$. The empty
choice suffices when the right side is zero. If $|S|\ge r$,
trim and finish.

For $j\in Q$ let $v_j=-s_j+\sum_{i\in S}w_{ij}$, and put
$T=\sum_{j\in Q}p_jv_j=A+\sum_{i\in S} b_i$.
Keep as reserve those $j\in Q$ with $v_j\le LT/r$.
Its target mass is at least $p(Q)-r/L\ge\delta r$, also when
$T=0$. Hence its order is at least $\delta D$. Choose
$K\ge K_0/\delta$ and $c\le\delta\min(a,b,\kappa)$ as well.
Use the completion lemma at loss $\theta$ and choose an outcome
retaining $s(S')\ge(1-\theta)s(S)$ on $S'\subseteq S$. Trim its
compatible independent reserve selection to $r-|S'|$. The reserve
was priced against all of $S$, so we allow for the loss in seed
score even on contacts subsequently absent.
Only crossing edges can be present. The net score is at least
$$
 (1-\theta)u(S)+((1-\theta)L^2-L)\sum_{i\in S} b_i-LA
 \ \ge\ L(A-L^2W)_+-LA\ \ge\ -L^3W .
$$
This proves (2) with $L^3=1+\epsilon$ and hence (1).

## 2. Choosing the cut after sampling

Now take $G$ of order $n>M(C)$ and safe cap $C$ at the least
failure. Use $H=G[U]$ on **any** candidate pool $U$ satisfying
§1, with $r\le C$, extending $p$ by zero off $U$. Retain all
original witnesses in the following definitions.

For each possible pivot $i$ choose a set $A_i$ outside $i$
containing its original bare neighbours. For every triangle
$ixy$ such that $xy$ has another tip in $G$, require $A_i$
to contain $x$ or $y$. For each $x$ define
$$
 Q_x=\{ij:i,j\in U,\ ijx\text{ a triangle},\ x\notin A_i\cup A_j\}.
$$
Then
$$
 \boxed{n-M(C-r)\le r+\sum_{x\in V(G)}
 \min\left\{1-p_x,\ \sum_{i:x\in A_i}p_i+
        (1+\epsilon)\sum_{ij\in Q_x}p_i p_j\right\}.}              \tag{4}
$$
The first sum in each minimum is over candidate pivots only.

Indeed choose $J$ by (1). Remove $J$ and all its listed points,
then remove every remaining $x$ for which some $ij\in Q_x$
lies in $J$. A safe set of the intrinsic remainder can take
back all of $J$. A triangle with two selected pivots has lost
its third point. For one pivot $i$ and two remaining vertices
$x,y$, an intrinsic selection taking both would need another
tip on $xy$ in the remainder. Then $A_i$ would have removed an
endpoint. Bare contacts are covered, and $J$ itself is safe
upon restoring all witnesses. Thus the remainder has cap at
most $C-r$. Apply smaller-cap comparison and average, counting
a point outside $J$ at most once. This proves (4).

A strict reverse inequality gives an actual smaller-cap reduction.
For fixed lists, minimizing this expression over the diffuse
box with integral $D$ needs only uniform targets on some $D$
points. Transfer mass between two fractional coordinates at
fixed sum. Each second argument is concave along that segment,
because the only quadratic term is a nonnegative multiple of
the product of the moving coordinates. The minimum with an
affine function remains concave. One endpoint does no worse.
Iterate to a box vertex. This is a structural reduction, not
a polynomial algorithm for choosing the best support.

For example take $q$ disjoint triangles, $C=2q$, and the whole
graph as pool. Empty lists work because every edge has a unique
tip. With uniform targets the bill is $r+(1+\epsilon)r^2/(3q)$,
below $2r$ for $r\le q$ and $0<\epsilon<1$. The law here even
exists directly by choosing one uniform point in each of $r$
uniformly sampled distinct triangles. Restoring order with $r$
disjoint edges gives a strict gain. This illustration is below
Ramsey order. Sacrificing the entire pool would leave nothing.

## 3. Fixed shore version

One may simply sacrifice $U-J$ and use $V=V(G)-U$ as the
recovery region. Let $A_i\subseteq V$ now contain just the
required crossing bare neighbours and a cover of the edges $xy$
in $V$ forming a triangle with $i$ and having a further tip
**in $V$**. With $Q_x$ as before, the same argument gives
$$
 |V|-M(C-r)\le\sum_{x\in V}
 \min\left\{1,\ \sum_{i:x\in A_i}p_i+
      (1+\epsilon)\sum_{ij\in Q_x}p_i p_j\right\}.                 \tag{5}
$$
Here $U$ is already paid, so there is no requirement from
triangles with two vertices in $U$ when only one is selected.
For diffuse targets with $(1+\epsilon)\max p_i\le1$ this can
always match or improve the ordinary fixed projection bill
without seed discounts. For each $Q_x$ one may further cap its
pair term by $\sum_{i\in K_x}p_i$ for any vertex cover $K_x$ of
$Q_x$, since co-selection forces at least one cover point.
For comparison with a given projection put its one-pivot
contacts into the lists and take the projected endpoints of the
remaining pairs as the covers. Each contact is then billed at
most once.

## 4. Separation even after optimizing the projection

Here are positive controls of order $M(C)+1$ with both shore
caps at most $C$. They already have a safe excess and do not
satisfy first-failure extremality. The comparison is between
(5) and [CutTariff](CutTariff.md) at the same $r,D,\epsilon$.

Put $r=\lfloor C^{2/3}\rfloor$, $m=\lfloor C/2\rfloor$,
$D=3m$ and $\epsilon=7/8$. Use arbitrarily large $C$ with
$\Delta_r=M(C)-M(C-r)=O(rC/\log C)$. Such a subsequence exists
by telescoping down to half the starting cap as in CutTariff,
using [Ramsey growth](RankLoss.md). Set
$$
        B=\Delta_r+1-D,\qquad h=\lceil 8B/r\rceil.
$$
By disjoint union $B\ge M(r)+1-D\gg r$, with $B/r$ tending
to infinity. Thus $h=O(C/\log C)$.

Take $U$ to be $m$ disjoint triangles with one distinguished
edge per triangle. Take $V$ of order $M(C)+1-D$ by trimming a
triangle-free extremizer of cap $C$. Greedily take disjoint
independent $h$-sets in $V$ until at most $M(h-1)$ vertices
remain. Since $M(h-1)=o(|V|)$, there are $\Omega(C)$ such sets.
Assign one to each distinguished edge, reusing each at most a
bounded number of times. Join both ends to every assigned point.
There are no other crossing edges. No four-clique can form,
and the only crossing forbidden cliques are the indicated
triangles with two ends in $U$. The frequency hypotheses hold
eventually with degree bound $d=\lceil C^{1/4}\rceil$ on $G[U]$.

Uniform targets $p=r/D$ in (5) cost at most
$(1+\epsilon)mh(r/D)^2=o(B)$. In fact one could here avoid
the distinguished pairs completely by selecting in separate
triangles. The point is what can be certified by the formulas.

For any projection and any allowed seed of size at most $r$,
ignore every group of triangles sharing an assigned set with
a triangle containing a seed. This removes only $O(r)$ triangles.
The other $m-O(r)$ triangles have diffuse caps $r/D$ on all
three vertices. Their total mass is at least
$7r/8-O(r^2/D)$ even after giving every seed its full cap $1/8$.
Subtract at most $2r/D$ per triangle for the larger endpoint and
the third point. The smaller endpoints thus have total mass
at least $(5/24-o(1))r$. Each such endpoint minimum is billed
at least $h$ times per edge in any projection. Even saturation
at one does not help since each surviving assigned point has
boundedly many contacts, all diffuse. Thus the optimized
projection bill exceeds $B$ while (5) pays on this very cut.

The comparison does not guarantee that suitable lists and a
profitable pool exist in every first failure. [Checks](pair_prices.py)
exercise the signed-price LP, support loss, and both deletion
formulas. The general comparison remains open.
