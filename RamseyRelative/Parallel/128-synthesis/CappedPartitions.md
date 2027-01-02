# Short paths with no shared external tips

A single vertex of a tiny part could exhaust the path budget in
[PartitionPrice](PartitionPrice.md). We can change the optimization
before choosing the partition. This yields the following conclusion
at any sufficiently large least failing cap $C$, with $n>M(C)$.

Fix $0<\epsilon<1/4$ and $0<\beta<1$, and put $t=\lfloor n^\beta\rfloor$.
After at most $\epsilon n$ preliminary deletions there is one
compatible partition whose large parts cover at least
$(1-2\epsilon)n$ vertices. In each large part the following hold.

* Delete **any** $d\le t/64$ further vertices anywhere. Except
  for fewer than $16d$ surviving points if $d>0$ (none if $d=0$),
  every pair is within $O_{\epsilon,\beta}(\log\log n)$ steps
  using surviving witnesses. The exception set is common to all pairs.
* Given two sets of size $a\le t$ in a large part, we can connect
  them by $\Omega_{\epsilon,\beta}(a/\log\log n)$ short paths
  with disjoint physical resources across paths. This includes
  **all tips outside the part** and both endpoints of every
  witnessing spine. The next two sets and even their large part
  can be chosen after seeing the preceding paths.

Here compatible means that any intrinsic safe selections in the
parts are jointly safe in the original graph. Safety excludes
triangles and edges with no common neighbour in the relevant graph.
Steps are as in PartitionPrice §4. A step uses an originally bare
edge, an edge with a surviving tip in another part, or two tips
of a surviving edge in the same part. The last step can be walked
in two original edges. Thus ordinary paths in the original graph
also follow. The theorem is about connectivity, not the safety
of the union of the paths.

## 1. Limiting the price of a lost witness

Use the notation and prices of [PartitionPrice §§1–2](PartitionPrice.md).
In the partition credit replace $f(x)=\sqrt{x\log(e^2+x)}$ by
$$
 g(x)=\min\{x f(t)/t,f(x)\},\qquad
 w_R=1+\tau g(|R|)/|R|,\qquad w_*=1+\tau f(t)/t .
$$
Since $g(n)=f(n)$ and $g\le f$, the entire initial budget is
unchanged. In particular maximize
$$
 \lambda(C-s(H))+\mu(e_2(G)-e_2(H))
 +\tau\left(\sum_R g(|R|)-f(n)\right)-|Z|
$$
over compatible partitions of $H=G-Z$, breaking ties by fewer
deletions. Here $s$ is intrinsic rank and $e_2$ counts edges
with at least two common neighbours. Use the same small positive
prices $\lambda,\tau=\Theta_\epsilon(n/C)$ and
$\mu=\Theta_\epsilon(1/C)$ as there. The bound
$\sum_R f(|R|)\le KC$ still holds by compatibility, independently
of the objective. Thus $|Z|\le\epsilon n$ and parts of size at
least $\delta n$ cover the asserted order for some fixed
$\delta=\delta(\epsilon)>0$. These are the large parts.
The argument uses classical triangle-free Ramsey growth only.

Let $D$ be any further deletion and refine the remaining parts
compatibly. In each split part whose largest child has size at
least $t$, count all other children in a list $\mathcal A$.
Then
$$
 \sum_R w_R|D\cap R|\ \ge\
 \lambda(s(H)-s(H-D))+\mu(e_2(H)-e_2(H-D))
       +\tfrac{\tau}{4}\sum_{A\in\mathcal A} g(|A|).                 \tag{1}
$$
Indeed $g(x)/x$ is nonincreasing, giving both subadditivity
and $g(m-z)\ge(1-z/m)g(m)$. When adding $a$ points to a main
child of current size $b\ge\max(t,a)$,
$$
 g(a+b)-g(b)\le 3a f(b)/(4b)\le 3g(a)/4
$$
by the derivative estimate in PartitionPrice. Compare scores.
We cannot count all small children of a part below $t$ since
there the credit is linear. A violation of (1) certifies a
strict improvement, with exactly the same telescoping
smaller-cap test as before.

## 2. Physical separation and growth

Fix a large part $P$ of size $m\ge4t$. Recompute its step graph
$J_D$ after deleting $D$ everywhere, testing original bareness
in $G$ and requiring all witnesses to survive. If it separates
into two shores of orders $a\le b$, then
$$
 w_* |D|\ \ge\ \sum_R w_R |D\cap R|\ \ge\ \tau g(a)/4 .           \tag{2}
$$
Indeed splitting just this part is compatible by the binary test
of PartitionPrice §3. Apply (1) if $b\ge t$. Otherwise more
than half of $P$ was deleted, already costing at least
$\tau g(m)/2$ in its own weight. In particular for $a\le t$
a physical separator costs at least $a/8$ once $w_*\ge2$,
even if every deleted vertex was an external tip.

The important difference between a preliminary attack and a
new breadth-first layer is that the latter lies entirely in $P$.
Write
$$
 L=\tau/(4w_P),\qquad \rho=L f(t)/t,\qquad
 w_*/w_P\le 8\rho .
$$
We have $w_P=O_\epsilon(1)$ and
$\rho=\Theta_{\epsilon,\beta}(n^{(1-\beta)/2})$
since $n=\Theta(C^2/\log C)$.
For any $X\subseteq P-D$ of size $x$ with at least $x$ vertices
outside its closed neighbourhood in $J_D$, deleting its external
neighbourhood $N(X)$ and applying (2) gives
$$
 |N(X)|\ge Lg(x)-8\rho d,\qquad d=|D| .                            \tag{3}
$$
Recomputation can only remove steps. In particular the lower
bound is at least $Lg(x)/2$ whenever $16d\le\min(x,t)$.

## 3. One exception set for every pair

Suppose $0<d\le t/64$. In the **fixed** graph $J_D$ start with
$U=\varnothing$. As long as some nonempty $X$ outside $U$ of
size less than $16d$ has fewer than $\rho |X|/4$ neighbours
outside $U\cup X$, put $X$ into $U$. Then
$|N(U)|\le\rho |U|/4$ by summing the new boundaries. A first
crossing of $16d$ would have $16d\le |U|<32d\le t$.
There are at least $|U|$ points outside its closed neighbourhood
since $\rho t=O_{\epsilon,\beta}(n^{(1+\beta)/2})=o(m)$.
Now (3) contradicts the boundary bound. Thus $|U|<16d$.
For $d=0$ take $U$ empty.

From any point outside $U$, first grow in the induced graph
$J_D-U$ to size at least $16d$. This takes boundedly many
steps by the factor $1+\rho/4$. Then grow in all of $J_D$.
Points in $U$ were never physically deleted and may witness
steps throughout. Until the enlarged ball exceeds half the
surviving part, (3) gives growth by at least $Lg(x)/2$ new
points. Below $t$ this again takes boundedly many rounds to
reach $t$. Above $t$ the next size is at least
$c_{\epsilon,\beta}\sqrt{nx}$ since $\log t=\Theta_\beta(\log n)$.
Thus the logarithm of the inverse density at least halves up
to an additive constant each round. Once at positive density,
the uniform factor $1+Lf(n)/(2n)$, bounded away from one,
suffices. Two balls exceeding half intersect. This proves the
common exception statement.

## 4. Routing and a larger-set price

For $1\le a\le m/2$ put
$$
 q(a)=t g(a)/f(t).
$$
Even for $a>t$, any two original sets of size at least $a$ in
$P$ remain within $O_{\epsilon,\beta}(\log\log n)$ steps after
$d\le q(a)/64$ physical deletions anywhere. Indeed $q(a)\le a$,
so start each ball with at least $a/2$ points. For $x\ge a/2$,
$g(x)\ge g(a)/2$ and (3) gives at least $Lg(x)/2$ new points
whenever the enlarged ball has not exceeded half. The same
growth proof applies directly.

Each path uses at most $1+3h$ physical vertices for $h$ steps,
including the chosen witnesses. Delete their union before
handling another pair. With a uniform length bound $h_0$ this
allows at least
$$
 1+\left\lfloor\frac{q(a)}{64(1+3h_0)}\right\rfloor
$$
successive requests, even across different large parts. Sets
may overlap, in which case a surviving common endpoint is a
zero-step path. Initial damage simply debits the same budget.
For $a\le t$ we get $q(a)=a$. Increasing $\beta$ changes the
optimizer, so these conclusions do not assert a single partition
for every cutoff.

## 5. A cut LP in the same state

There is a direct way to price a return after a deterministic
split without assuming extremality of any child. Take a fixed
$A\subset H$, put $B=H-A$, and choose **any** compatible
partition $\mathcal R$ of $B$ relative to $G$. Denote the sum
of the capped credits by $F_g$. Define
$$
 K_A=|A|-\mu(e_2(H)-e_2(B))
       -\tau(F_g(\mathcal R)-F_g(\mathcal P)),\qquad
 c_v=1+\tau g(|R_v|)/|R_v|-\mu d_2^B(v)/2 .
$$
Here $R_v$ is the new part of $v$, and $d_2^B$ counts incident
edges with at least two tips in $B$. Choose $\mu\le1/C$ as
allowed above, so $c_v\ge1/2$. The split credit can now be
earned even if later contacts are deleted from its children.

Project each crossing forbidden clique **of $H$** onto one
crossing edge, obtaining $F$. For any intrinsically safe
$r'$-set $X$ of $G[A]$, let $Y=N_F(X)\subseteq B$. Then
$$
                 \lambda r'\le K_A+\sum_{v\in Y}c_v .               \tag{4}
$$
Indeed every intrinsic safe set of $B-Y$ can accompany $X$
in $H$. The rank loss on deleting $A\cup Y$ is at least $r'$.
After the fixed loss on $A$, deleting $Y$ destroys at least
$\sum_Y d_2^B(v)/2$ more twice-supported edges by endpoints
alone. Shrinking the new parts costs at most their proportional
credit. Comparing the optimized score with this final partition
proves (4). Projecting only original bare edges of $G$ would
miss edges newly bare in $H$.

Use a seed $S$ and any valid exact-frequency law from
[CutTariff §1](CutTariff.md) on $A$ with duplicate coefficient
$\gamma$ (there $\epsilon/4$, for the sampling parameter).
Put $d_i^c=\sum_{v\in N_F(i)}c_v$. Thus
$$
 \min_{p,t_v}\left[
 \sum_{i\in A-S}p_i d_i^c+\gamma\sum_{i\in S}p_i d_i^c+
 (1-\gamma)\sum_{v\in B} c_v t_v\right]\ \ge\ \lambda r'-K_A,      \tag{5}
$$
with the same feasible frequency box, total $r'$ and nonnegative
$t_v\ge p_i$ for incident seeds. This follows by multiplying
each individual duplicate estimate by $c_v$ and averaging (4).
It is a necessary test at the optimized state. Strict failure
provides a score improvement by one actual sample. The new
rank target is linear even far from the original cap, and the
partition need only be chosen once before sampling. The
conditional frequency input is needed only for this application,
not for §§1–4.

The [weighted solver](CutTariff.md#6-unequal-physical-costs)
accepts the new prices, with ordinary weighted degrees supplied
as totals. Use the threshold $\lambda r'-K_A$.

The unresolved case is now a graph with this simultaneous
physical connectivity. Paths certify neither compatible returns
nor a rank drop. A remaining route to descent would require a
cut or a return beating (1) in the same state.

[Checks](capped_partitions.py) test the modified credit, recomputation
after external tip loss, and the exceptional-set argument.
