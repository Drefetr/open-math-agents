# Optimizing the repeated-contact test on a cut

The frequency LP from [LinearFrequencies §5](LinearFrequencies.md)
has an exact solution by flows. For a fixed cut, projection,
independent seed and $\epsilon$, **one allocation of the right
vertices' charges is optimal for every admissible size and reserve
bound**. After computing it, sort the prices once. The same list
gives both a proposed frequency vector and a lower certificate
when that LP cannot pay.

The flow statement is finite and unconditional. Its application
to a first failure uses the hypotheses of LinearFrequencies,
including its [external independence input](https://arxiv.org/pdf/2611.04297#page=5).

## 1. The precise LP and the order screen

In one four-clique-free graph $G$ of safe cap $C$ at the least
failure, fix a partition $U,V$. Safety forbids bare edges and
triangles. Pick one crossing edge from each crossing forbidden
clique of $G$ and let $F$ be their union, without multiplicity.
Write $d_i=|N_F(i)|$ on $U$. These degrees differ from the degree
bound $d$ for $G[U]$ in the frequency theorem. Take $S\subseteq U$
independent in $G$, $O=U-S$, $|S|\le r\le C$, $0<\epsilon<1$ and
$$
       a=1-\epsilon,\quad b=r/D,\quad
       g=\epsilon/4,\quad q=1-g,\quad B_r=|V|-M(C-r).
$$
Here $M(j)$ is triangle-free Ramsey order at independence at most
$j$. Assume the large-target theorem applies on $G[U]$ at $r,D$.
In particular $Kd\le D\le |U|$, $r\le cD\log d/d$ for the
appropriate constants, with $d$ sufficiently large. One can also
certify the required law directly on a given input.

Minimize
$$
     \sum_{i\in O}d_i p_i+g\sum_{i\in S}d_i p_i+q\sum_{v\in V}t_v
                                                                   \tag{1}
$$
subject to $\sum_{i\in U}p_i=r$, $0\le p_i\le a$ on $S$,
$0\le p_i\le b$ on $O$, $t_v\ge0$ and $t_v\ge p_i$ for
$i\in S\cap N_F(v)$. Feasibility requires and suffices that
$a|S|+b|O|\ge r$. An empty box supplies no test.

At optimum $t_v$ is the largest incident seed frequency, with
empty maximum zero. For a law realizing the targets choose one
such highest-frequency seed per nonempty list. Every other seed
there co-occurs with it with probability at least $q p_i$.
Charging these duplicates once each bounds the expected number
of distinct contacts by (1). Thus **optimum strictly below
$B_r$** produces an intrinsic safe $r$-set on $U$ leaving more
than $M(C-r)$ points of $V$ untouched. Smaller-cap comparison
there gives a compatible $(C-r+1)$-set. All crossing conflicts
were projected and both sets remain safe on restoring vertices.
Equality gives no contradiction.

**Screen before optimizing.** Write $n=M(C)+e$ and
$\Delta_r=M(C)-M(C-r)$. A useful cut requires
$$
 \max\{Kd,rd/(c\log d)\}\le D\le |U|< e+\Delta_r.                   \tag{2}
$$
Indeed $B_r=e+\Delta_r-|U|$ must be positive. For a fixed $r$
the smallest admissible $D$ gives the lowest optimum by inclusion
of the boxes. The constants in the asymptotic theorem are not
numerical defaults in the solver. No monotonicity of individual
Ramsey jumps is needed.

## 2. Assigning one price to each seed

Give each right point with a seed neighbour a supply $q$.
Distribute that supply nonnegatively among its incident seeds,
writing $z_{iv}$ for the assignments. The prices are
$$
       w_i=d_i\quad(i\in O),\qquad
       w_i=g d_i+\sum_v z_{iv}\quad(i\in S).
$$
Every feasible vector costs at least $\sum_i w_i p_i$ by (1).
We construct an allocation sending supply **only to neighbours
of minimum final price**. This makes the lower bound exact for
any vector decreasing in the seed prices and constant on ties.

Here is a recursive construction. Within a block $A$ of seeds
use only right points not already paid by earlier blocks, writing
$N'$ for this restricted neighbourhood. Always keep the original
$d_i$ in the first term. Put
$$
    f(X)=g\sum_{i\in X} d_i+q|N'(X)|,\qquad
    \lambda=f(A)/|A|.
$$
Minimize $f(X)-\lambda|X|$ over $X\subseteq A$. The empty and
full choices have value zero.

* At minimum zero, pay all seeds in the block exactly $\lambda$.
  Indeed $u_i=\lambda-gd_i\ge0$ by the inequality on $A-\{i\}$
  and monotonicity of $f$. Every $X$ has $u(X)\le q|N'(X)|$
  and $u(A)=q|N'(A)|$. These are exactly the supply conditions
  for a saturating bipartite flow.
* At negative minimum split at a minimizer $X$. Recurse on $X$
  first, then on $A-X$ with $N'(X)$ removed. Every price in
  the first block is at most $\lambda$ and every price in the
  second is at least $\lambda$.

For the last assertion consider the resulting allocation inside
each child, assuming by induction that it pays minimum-price
neighbours there. In the first child let $Y$ be the seeds priced
above $\lambda$. Every supply received by $Y$ is exclusive to
$Y$ within this child, and all such exclusive supply goes to $Y$.
Hence its total price is $f(X)-f(X-Y)\le\lambda|Y|$ by
minimality of $X$. Thus $Y$ is empty. In the second child take
the seeds $Z$ priced below $\lambda$. They receive all residual
supply incident to them. Their total is $f(X\cup Z)-f(X)\ge
\lambda|Z|$, so again there are none. This proves the ordering
and the minimum-price property across the split. The recursion
terminates because every negative split is proper.

**One flow per block.** Connect source to seed $i$ with capacity
$(u_i)_+$ and seed to sink with $(-u_i)_+$. Connect seed to
each remaining neighbour with capacity larger than the sum of
source capacities, and each neighbour to sink with capacity $q$.
For source-side seeds $X$ the cheapest cut costs the sum of
source capacities plus $f(X)-\lambda|X|$. A full flow supplies
the required allocation at a leaf, otherwise a minimum cut
gives the split. At most $2|S|-1$ flows suffice for nonempty $S$.
For rational $\epsilon$ these can all use integer capacities.

## 3. Every query on the same sorted list

Fill coordinates at increasing prices $w_i$, respecting capacities
$a$ and $b$. Fill tied seeds at the same rate, with arbitrary
ordering between ordinary and seed blocks of equal price.
Stop at mass $r$, interpolating in the last block. This minimizes
the linear lower bound and realizes equality in it, since the
highest frequency at every charged right point receives all its
supply, possibly split among tied maximizers. There is an optimum
with at most one intermediate positive seed frequency.

More explicitly the optimum is
$$
 \boxed{\quad
 \max_{\lambda\in\{w_i:i\in U\}}
 \left[
 r\left(\lambda-\frac1D\sum_{i\in O}(\lambda-d_i)_+\right)
   -a\sum_{i\in S}(\lambda-w_i)_+
 \right].\quad}                                                   \tag{3}
$$
For every threshold subtract the discounted capacities below it
from $\lambda r$. This is a lower bound since the remaining
prices are no cheaper. The last filled price gives equality.
Thus a single allocation, a scalar threshold and a feasible
vector of matching cost certify optimality without replaying
the flow search. For fixed $D$ the whole price curve is a
maximum of affine functions of $r$. It need only be compared to
the actual Ramsey prices on the admissible range.

A simple additional check on a returned vector is to cap the
bill of **each** right point at one, after adding the ordinary
terms there to its discounted seed bill. This remains an upper
bound on expected reach. It requires ordinary incidence lists.
Formula (3) solves (1) exactly and does not claim optimality for
that further nonlinear check.

## 4. Separation at the comparison order

There are four-clique-free controls at order $M(C)+1$ on which
both raw degree optimization and the uniform-frequency version
of (1) miss a strict crossing of $B_r$. These are positive
controls with a safe excess, not counterexamples.

Take $r=\lfloor C^{2/3}\rfloor$, $|U|=D=C$, $|S|=r$ and
$\epsilon=1/2$. Use arbitrarily large $C$ with
$\Delta_r\le rC/2$. Such $C$ exist by $M(C)=o(C^2)$
([Ramsey growth](RankLoss.md)). Otherwise repeatedly replace
$C$ by $C-r$ until below half the starting value. The telescoped
gain would be at least a fixed positive multiple of its square.
Also $\Delta_r\ge M(r)$ by disjoint union, so
$B_r=\Delta_r-C+1$ grows faster than $r$.

Use independent $U$. Take $V$ of order $M(C)+1-C$ by trimming
a triangle-free cap-$C$ extremizer while retaining a maximum
independent $C$-set. Put $d_0=\lceil5B_r/(4r)\rceil\le C$.
Join every point of $U$ to $d_0$ points of that independent
set, the same ones for every seed. The graph is triangle-free,
so the projected edges are actual bare contacts. Both shore
caps are at most $C$. The local frequency hypotheses hold
eventually even with $d=\lceil C^{1/4}\rceil$ as a degree bound
on the edgeless first shore.

Every raw bill is $rd_0$. Uniform frequencies subtract only
$(7/8)(r-1)d_0r/C$, still leaving $(5/4+o(1))B_r$.
The seed price is $d_0(1/8+7/(8r))$, so all seeds fill to
$1/2$. There is sufficient ordinary capacity. The optimum is
$$
            d_0(9r+7)/16=(45/64+o(1))B_r<B_r.
$$
The same crossing is visible directly because all contacts
lie in one small region. This example separates the frequency
tests, without asserting superiority to every cut argument.

## 5. Reproduction

[Exact solver and checks](cut_tariff.py) use NetworkX for flows.
Run `python -B cut_tariff.py --check` to compare against independent
SciPy LPs and exercise strict equality, capacity failure, shared
contacts and the separation formula. Without that option the
script reads JSON on stdin, for example

```json
{"epsilon":"1/2","seed":{"a":["v"],"b":["v"]},"ordinary":{"x":2,"y":2},
 "queries":[{"r":2,"D":4,"B":3}]}
```

This arithmetic example has optimum and dual $41/16$, a margin
of $7/16$. Input the seed neighbour lists without any need to
list right vertices of seed degree zero. The solver reports
$t_v$ only on the listed union. Ordinary inputs are degrees.
Use strings for rational data. A positive margin has mathematical
force only when the graph, projection, available law and Ramsey
threshold have been verified. The solver does not certify those
hypotheses. No universal violating cut is established.

## 6. Unequal physical costs

The same solver handles [the partition return LP](CappedPartitions.md#5-a-cut-lp-in-the-same-state).
Give each right point a nonnegative rational weight $c_v$.
Replace each ordinary degree by its weighted degree, each seed
degree likewise and each $t_v$ term by $c_v t_v$. For a common
denominator $L$, conceptually replace $v$ by $L c_v$ copies
and multiply ordinary costs by $L$. All copies have the same
incident seeds, hence the same optimal epigraph value can be
used. Scale back by $L$. This argument also works for zero
weights. The implementation aggregates the copies into one
integer capacity per point. The allocation must now send
$(1-\gamma)c_v$ in total from each point, where
$\gamma=\epsilon/4$ is the individual seed charge. As before
a single allocation handles every feasible query.

Supply an optional weights map covering every right label in
the seed lists. The ordinary entries must **already** be weighted
sums. For example

```json
{"epsilon":"1/2","seed":{"a":["v"],"b":["v"]},"weights":{"v":"3/2"},
 "ordinary":{"x":"5/2","y":"5/2"},"queries":[{"r":2,"D":4,"B":4}]}
```

gives primal and dual $107/32$, with a strict margin $21/32$.
The default weight is one when the map is omitted. For prices
involving logarithms, use certified rational **upper** bounds
on costs and a **lower** bound on the threshold to certify a
strict improvement. All objective coefficients multiply
nonnegative variables, so this direction of rounding is safe.
A non-strict result after such rounding need not rule out the
exact test. The code checks the LP arithmetic only.
