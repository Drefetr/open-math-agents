# Exact order forces dispersion or many minimal failures of extension

[PlantedLayers](PlantedLayers.md) concentrates even medium-sized
safe selections. Smaller-cap comparison excludes this feature.
When only near-maxima concentrate, the obstruction must instead
include a packing of minimal failed prescriptions covering most
of the original graph. Each has its own simultaneous family of
single-omission witnesses. No hypothesis on individual Ramsey
jumps is needed.

## 1. Result

Write $M(j)$ for triangle-free Ramsey order at independence at
most $j$, with $M(0)=0$. Take a four-clique-free graph $G$ of
safe cap $C$ and order $n>M(C)$ at the least failing cap.
Safety is frozen in $G$ and excludes bare edges and triangles.
A prescription is a safe set $X$. It fails at depth $g$ when
no safe set of size at least $C-g$ contains $X$.

Fix $0<\sigma<1/8$, $0<\eta<1-8\sigma$, and any integer
$0\le g<C$. For large $C$ at least one of the following holds.

* There are $\exp(\Omega_{\sigma,\eta}(C))$ safe sets of deficit
  at most $g$ whose pairwise symmetric differences exceed
  $\sigma C$.
* Disjoint inclusion-minimal failed prescriptions of size at
  most $\lceil2\sigma C\rceil$ cover at least
  $(1-8\sigma-\eta)n$ vertices. In fact this holds for **every**
  maximal packing of such prescriptions if the first alternative
  fails with the exponent in §2.

When $g=\lfloor\epsilon C\rfloor$ for fixed $\epsilon>0$,
every prescription in the second alternative has at least
$\Omega_\epsilon(C/\log C)$ points and an exterior blocker
bill $\Omega_\epsilon(n)$, with the precise price below.
The sets being packed are disjoint. Neither the bills nor
their witnessing near-maxima are assumed disjoint.

More generally, suppose there is a list of $\exp(o(C))$ regions
of size at most $LC$, $L\ge1$ fixed, such that every set of
deficit at most $g$ has at most $\sigma C$ points outside
some region on the list. The packing conclusion holds with
$8L\sigma$ replacing $8\sigma$ whenever $8L\sigma<1$.
The regions may overlap arbitrarily.

## 2. A finite order test on the uncovered vertices

Fix $1\le b\le C$, $0\le s<b$, and regions $H_1,\dots,H_q$
covering the near-maxima in the sense just stated with allowance
$s$. Pack disjoint inclusion-minimal failed prescriptions
of size at most $b$ until none can be added. Let $W$ be the
unused vertices, $w=|W|$, and $m=M(b-1)+1$. If $w\ge m$ then
$$
 \boxed{\quad
  1\le \sum_{i=1}^q \Pr\big\{
    \mathrm{Hyp}(w,|W\cap H_i|,m)\ge b-s
                   \big\} .\quad}                                  \tag{1}
$$
The hypergeometric parameters are population, marked population,
and draw size. Indeed **every** $m$-subset of $W$ contains a safe
$b$-set by smaller-cap comparison on the induced graph. Intrinsic
safety suffices since it implies original safety. Each such
$b$-set extends in $G$ to the target depth, since otherwise it
contains another minimal failure. It therefore has at least
$b-s$ points in one region. Sample uniformly and use the union
bound. A violated test gives a single induced smaller-cap
counterexample if the packing and cover are complete. The sample
can also be chosen by conditional expectations.

The same test works after stopping a packing early. If the sum
is below one, choose a sample missing all thresholds. Either its
intrinsic rank is below $b$, or a safe $b$-set there yields a new
minimal failure by trimming. This differs from a direct
[rank-loss cover](RankLoss.md) by allowing the sample rank $b$
to be far below the required extension size $C-g$.

For the stated constants set $b=\lceil2\sigma C\rceil$,
$s=\lfloor\sigma C\rfloor$. We use
$$
 (1/2-o(1))j^2/\log j\le M(j)\le(1+o(1))j^2/\log j
$$
from [Hefty, Horn, King and Pfender, abstract and §1](https://arxiv.org/pdf/2510.19718#page=1)
including the upper bound of Shearer recalled there. Only this
numerical asymptotic consequence uses those constants. If
$w>(8L\sigma+\eta)n$ then $m/n\le8\sigma^2+o(1)$, so $m\le w$
and the mean of each variable in (1) is at most
$$
         LC\,m/w \le (1-\kappa)\sigma C,\qquad
           \kappa=\frac{\eta}{2(8L\sigma+\eta)}
$$
for large $C$. Thus every probability is at most
$\exp(-\kappa^2\sigma C/2)$. Indeed the exponential moment at
$u>0$ is bounded by the with-replacement moment by the arithmetic
mean inequality for elementary symmetric means. At mean $\mu$
this is at most $\exp(\mu(e^u-1))$. Use $u=-\log(1-\kappa)$.
This proves the list version. For the first dichotomy take a
maximal family separated in symmetric difference by more than
$\sigma C$ among the near-maxima. Its members are regions with
$L=1$ and cover by maximality. If the uncovered order is too
large then (1) forces at least $\exp(\kappa^2\sigma C/2)$ members.

**Consequence for the control.** With the notation of
[PlantedLayers](PlantedLayers.md), every safe selection of size
at least $3s_{\rm plant}$ has fewer than $s_{\rm plant}$ points
outside one layer. Layer sizes are at most $2C$ and
$s_{\rm plant}<C/1000$. Take $\sigma=1/100$, $L=2$ and target
size $b=\lceil2\sigma C\rceil$. No safe prescription of size
$b$ can fail at that target. To eliminate failures of smaller
sizes as well one need not assume extendibility. Apply (1)
directly with $W=V(G)$, since here **every safe $b$-set itself**
meets a layer threshold. This contradicts (1) at first-failure
order. The argument uses no explicit mark reduction. More
generally for any such $b$-set cover with $q=\exp(o(C))$,
$|H_i|\le LC$, and smaller-cap comparison at $b-1$, the same
mean calculation gives
$$
                n\le (4L\sigma+o(1))C^2/\log C .
$$
Indeed a fixed positive excess in the leading constant gives
a fixed relative gap in the mean. This bounds the order cost
of concentration itself.

## 3. Price and structure of one failure

Take a minimal failure $X$, $x=|X|$. Necessarily $x<C-g$.
For each original forbidden clique meeting $X$, keep its
nonempty exterior part. Let $\tau_X$ be the minimum size of
a set meeting all these parts. Then
$$
 \boxed{\quad n-M(C-g-x-1)\le x+\tau_X\le (C+1)x .\quad}            \tag{2}
$$
Indeed delete $X$ and a minimum hitting set. Every intrinsic safe
selection left can take all of $X$ back in $G$, so has size at
most $C-g-x-1$. The upper bound uses the union of neighbourhoods,
each safe of size at most $C$. This is the conditional deletion
price with the extra unit for nonextension. Disjoint union gives
$n-M(C-g-x-1)>M(g+x+1)$. Also $M(C-g-x-1)\le M(C)$,
so for linear $g$ the left side is a positive fraction of $n$
even without an upper estimate on $n$ (split at $n=2M(C)$).

There is a simultaneous interpretation. Choose for each $i\in X$
a safe $F_i$ of size at least $C-g$ containing $X-i$. It
necessarily misses $i$. Write $Y_i=F_i-X$, $d_i=C-|F_i|$
and $k_i=g-d_i+2$. For all these choices together we have

* Every cover in $Y_i$ of the exterior parts of conflicts in
  $X\cup Y_i$ costs at least $k_i$. All these conflicts use $i$.
  Removing a cover and inserting $i$ proves the bound. A maximal
  disjoint packing of the exterior parts has at least $k_i/2$
  members.
* For distinct $i,j$ put $D_{ij}=Y_i\cap Y_j\cap N(i)\cap N(j)$
  if $ij$ is an edge and $D_{ij}=\varnothing$ otherwise. Then
  $$
      |Y_i-Y_j|+|D_{ij}|\ge k_i .
  $$
  Indeed every conflict in $X\cup(Y_i\cap Y_j)$ must use both
  $i,j$, hence is a triangle with a tip in $D_{ij}$. Drop those
  tips and return $X$. For three distinct indices the entire
  common exterior intersection returns with $X$, since a
  conflict would need all three indices and an exterior point.
  In particular $|Y_i-(Y_j\cap Y_k)|\ge k_i$.
* **Global ownership of the common tips.** The $D_{ij}$ for
  distinct unordered pairs are pairwise disjoint. In fact a tip
  in $D_{ij}$ is absent from every $Y_\ell$ with $\ell\ne i,j$,
  since $F_\ell$ contains both endpoints. Thus for $j\ne i$
  $$
       |Y_i-Y_j|\ge \sum_{\ell\ne i,j}|D_{i\ell}|.
  $$
  Put $p_{ij}=(k_i-|Y_i-Y_j|)_+$. If $p_{ij}>0$, then
  $p_{ij}+\sum_{\ell\ne i,j}p_{i\ell}\le k_i$ by this inequality
  and the pair bound. Consequently
  $$
      \boxed{\qquad \sum_{j\ne i}p_{ij}\le k_i,\qquad
                \sum_{\{i,j\}\subseteq X}\max(p_{ij},p_{ji})
                         \le \left|\bigcup_i Y_i\right| .\qquad}     \tag{3}
  $$
  In particular at most one partner can have loss strictly
  below $k_i/2$ from row $i$. Identical exterior witnesses can
  occur only in isolated pairs in this positive-shortfall
  relation. For the last assertion observe that
  $k_i-|Y_i-Y_j|=g+x+1-C+|Y_i\cap Y_j|$ is symmetric.

These estimates use the same original cliques for all omissions.
The finite tests below include a doubleton where the common tips
are indispensable.

## 4. Paying across the same packing

There is a joint consequence when the uncovered fraction is
small. Fix the packing and an omission bank as in §3 at each
member. Let $U$ be the union of the packing and $W=V(G)-U$.
Choose any subcollection as sources, with union $P$. Assign
an integer demand $m_X\ge0$ to each source $X$ and put
$m=\sum_X m_X$. At each source optionally exclude any additional
exterior set $E_X$. If for every source of positive demand
$$
   |W|+|P|+2m+|E_X| < n-M(C-g-|X|-1),                                \tag{4}
$$
there are simultaneously $m_X$ original forbidden cliques
meeting $X$ with **all** their exterior points in
$U-(P\cup E_X)$. The exterior parts are disjoint over the
whole assignment. Source points may repeat.

Indeed when choosing at $X$, forbid $W$, $P-X$, $E_X$ and
all earlier exterior points. Their total size is below the
lower bound on $\tau_X$ by (2) and (4). One exterior part
therefore avoids them all. This works in any order. Each
exterior point belongs to a different prescription from $X$,
though the two exterior points of a triangle may belong to
the same prescription as one another.

For example let $g=\lfloor\epsilon C\rfloor$ with fixed
$0<\epsilon<1$. Put $\beta=\epsilon^2/16$. For large $C$ the
right side of (4) is at least $\beta n$: when $n\le2M(C)$
use $M(g+1)$ and the bounds of §2, and otherwise use $n/2$.
Choose $8L\sigma+\eta<\beta/4$ in the list version. We can take
**any** collection of sources of total size between $\beta n/16$
and $\beta n/8$ (one exists by accumulating sets of size at most
$C=o(n)$), with $m_X=|X|$ and $|E_X|\le\beta n/4$. Thus the
joint supply is linear in the order.

One choice of $E_X$ removes all points occurring in more than
$4C|X|/(\beta n)$ of the $Y_i$ at this source, by the total
incidence bound $C|X|$. Each selected exterior part then misses
all but at most $8C|X|/(\beta n)$ of that bank's selections.
This controls the frequency of the extra contacts even for
adversarially chosen witnesses. It does not make them available
for insertion into those selections.

## 5. What is still missing

The second alternative is a supply of incompatible prescriptions
with costly exterior contacts. Its witnesses may occupy different
regions. We have no common bound on the union of the bills that
would fund a deletion, and the first alternative can involve
exponentially many different near-maxima. Neither alternative
alone gives the unrestricted comparison.

[Checks](extension_packing.py) test the finite statements.
