# Random site edges for arbitrary overlapping rows

At maximum order, **every** independent set of $t$ labels has
$\Omega(t^{3/2})$ short paths with distinct endpoint pairs and
disjoint interiors. Even an arbitrary maximal packing works.
For triangle certificates one can reserve the whole triangle.
This removes the square-root logarithmic loss in the arbitrary
pool bounds of [DensePools](DensePools.md) and
[SparseRequests](SparseRequests.md), including at diameter two.

A second conclusion distinguishes conflicts within a request
from contact overlaps across a site edge. If the short-path
packing is small, another packing with only common neighbours
must be large. This persists after deleting the entire first
packing. The proof uses no asymptotic independence estimate.

## 1. A template chosen after seeing the overlaps

Use $t$ labels. Let $F$ be a graph of pairs forbidden within
one request. Let $O$ be a graph of overlaps prohibited **between**
requests of adjacent sites, with maximum degree $\Delta$.
The two graphs may be different. Take an integer
$12\le q\le \log t$ with
$$
          {q\choose 2}|E(F)|\le \tfrac12{t\choose 2}.
$$
All logarithms are natural. Put $r_0=t^{1-2/(q-2)}$.
For sufficiently large $t$, every positive integer
$$
 N\le c\min\left\{\frac{r_0^2}{\log^2 t},
                     \frac{t^2}{q^2(1+\Delta)}\right\}              \tag{1}
$$
is attainable, with an absolute constant (say $c=10^{-9}$).
Specifically there is a triangle-free graph on $N$ sites with
$q$-element requests $D_v$ such that

* each request is independent in $F$,
* adjacent requests are disjoint and anticomplete in $O$,
* every independent site set $J$ has $|\bigcup_{v\in J}D_v|\ge |J|$.

The last condition is the return count. We choose the site
edges **after** the requests, allowing all edges that could work.

### Request sampling

Draw requests independently and uniformly from $F$-independent
$q$-sets. At least half of all $q$-sets qualify by the pair
bound. Call a set of $r$ sites deficient if their union has
fewer than $r$ labels. We only need to consider $r\le t+1$,
since any larger independent selection contains a deficient
$(t+1)$-set.

For $r\le r_0$, the probability of any deficient $r$-set is
at most
$$
 {N\choose r}{t\choose r}\big(2(r/t)^q\big)^r
 \le\left(2e^2(N/t)(r/t)^{q-2}\right)^r
 \le (2e^2/t)^r.
$$
We use $N\le t^2$ and $(r_0/t)^{q-2}=t^{-2}$. The sum is $o(1)$.

Call two sites incompatible when their requests meet or have
an $O$ edge between them. Fix **any** $q$-set $D$ and a set $U$
of $s=\min(t,r)$ labels for $r_0<r\le t+1$. The probability
that a sampled request lies in $U$ and meets $N_O[D]$ is at most
$$
              2q^2(1+\Delta)t^{-1}(s/t)^{q-1}.
$$
Indeed expose a specified position in the closed neighbourhood,
then require the remaining draws without replacement to lie in
the rest of $U$. Sum over positions and allow for conditioning.

The chance that at least $j=\lceil r/2\rceil$ sites do this is
at most
$$
     \left(4ec(s/t)^{q-2}\right)^j
$$
by (1) and the binomial bound. Sum over $D,U$. Since $s\le r$,
the resulting bound for each $r$ is at most
$$
       t^q \left(e\sqrt{4ec}\,(s/t)^{(q-4)/2}\right)^r .
$$
The sum is $o(1)$ uniformly since $r_0\ge t^{4/5}$ and
$q\le\log t$. Fix an outcome avoiding both failures. In each
deficient $r$-set, for each of its requests use that request as
$D$ and enlarge the union to $U$. Fewer than $j$ sites including
itself are incompatible in this closed sense. Hence at least
$r^2/4$ unordered pairs are eligible edges.

### Making the site graph triangle-free

Keep each eligible edge independently with probability
$p=100\log t/r_0$. Bad events are a retained triangle and a
deficient $r$-set with no retained edge, for $r\le t+1$. Their
probabilities are bounded by $p^3$ and $\exp(-pr^2/4)$.
Use dependency by shared edge variables and weights
$$
                 x_T=2p^3,\qquad x_J=\exp(-pr^2/8).
$$
The total weight of all deficient events is $o(1)$, since
$N^r\le t^{2r}$ and $pr\ge100\log t$. Each edge variable occurs
in at most $N$ triangle events. Thus a triangle has neighbouring
weight sum at most $6Np^3+o(1)=o(1)$ and a deficient event at
most $r^2Np^3+o(1)$. Here $Np^2\le 10^4c$. All weights are
below $1/2$ for large $t$. Using $1-x\ge\exp(-2x)$, in both cases
the event probability is at most its weight times the product
of one minus each neighbouring weight.

For completeness this suffices by induction on the number of
events conditioned absent. The conditional probability of an
event is at most its weight. First condition on the nonneighbours,
which leaves its probability unchanged by independence of the
variables. Further conditioning on absence of the neighbours
costs at most the reciprocal product just used, by exposing their
absences successively and using the induction hypothesis. The
base is the unconditional bound. Multiplying the resulting
positive conditional absence probabilities proves existence.
This gives all three properties at once.

## 2. Charging the actual contacts

In a four-clique-free graph $H$ at safe cap $C$ write
$k=L(C)-|H|$, with $L(C)$ the maximum order at that cap.
Safe selections exclude triangles and bare edges. Choose any
independent labels $I$ of size $t$. Use the
[whole certificates](DensePools.md#1-certificates-and-a-maximal-packing)
with all conflicts frozen in $H$:

* a common neighbour of two labels, using just that point,
* a three-edge path between labels with exterior interiors and
  at least one bare edge, using both interiors,
* an exterior triangle with a label assigned to each vertex
  adjacent to it. For each such assignment designate any two
  vertices of different labels, using their pair of labels and
  reserving all three vertices.

The third rule is used only for assignments covering the whole
triangle. One neighbourhood cannot contain a triangle.
Take any maximal packing with distinct unordered label pairs
and disjoint reserved sets. Let $m$ be its size, $F$ its graph
of used pairs and $D$ the union of reservations. One may also
use all two- and three-edge paths, reserving only their interiors.

Pay **any** further exterior deletion $Y$ disjoint from $D$.
Put $R_i=N_H(i)-(D\cup Y)$ and let $O$ join labels with
intersecting $R_i$. Then $O\subseteq F$ by maximality.
For every $F$-independent request the union row is safe in $H$
and all original bare neighbours of requesting labels are isolated
there. Otherwise an offending edge across rows supplies the second
certificate, or an offending triangle with the indicated assignment
supplies the third. Within one row these tests hold by neighbourhood
safety and bare-neighbour isolation. For unrestricted paths even
an edge across distinct requested rows is impossible.

Discard from consideration labels of $O$-degree greater than
$4|E(O)|/t$, leaving $s\ge t/2$ labels. Apply §1 on these $s$
labels, provided its pair bound holds on the restricted $F$.
Open only those labels, delete $D\cup Y$ and install the sites,
each adjacent to its union row. The other labels have no contacts
to opened labels by independence. Site edges are bare since
adjacent requests avoid overlaps. No four-clique arises and
no originally bare exterior edge acquires a tip. Any safe output
selection has an originally safe old part and independent sites.
All requested labels can return to that old part simultaneously.
Bare neighbours are excluded by isolated contacts and triangle
blockers by row edges. The return count proves cap at most $C$.

Thus for any such $N$ the order is $|H|+N-s-|D|-|Y|$ and
$$
                     k+3m+|Y|+t\ge N.                              \tag{2}
$$
In particular, for fixed $q=12$ there are absolute $a,b>0$
such that if $m\le at^2$, then for **every** $Y$,
$$
 k+3m+|Y|+t\ \ge\
       b\min\left\{t^{8/5}/\log^2 t,\,
                   t^3/(t+|E(O)|)\right\}.                         \tag{3}
$$
The constants absorb rounding in (1) and $s\ge t/2$. We may
take $a$ sufficiently small to meet the pair bound. With $Y$
empty and $|E(O)|\le m$ this yields
$$
                 \boxed{k+m=\Omega(t^{3/2}).}                      \tag{4}
$$
Indeed if the left side were $o(t^{3/2})$ on any sequence,
both terms of the minimum would exceed that scale by a diverging
factor. The case $m>at^2$ already suffices. This is a uniform
improvement for arbitrary independent labels. For labels of size
comparable to the cap in a least failure, the smaller-cap estimate
in DensePools is stronger.

## 3. What small packings force to remain

After spending $D$, take a maximal packing of **just** two-edge
paths with distinct pairs and distinct remaining interiors. Let
$u$ be its size. The new pairs are all in $F$, so $u\le m$.
Use their interiors as $Y$. Every remaining overlap is on one of
these $u$ pairs. For each fixed $0<\epsilon<1/2$, taking $q$
a sufficiently large constant in (1) therefore gives
$$
      k+m=\Omega_\epsilon\left(
             \min\{t^{2-\epsilon},\,t^3/(t+u)\}\right).            \tag{5}
$$
In particular at maximum order, if $m=O(t^{3/2})$, there is a
**second** packing of $\Omega(t^{3/2})$ distinct pairs with fresh
interiors, now all common neighbours. The endpoint pairs can repeat
from the first packing. To see the power in (5), choose
$4/(q-2)<\epsilon$, absorb the logarithmic loss in (1), and use
(4) to absorb the additive $t$. If the pair bound fails then
$m=\Omega_q(t^2)$ already.

### Bounded reuse after the first packing

Suppose $k+m=O(t^{3/2})$. Allow each endpoint pair of the
second packing up to $b$ uses, still reserving all interiors
globally, and take **any** maximal such packing of size $u_b$.
After its deletion every remaining overlap is on a saturated
pair, so $|E(O)|\le u_b/b$. Then
$$
        u_b=\Omega_\epsilon\left(
               \min\{\sqrt b\,t^{3/2},t^{2-\epsilon}\}\right)
        \qquad(b\ge1).                                           \tag{6}
$$
Indeed $u_b=\Omega(t^{3/2})$ already by (5), since keeping
one path per used pair and then greedily completing it can add
at most the number discarded. More explicitly every added
path on a new pair must spend a discarded interior, by maximality
of the original packing. Now (2) gives
$u_b=\Omega_\epsilon(\min\{t^{2-\epsilon},t^3/(t+u_b/b)\})$.
When $u_b/b\le t$ the first term is smaller. Otherwise the
second term is at least $bt^3/(2u_b)$, proving (6).

Finally the number of **all** remaining shared points after $D$
is $\Omega(t^2/\log t)$. Delete them all to separate the labels.
Apply [TwoOptions §1](TwoOptions.md#1-a-template-avoiding-arbitrary-forbidden-pairs)
to $F$ since $m=O(t^{3/2})$, using the frozen rows of §2.
The price in (2) must now cover $\Omega(t^2/\log t)$ sites.
This last count alone would allow concentration on very few
endpoint pairs, which (5) and (6) constrain.

In the template problem of §1 the overlap penalty has the right
order for fixed $q$ when the second term of (1) governs. Take
disjoint cliques of size $\Delta+1$ in $O$ covering the labels
and $F$ empty. All sites touching a given clique are independent,
so at most $t$ sites touch it. This gives at most
$t\lceil t/(\Delta+1)\rceil$ sites, allowing one smaller clique.
This abstract control says nothing about sharpness of (4) for
a maximum-order host.

The argument works even if every pair initially has a common
neighbour. It supplies a cap-preserving order gain when
(2) is violated. It does not show that such a violation must
occur in a least failure.

[Checks](random_site_edges.py) exercise the finite request
conditions, probability estimates and return in actual graphs.
The asymptotic proof is on paper.
