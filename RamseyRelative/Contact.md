# Common contacts and a Ramsey-relative anchor bound

All arguments here are mathematical proofs. The only source facts needed for
the contact bound are the safe-set cap, K₄-freeness and the eight marked
neighbours inside the initial support. The arguments do not use a numerical
comparison floor. Write $M_i(0)=0$ and allow the empty graph.

## An anchor that lowers the cap

Let $D$ be any safe set of a capped host $G$. A set is safe if it has no
triangle and no edge that lies in no ambient triangle. Keep each $x$ outside
$D$ for which $D∪\{x\}$ is safe, making a set $P$. Form a graph $J_D$ on
$P$ by putting in $xx'$ precisely when it is a host edge and $x,x'$ have a
common neighbour in $D$. Then

$$
\alpha(J_D)\le M_4(C-|D|). \tag{1}
$$

Indeed take any independent $R$ in $J_D$. Every safe set in the induced
graph $G[R]$ stays safe in $G$, because a triangle witnessing a marked
edge survives in the larger ambient graph. It extends by all of $D$.
The definition of $P$ rules out a new bare edge and any triangle with
two vertices in $D$. Independence in $J_D$ rules out any triangle with one
vertex in $D$. Thus $G[R]$ has cap $C-|D|$ and is K₄-free, proving (1).

Under smaller-cap induction and $D≠∅$, put $K=M_3(C-|D|)$ in place of
$M_4(C-|D|)$. Equivalently, if $b$ vertices outside $D$ failed the
singleton test and $\tau$ is the minimum vertex-cover size of $J_D$, then

$$ n\le |D|+b+\tau+K. $$

This is a sufficient comparison criterion whenever
$|D|+b+\tau\le M_3(C)-K$. In that case a triangle-free graph of order $n$
with independence at most $C$ exists by restriction from an extremal graph.
There is no claim that some anchor always meets this test.

For $D=\{y\}$ the excluded vertices are exactly the bare neighbours of $y$.
All non-neighbours other than $y$ are isolated in $J_D$. Write $N_m(y)$
for its marked neighbourhood. Hence for $C≥1$,

$$
 n-1-d_y+\alpha(G[N_m(y)])\le M_4(C-1). \tag{2}
$$

Consequently in a counterexample at the first failing cap, every row obeys
$d_y≥M_3(C)-M_3(C-1)+\alpha(G[N_m(y)])$.
The difference is at least two by adjoining a disjoint edge.
The link is triangle-free, so the independence term is at least the least
$j$ with $|N_m(y)|≤M_3(j)$. For active vertices it is at least three,
since $M_3(2)≤5$ and $|N_m(y)|≥8$. Thus (2) gives a relative degree filter
before any energy or price test.

## First contacts on a common set

Let $A$ be the initially active set, $s=|A|$, $I=V∖A$. At each vertex use
$q,r$ for the marked degrees into $A,I$ and $a,h$ for bare degrees into
$A,I$. Write $d=q+r+a+h$, $D_I=h+r$, and $b_Y,m_Y$ for bare and marked
degrees into $Y$. Every neighbourhood is safe by K₄-freeness, so $d≤C$.
The calculation works for any $A$ with $q_x≥8$ on $A$. The repository's
`eight_active` supplies this condition for the initial support.

Take **any** $Y⊆A$ of size $t$, even beyond the witness floor if available.
For $y∈I$ and $x∈Y$, define

$$ c(y,x)=2[xy∈E]+2\sum_z[xz\text{ bare}][yz∈E]
          +\sum_z[xz\text{ marked}][yz\text{ marked}]. $$

If $c<2$, $x$ is a non-neighbour of $y$ with no bare edge to $N(y)$.
Two adjacent neighbours of $x$ in $N(y)$ would give two marked paths,
so $N(y)∪\{x\}$ is safe. Any independent set of such $x$ extends $N(y)$
and therefore has size at most $u=C-d_y$. A K₄-free graph with independence
number at most $u$ has at most

$$ B(u)=\sum_{j=1}^{u}(1+M_3(j))\le {u+3\choose3}-1 $$

vertices. To see this, delete one vertex and its triangle-free neighbourhood
of size at most $M_3(u)$, leaving independence at most $u-1$, and iterate.
The same argument for triangle-free graphs bounds $M_3(j)$ by
$\binom{j+2}2-1$ using an independent neighbourhood of size at most $j$.
So the total possible shortfall from two units is at most
$H_y(t)=2\min(t,\binom{C-d_y+3}3-1)$, or use $2\min(t,B(u))$.

For any $W⊆I$ summing this demand and reversing the two path sums gives

$$
 \sum_{y∈W}(2t-H_y(t))\le
 2\sum_{x∈Y}d_W(x)+\sum_z\big(2d_W(z)b_Y(z)+m_W(z)m_Y(z)\big), \tag{3}
$$

where $d_W,m_W$ count all and marked neighbours in $W$. This is the
uncollapsed count behind `first_contacts`, `contact_room`, `unhit_bound_of`,
`clipped_le` and `budget_total` in the proof of `Reach.twenty`.

For $W=I$ each marked term is at most $r_z\min(t,q_z)$. A bare neighbour
$z$ of $x∈Y$ already has one neighbour in $A$, leaving $D_I(z)≤C-1$ if
$z∈I$, and $D_I(z)≤C-9$ if $z∈A$ by the eight additional marked neighbours.
Reversing the bare sum and adding the direct edge count proves

$$
2t(n-s)≤\sum_z r_z\min(t,q_z)+\sum_{y∈I} H_y(t)
   +\sum_{x∈Y}2\big(Ch_x+(C-9)a_x+r_x\big). \tag{4}
$$

If $C<9$, an active-to-active bare edge is impossible and the term vanishes.
For $(C,t)=(21,20)$, $r_z>0$ implies $q_z≤20$, so (4) with the binomial
refund **equals** the old bound on actual rows. The same equality holds
whenever $t≥C-1$. For smaller $t$ the clipping can matter.

## A stronger refund from the lower-cap comparison

When $m=q_y+r_y>0$ use (1) with $D=N_m(y)$, and let $K$ be any proved upper
bound on $M_4(C-m)$, including $M_3(C-m)$ under smaller-cap induction.
Lifting through the marked neighbourhood matters here. A path with $xz$
marked and $yz$ bare is free in $c(y,x)$.

Among $x∈Y$ let $Z$ be the vertices with $c=0$ and $F$ those with $c=1$.
Vertices in $Z$ are anticomplete to $D$. Each $x∈F$ has exactly one
neighbour in $D$. Partition $F$ by that neighbour and let $J$ be the
disjoint union of the graphs induced within the classes. Each class lies
inside a neighbourhood and is triangle-free. On $Z∪F$, $J_D$ consists of
$J$ and the isolated vertices $Z$. Hence for $z=|Z|$, $f=|F|$ and
$L=\min(t,B(C-d_y))$, we obtain

$$ z+f≤L,\qquad z+\alpha(J)≤K,\qquad f≤M_3(K-z). $$

The exact positive shortfall is $2z+f$. Thus the following refund can
replace $H_y(t)$ in (3) and (4).

$$
 H_y^*(t)=\max_{0≤z≤\min(K,L)}
 \{2z+\min(L-z,M_3(K-z))\}\le L+\min(L,K).
 \tag{5}
$$

The maximum runs over integers. Any certified upper bound for $M_3$ is
valid in (5). In particular $K-z$ could be large, but one can simply use
$L-z$ in the minimum when $2(K-z)≥L-z$, by the matching lower bound.
Even dropping the $M_3(K-z)$ test entirely gives the bound on the right.
For $m=0$ keep the original refund. All these tests remain valid with the
binomial bound in place of $B$.

Two unconditional examples at $t≥9$ with $m=d_y>0$ give
the following values.

| $C-d_y$ | old | $K$ | refund (5) |
|---:|---:|---:|---:|
| 1 | 6 | 2 | 4 |
| 2 | 18 | 5 | 11 |

Here $M_4(1)=2$ since a nonedge is safe and an edge of a triangle is safe.
Also $M_4(2)=5$. A triangle together with a fourth vertex in a K₄-free
graph gives a safe triple. Use two non-neighbours in the triangle if
available, otherwise use one neighbour and the unique non-neighbour.
The triangle-free case follows since at order six a vertex has either three
neighbours or three non-neighbours, yielding a triangle or independent
triple. The five-cycle attains five. For the second refund the six choices
$z=0,…,5$ give upper bounds $9,10,11,11,10,10$. Only $M_3(0),M_3(1)$
and $M_3(2)$ are needed to certify this upper bound.

## Separating the family and keeping the terminal reserve

Sort the link costs $w_x=2(Ch_x+(C-9)a_x+r_x)$ on the eligible set in
increasing order. For each $t$ use the first $t$ costs in (4). With the
basic binomial refund set $u_y=\binom{C-d_y+3}3-1$. The slack is exactly

$$
 \sum_{j=1}^t\left(w_{(j)}+\sum_{z:q_z≥j}r_z+
                   2|\{y∈I:u_y≥j\}|-2|I|\right). \tag{6}
$$

On every block of equal $w$ its increments are nonincreasing, so testing
the endpoints of the blocks, truncated at $Q$, suffices. If $z_*$ must be
included, put it first and sort the others. With (5), just check all the
prefixes. Uniformly averaging (4) over $t$-subsets of a fixed $Q$-set
loses the benefit of sorting. After division by $t$ each supply and basic
refund term is nonincreasing in $t$ and the mean link term stays fixed,
so $Q$ dominates those averaged tests.

The terminal `Series.last` provides at least $Q$ live vertices just before
the final deletion. As in `ReachLower176.chooseTwenty`, take the last
vertex and a fixed $Q-1$ other live vertices. They belong to the initial
support by `liveSet_subset` and `root_live`. All the latter vertices keep
the score consequence $2B≤m_{peak}+2(C-8)$ for surviving bare degree $B$
by nonnegative excess and monotonicity of bare degree. This **same** pool
can support every prefix test. A sum with nonnegative coefficients is
therefore valid. A checker that only knows eligibility may relax to an
upper bound on the chosen link sum, but cannot assume an arbitrary cheap
row was live.

For a concrete distinction, `contact.py` constructs balanced arithmetic
rows at $C=19,20,21$ where $Q=20$, the raw tests pass at all $t$ except
$t=10$, and the support and exterior cuts balance. At $C=20$, ten active
rows have $h=1$ and ten have $h=3$, all with $q=10,a=r=0$. The forty
inactive rows have only bare edges, each has $a=1$, thirty have $d=19$
and ten have $d=18$. At $t=9,10,11$ the slack is $0,-40,0$. This shows
nonredundancy for the isolated row constraints, without asserting graph
realisability or survival of any other checker.

## Four signed prices for the two path counts

One further refinement retains degree balances for the chosen set.
Write $i(z)=A$ or $I$ for its class and choose any signed prices
$p_A^b,p_I^b,p_A^m,p_I^m$. For $W=I$ set

$$
 g_j(z)=\max_{0≤b≤a_z,\ 0≤l≤q_z,\ b+l≤j}
    \big((2D_I(z)-p_{i(z)}^b)b+(r_z-p_{i(z)}^m)l\big).
$$

This is the sum of the largest at most $j$ positive entries among $a_z$
copies of the first coefficient and $q_z$ copies of the second. Use the
actual $b_Y,m_Y$ in this maximum, with $j=t-[z∈Y]$ since loops are absent.
Reversing each of the four priced flows, the right hand side of (3) is
bounded above by

$$
 \sum_z g_t(z)+\sum_{x∈Y}\big(2D_I(x)+p_A^b a_x+p_I^b h_x+
 p_A^m q_x+p_I^m r_x+g_{t-1}(x)-g_t(x)\big). \tag{7}
$$

This needs only row data. Sort the parenthesised costs anew for each $t$.
The choice $(p_A^b,p_I^b,p_A^m,p_I^m)=(2(C-9),2(C-1),0,0)$ recovers
(4) after discarding the nonpositive loop correction. Alternatively take
$W=\{y:2t>H_y(t)\}$ in (3), keep the same signed flows and replace
$D_I(z),r_z$ in the direct term and the two unpriced path coefficients by
their minima with $|W|-[z∈W]$. The demand stays unchanged and all
coefficients before subtracting prices still upper bound the actual counts.

## Lean route and controls

Proposed signatures, with $G$ implicit and common `h4 : G.CliqueFree 4`
and `cap : graphCap G C` arguments, are

```lean
common_contacts (inc : Y ⊆ activeSet G) :
  2 * Y.card * (n - supportSize G) ≤
    (∑ z, supplyAt C Y.card (cutRow G z)) +
    ∑ x ∈ Y, linksAt C (cutRow G x)
anchor_cap (safeD : Safe G D) (compatible : Compatible G D R) :
  InducedCap G R (C - D.card)
```

Here `Safe`, `Compatible` and `InducedCap` describe the predicates in (1).
The first proof can copy the summations in `Cap21Research/lean/TwentyReach.lean`,
using `card_le_card` twice on the marked degree into $Y$, and
`eight_active` directly in place of `validRow179`. Bound each bare
contribution by $C-9$ or $C-1$ **before** summation. Handle $C=0$ or $C<9$
by zero corresponding counts. Generalise `chooseTwenty` using
`exists_subset_card_eq` once for the common reserve. Keep (1), (5) and
(7) separate from the arithmetic evaluator until their graph proofs
are formalised.

Run `python3 -B RamseyRelative/contact.py` from the repository root. This
uses exact integers and no solver. It checks the arithmetic examples,
the path maximum and its specialisation, and the anchor and refund
claims on all 28,658 labelled K₄-free graphs of orders one through six.
These are regression tests.
