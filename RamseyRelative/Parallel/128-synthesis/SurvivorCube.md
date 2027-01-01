# A common set of freely prescribed labels at the Ramsey deletion scale

The alternative to a diffuse law need not be expressed by another
threshold on the last Ramsey jump. When the largest marginal
cannot be made small, the surviving selections must realize a
Boolean cube of **linear dimension in the deletion budget**.
The witnesses can be taken inclusion-maximal, all of one size,
and separated even outside the prescribed coordinates. A linear
number of disjoint original forbidden cliques translate the
prescriptions into forced omissions in one fixed reference set.

This uses two random choices. One is revealed to the graph when
choosing a surviving response. The other tests that same response.
The resulting trace count is on only $O(b)$ coordinates, avoiding
a logarithmic loss from counting on the whole vertex set.

## 1. Finite statement

Let $H$ be four-clique-free of safe rank at most $C$. Safety
excludes triangles and bare edges. Put $r=C-k+1$ for $1\le k\le C$.
Suppose every deletion of at most $b$ vertices leaves an
intrinsically safe $r$-set. Every such set is also safe in $H$.
Suppose probability weights $w$ on the vertices have
$$
                  w(R)\ge t>0\quad\text{for every safe }r\text{-set}.
                                                                    \tag{1}
$$
Write $U$ for the positive support. The weights may be optimal in
the finite minimax problem of [PrefixHalf](PrefixHalf.md). In that
case $t$ can be taken to be the smallest achievable largest
marginal of a law on safe $r$-sets. This theorem also works with
any particular lower bound (1).

For integers $a,i\ge0$ write
$V(a,i)=\sum_{j=0}^{\min(a,i)}\binom aj$. Suppose $bt\ge64$,
$h=\lfloor bt/8\rfloor$ and
$$
                 2^h>8k V(h,k-1)V(4b,m)^2                           \tag{2}
$$
for an integer $m\ge1$. Then there are a set $D\subseteq U$ of
size at most $4b$, a set $L\subseteq D$ of $m$ labels and one
deficit $0\le d<k$ with the following properties.

* Every $A\subseteq L$ is $S\cap L$ for an inclusion-maximal
  safe $S$ of $H$ of size $C-d$. One can prescribe witnesses
  for all patterns such that distinct witnesses differ on more
  than $m$ points of $D$ in symmetric difference.
* Fix any such witness $S$. Within $S\cup L$ there are at least
  $\lceil (|L-S|-d)/3\rceil$ vertex-disjoint original forbidden
  cliques, each using both a missing label and a point of $S-L$.
  Section 3 gives a simultaneous forced-omission consequence.

In the first assertion one can start with **any fixed rule**
that chooses one intrinsic survivor for each allowed deletion
and then any maximal extension in $H$. All witnesses come from
the image of that rule. The rules can even optimize a secondary
objective. They must be fixed before the hidden tests.

## 2. The sampling argument

Always delete the heavy points $B=\{v:w_v\ge 2/b\}$. For each
other support point $v$ put $p_v=bw_v/2$. Independently put
it into a sample $D$ with probability $p_v$. Colour each sampled
point red or blue by an independent fair coin. Reveal only
$Y=B\cup\{\text{red points}\}$ to the response rule.

We have $|B|\le bw(B)/2$, so $\mathbb E|Y|\le b/2$ and
$\Pr(|Y|\le b)\ge1/2$. For such a deletion choose its prescribed
intrinsic survivor $R_Y$ and extension $S_Y$. Given $Y$, blue
indicators on $R_Y$ remain independent, with probabilities
$$
                 \frac{p_v}{2-p_v}\ge bw_v/4
$$
for positive weights and zero otherwise. Thus the conditional
mean number of blue hits is at least $bt/4$. The probability
of fewer than $h$ is at most $\exp(-bt/32)<1/2$ by the elementary
Bernoulli lower tail. Indeed for mean $\mu$ the expectation
of two to the negative count is at most $\exp(-\mu/2)$, so
the probability of a count below $\mu/2$ is at most
$\exp(-(1-\log 2)\mu/2)\le\exp(-\mu/8)$.

Consequently with probability at least $1/4$ the deletion
succeeds and the response meets at least $h$ blue points.
Since $\mathbb E|D|\le b/2$, the probability of $|D|>4b$ is at
most $1/8$. Fix a sample of size at most $4b$ on which at least
a fraction $1/8$ of the fair colourings succeed with these hits.

For this fixed sample, every successful extension has at least
$h$ sampled points and contains at most $k-1$ red points, since
$R_Y$ avoids red and extension adds at most $k-1$ vertices.
For any **fixed trace** of size at least $h$, at most a fraction
$2^{-h}V(h,k-1)$ of all colourings can work for it, by looking
at any $h$ of its points. This counting step does not condition
the colours on the actual extension. Some common deficit therefore
has at least
$$
                  \frac{2^h}{8kV(h,k-1)}
$$
different successful traces. Take a maximal subfamily at pairwise
symmetric difference greater than $m$. Its radius-$m$ balls cover
the list. By (2) more than $V(4b,m)$ traces remain.

For completeness, a finite family of sets shatters at least as
many subsets as its cardinality. Split at a coordinate and erase
it. The union of the two projected families supplies shattered
subsets without that coordinate, their intersection supplies
subsets with it appended. Induct using inclusion-exclusion for
the two sizes. Here shattering means realizing every subset as
a trace. Thus the separated list shatters at least $m+1$
coordinates. Restrict to any $m$ of them. This proves the first
assertion.

## 3. Actual simultaneous omissions

The full pattern makes $L$ safe. For any prescribed state $S$,
a transversal of all forbidden cliques in $S\cup L$ costs at
least $|L-S|-d$, by the cap. The union of any maximal disjoint
packing is such a transversal. Each clique has size at most three
and lies in neither $L$ nor $S$, proving the second assertion.
A bare pair here must be bare in $H$ itself.

Take the zero state $S_0$ missing $L$. For each packed clique
$K_i$ put $A_i=K_i\cap L$ and $B_i=K_i\cap S_0$. These are
nonempty and have size at most two. For **every** subset $J$
of records one of the common-deficit witnesses contains exactly
$\bigcup_{i\in J}A_i$ on $L$. For each $i\in J$ it must omit
at least one point of $B_i$. These payments are distinct.
The zero state contains all $B_i$ simultaneously. There is no
promise that every inactive $B_i$ stays present in every other
state.

One can reserve multiplicity as well. Freeze half the labels
free, and use only records avoiding that half, by first applying
the packing proof to $S_0$ and the other half of $L$. Each
pattern of activations now has at least $2^{\lfloor m/2\rfloor}$
different extensions of the same size in the separated list.
More generally, fixing any $u$ labels leaves $2^{m-u}$ states,
and choosing witnesses for the $2^u$ patterns with the other
bits fixed makes their pairwise distances outside the $u$ labels
greater than $m-u$ on the sample.

## 4. At the least failing cap

Use $n>M(C)$, where $M$ is triangle-free Ramsey order, and
$b=n-M(C-k)-1$. The deletion hypothesis follows from smaller-cap
comparison. One may spend any common preliminary deletion and
reduce $b$ by its order, taking intrinsic safety and the weights
in the resulting host.

If $b\to\infty$, $k=o(b)$ and $t\ge1/2$, take
$m=\lfloor b/512\rfloor$. Indeed $h\ge b/16-1$,
$\log_2 V(h,k-1)=o(b)$ and
$$
 2\log_2 V(4b,m)
 \le 2m\log_2(4eb/m)
 \le (2/512)\log_2(2048e)b < b/16 .
$$
Here $V(n,j)\le(en/j)^j$ follows by evaluating
$(1+j/n)^n$ and retaining terms through $j$. Thus (2) holds
eventually. For any fixed positive lower bound on $t$ the same
proof works with a sufficiently small positive constant in place
of $1/512$. For growing $k$ the full budget automatically has
$k=o(b)$ by $b\ge M(k)$ and [Ramsey growth](RankLoss.md).

In particular if the half bound fails, use optimal weights.
The entire construction is inside the same positive support for
the label coordinates. Every two support points co-occur under
the optimal law, so none of their mutual edges is bare. The
common-deficit extensions themselves need not belong to that
law. The surviving obstruction below the price range of
[CrossingWitnesses](CrossingWitnesses.md) must therefore allow
all the patterns above while every safe $r$-set still meets the
heavy prefix in more than $b$ points. For exact maxima the
conclusion applies whenever their deletion price grows.

## 5. A finite reduction test and its limit

For any given weights and response rule, failure to realize the
conclusion under (2) means either an allowed deletion has no
intrinsic survivor or a safe $r$-set weighs less than $t$.
At a least failure the former would contradict smaller-cap
comparison. For the latter, if the dimension bound fails for
the full family of maximal extensions for **every** choice of
support, minimax gives a law with largest marginal below $t$.
It suffices to test the full ground set as a possible label
universe for that implication.

The disjoint records impose genuine one-way losses, but those
losses have not been converted to a cap-preserving order gain.
The argument leaves bounded deletion prices and the possibility
of large shattered sets open. [Finite checks](survivor_cube.py)
test the two-colour count and the simultaneous witnesses. This
is a paper proof.
