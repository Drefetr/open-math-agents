# A deletion law supported on the most frequent survivors

A scale screen matters for [ExteriorAnchors](ExteriorAnchors.md).
At large depths the proposed wiring can fail for a reason independent
of any relation between its targets. A whole side and all its contacts
can cost less than the Ramsey price. We give the exact screen below
and prove a distributional version. The same law controls both
avoidance of adaptive high-contact regions and separation on the
vertices of **largest response marginal**.

## 1. Where a common opening cannot work

Take a four-clique-free graph $G$ of order $n>M(C)$ at the least
failing safe cap $C$. Here $M(a)$ is triangle-free Ramsey order at
independence at most $a$. A safe set avoids triangles and bare edges.
Write $B_k=n-M(C-k)$ for $1\le k\le C$. As in
[RankLoss](RankLoss.md), deleting fewer than $B_k$ points leaves
intrinsic rank at least $C-k+1$, by smaller-cap comparison.
Disjoint union gives $B_k\ge M(k)+1$.

Suppose a replacement opens $P$, keeps $G-P$ induced and installs
sites of which $k$ are independent. Let $Z$ be $P$ together with
**all** old contacts of these $k$ sites. If
$$
                         |Z|<B_k,                                  \tag{1}
$$
there is an excess using the entire prescribed independent group.
Indeed take $C-k+1$ intrinsically safe points in $G-Z$. Restoring
vertices cannot make a supported edge bare, and no contact reaches
the selected points. The same old set works for any number of
wirings whose specified groups have contacts within the same $Z$.

In particular the reverse-order batches of ExteriorAnchors on one
side have
$$
              |Z|\le 2k-1+|I|+q(k+r\lceil k/r\rceil).
$$
The displayed bound counts labels per target across batches. Thus
when $r\le k$, $k/\sqrt{C\log C}\to\infty$ and $q=o(k/\log k)$,
(1) is automatic by $|I|\le C$ and
[Ramsey growth](RankLoss.md). This includes the polynomial example
there whenever $\gamma>1/2$. A search for actual gain from that
wiring needs a smaller depth or much more extensive contacts. The
linear gain on the below-order control is unaffected.

## 2. A finite law for arbitrary surviving choices

Here is a general selection lemma. On a finite ground set $E$ fix
$1\le b<|E|$. For each $b$-set $Y$ choose **any** nonempty
$R_Y\subseteq E-Y$. Then there is a law on $Y$, writing $R=R_Y$,
$$
 x_v=\Pr(v\in Y),\quad p_v=\Pr(v\in R),\quad
 p=\max_v p_v,\quad W=\{v:p_v=p\},
$$
such that
$$
 \Pr(Y\subseteq W)=1,\qquad
 \mathbb E e^{-\theta |Y\cap D|}
 \le\prod_{v\in D}(1-(1-e^{-\theta})x_v)                          \tag{2}
$$
for every fixed $D\subseteq E$ and $\theta>0$. In particular
$$
       \mathbb E x(R)=bp,\qquad |W|\ge b/(1-p),\qquad
       |W|\le\mathbb E|R|/p,                                       \tag{3}
$$
where $x(D)=\sum_{v\in D}x_v$. Indeed $x_v+p_v\le1$, and $b>0$
forces $p<1$ under (2).

**Proof.** For $L>0$ and input $z\in[0,1]^E$ sample $Y$ with
probability proportional to $\exp(L\sum_{v\in Y}z_v)$. The map to
the vector of inclusion probabilities of $R_Y$ is continuous into
the same cube. By Brouwer it has a fixed point $z_L$. Pass to a
convergent subsequence of the resulting laws as $L\to\infty$.
The vectors $z_L$ converge to the response marginals. Only $b$-sets
maximizing their sum of limiting marginals can have positive
probability, by the ratio formula. If fewer than $b$ vertices had
the largest marginal, all those vertices would be deleted surely,
contradicting $p>0$. Hence every deletion lies within $W$.

For completeness the product estimate holds before taking the limit.
In a fixed-size product-weight sample the inclusion indicators of
two different points have nonpositive covariance. After cancelling
their weights this is $e_{b-1}^2\ge e_{b-2}e_b$ for the elementary
symmetric sums of the remaining weights, using zero outside the
range. These coefficients are log concave by induction from the
single coefficient 1. Multiplication by $1+az$ replaces $e_i$ by
$e_i+ae_{i-1}$, and the cross term in the log concavity difference
is $a(e_i e_{i-1}-e_{i-2}e_{i+1})\ge0$ by consecutive ratios
and contiguous support. Conditioning on exclusions preserves the
product-weight form, so each further exclusion can only decrease
the chance of another exclusion. Thus joint exclusion probabilities
are at most the products of the individual ones. Expand the product
of $e^{-\theta}+(1-e^{-\theta}){\bf1}_{v\notin Y}$ over $D$ to
obtain (2), which passes to the limit.

In fact put $V_*=\{v:x_v>0\}$. **Every** $b$-subset of $V_*$
has positive probability. To see this, take two live coordinates
$i,j$. In the approximating laws the probability of including $i$
and excluding $j$ is at least the product of their respective
inclusion and exclusion probabilities, by the covariance inequality.
The limit is positive since $x_i>0$ and $x_j\le1-p<1$.
Likewise for the reverse event. Swapping the two points gives
a constant probability ratio across all deletion sets with these
statuses, equal to the ratio of the two event probabilities. Hence
it has a finite positive limit. Starting with one supported deletion,
every swap within $V_*$ preserves positive probability. This also
gives a product-weight realization on $V_*$ by taking limiting
ratios to a fixed live coordinate. No assertion is needed that
all tied vertices are live.

## 3. Dispersion or many traces on the tied coordinates

Take $Z$ as in (1), $E=V(G)-Z$, and $1\le b<B_k-|Z|$.
Choose $R_Y$ of size $C-k+1$ intrinsically safe in $G-(Z\cup Y)$.
It is safe in $G$ and still gives the excess of §1. Extend it to
any inclusion-maximal original safe $S_Y$. There are at most $k-1$
additions. In particular the tied coordinates in (2) refer to
actual old parts of excesses, before extension.

Put $a=bp$. For any fixed $F\subseteq V(G)$ and $u\ge0$,
$$
 \Pr\{|(F-S_Y)\cap W|\le u\}
 \le \exp\big(\theta(k-1+u)-(1-e^{-\theta})x(F\cap E)\big).         \tag{4}
$$
Indeed the event forces $|Y\cap F|\le k-1+u$, since $Y\subseteq W$
and $Y\cap R_Y$ is empty. Apply (2). This holds for each fixed
centre, without conditioning the deletion on its response.

If $a\ge16k$, there are at least
$$
                     (p/2)\exp(a/8)                               \tag{5}
$$
maximal extensions with pairwise symmetric differences **on $W$**
greater than $a/16$. Each contains an actual response with
$x(R_Y)\ge a/2$. Indeed these responses have probability at least
$p/2$ by (3) and $x(R_Y)\le b$. Take a maximal separated list
among their extensions. Its balls cover these outcomes. At each
centre use (4) with $\theta=1,u=a/16$ and $x(F\cap E)\ge a/2$.
Each ball has mass at most $\exp(-a/8)$. This proves (5).
The tied region has size at most $(C-k+1)/p$. In fact (4) and
(5) hold with $V_*$ in place of $W$ throughout the distance tests,
as every deletion is supported there.

In the other direction **the same law** has, for any prescribed
region $D$ and nonnegative vertex weights $w$,
$$
          \mathbb E |R_Y\cap D|\le p|D|,\qquad
          \mathbb E w(R_Y)\le p\sum_v w_v .                         \tag{6}
$$
In particular for $a<16k$ the common upper marginal is below
$16k/b$. This uses no assumption on the number of possible responses.
The structural content beyond an arbitrary fractional deletion
as in [PaidUnions §3](PaidUnions.md) is that the deletion lives on
the top level of the very response law being tested. In the large
case (5) localizes the separation to that level.

### A consequence below the whole-row scale

Even for $k\to\infty$ arbitrarily slowly with $k=o(C)$, take
$Z=\varnothing$ and $b=M(k)$, which is strictly below $B_k$
and $n$. Either (5) gives $\exp(\Omega(k))$ extensions separated
by $\Omega(k)$ on a live set of size $O(Ck/\log k)=o(n)$,
or a single law on original safe sets of size $C-k+1$ has every
marginal $O(\log k/k)$. In the latter case any region of size
$O(C)$ has expected intersection $o(C)$, and so does its
intersection with the maximal extensions, at cost at most $k-1$
extra points. In the concentrated regime of OrderedOpenings, the
expected weight of the extensions is at most
$O(\log k/k+k/C)$ since the largest point weight is $O(1/C)$.
Thus a response can have vanishing weight even when every exact
maximum weighs nearly two thirds. This conclusion requires no
large preliminary deletion. In the packing alternative the size
bound on the live set follows from (3) and $p\ge16k/M(k)$.
The exponential factor absorbs $p/2$ since $M(k)=O(k^2)$.

## 4. Returning to the high-contact obstruction

Take $Z$ containing $P,A,B$ and all labels used by either side of
the prescribed wiring. If $|Z|\le M(k)/2$, use
$b=\lfloor M(k)/2\rfloor\ge1$. Every $R_Y$ answers **both** sides
separately. Suppose $a<16k$. For any union $X$ of at most $q+2$
earlier safe sets (including the rows), the number of vertices
with more than $D$ neighbours in $X$ is at most
$(q+2)C^2/(D+1)$, since each neighbourhood is safe.
By (6) some response has an extension $S$ with at most
$$
             k-1+\frac{16k(q+2)C^2}{b(D+1)}                       \tag{7}
$$
points in the entire region (7) of ExteriorAnchors, including
$A\cup B\cup P$. The latter set is avoided before extension.
One can choose $X$ after the law, then choose the response.
The estimate does not promise one response for all future $X$.

For example take $k=\lfloor C^{3/5}\rfloor$,
$q=r=\lfloor C^{1/25}\rfloor$, $D=\lfloor C^{12/25}\rfloor$.
The batch loss $2rqD=o(k)$ and the required label supply there
is $o(C)$. The whole $Z$ costs $O(C+qk)=o(M(k))$. The right side
of (7) is $O(C^{24/25}\log C)=o(C)$. Hence the construction can
be iterated through $q+1$ responses without the early concentration
stop, **unless** some step supplies (5). At such a step there are
$\exp(\Omega(k))$ extensions separated by $\Omega(k)$ inside
one tied set of order $O(Ck/\log k)=o(n)$, since
$p\ge16k/b$ and $n>M(C)$. In the iteration each law can be built
afresh after choosing all earlier sets. All old parts are intrinsic
survivors in the original graph after explicit deletions.

This clarifies the limitation. In this range the output is already
ruled out by (1), even if early stopping never occurs. To gain order
one must defeat the deletion screen as well. The finite law also
works at smaller depths with any affordable $Z$, including $Z$
empty, where it describes near-maxima without promising that they
answer an unaffordable wiring. Neither alternative settles the
Ramsey comparison.

[Checks](survivor_law.py) test the sampling inequality and an
asymmetric equilibrium, as well as actual graph survival and
restoration. This is a paper argument.
