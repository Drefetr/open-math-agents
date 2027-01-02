# The logarithmic scale for local growth of maximal selections

The count in [PairedRecovery](PairedRecovery.md) is **automatic** at its stated depths. In fact starting at any one large safe set, one can get that many separated maximal selections without splitting vertices or assuming extremality. This limits what can be inferred from the count. The actual simultaneous failures of allocations in [SplitSupports](SplitSupports.md) carry additional information.

There is a sharp distinction at smaller deficits. Even at order $(1-o(1))M(C)$ there are triangle-free examples with a unique maximum and no second maximal selection through any prescribed $o(\log C)$ deficit. Here $M(C)$ is the maximum triangle-free order at independence at most $C$. All logarithms are natural.

## 1. A finite bound starting anywhere

Take any four-clique-free graph of safe rank at most $C$. Safe selections avoid bare edges and triangles, maximal means inclusion-maximal. Fix any safe $B$ of size $C-a$. Take an arbitrary pool of $N$ outsiders each having at most $t$ neighbours on $B$, with $t\ge1$. Choose integers $p>h\ge0$ with $p(C+1)\le N/2$. Write $w=a+pt$.

There is a family of maximal selections at one common deficit $d\le w$, with $|S-S'|>h$ between distinct members, of size at least
$$
 \boxed{\frac{1}{(w+1)2^p}\left(\frac{N}{2w}\right)^{p-h}.}          \tag{1}
$$
Each member omits at most $pt$ points of $B$ and contains at least $p$ pool vertices.

Indeed choose $p$ independent entrants sequentially, drawing uniformly outside the closed neighbourhoods of earlier choices. Degrees are at most $C$ by safety of neighbourhoods. Every step has at least $N/2$ choices. Delete from $B$ just the union of neighbours of the entrants. The resulting selection with the entrants is safe. Extend arbitrarily to a maximal selection. These extensions have at most $w$ points outside $B$ by the rank bound.

At each attained size take a maximal separated family of the possible extensions. Every outcome is within $h$ omissions of a representative on its own level. For a fixed representative at least $p-h$ draws must therefore land among its at most $w$ outsiders. Specifying positions costs at most $2^p(2w/N)^{p-h}$ by conditional probabilities. Sum over the representatives and levels. This proves (1) and allows the extension to depend adversarially on the draws.

## 2. Consequences at Ramsey order

Suppose the order is at least $\gamma C^2/\log C$ for fixed $\gamma>0$. Even in any prescribed positive-density region, there are $N=\Omega(C^2/\log C)$ outsiders with at most $t=O(\log C)$ neighbours on $B$, by the total incidence bound $C^2$. For $a=0$ and $h=0$, any fixed sufficiently large $p$ gives an arbitrarily high fixed power of $C$ maximal selections within deficit $O(\log C)$. Taking $h=\lfloor p/2\rfloor$ also gives separation. The implicit depth constant can depend on the desired power.

More generally suppose $a\le C^{2/3}$ and $1\ll h\le C^{1/4}$. Take
$$
              p=4h+\lceil a/h\rceil.
$$
Then $w\le C^{3/4}$ for sufficiently large $C$, so $N/(2w)\ge C$. The logarithm of (1) is at least $(p/2)\log C$, whereas $2\log C+w/h=o(p\log C)$. In particular at some deficit
$$
 d\le a+O((h+a/h)\log C)
$$
the family exceeds $C^2\exp(d/h)$.

To compare exactly with PairedRecovery, start at a maximum of its remainder. If $a\ge b$ one can simply append its triangle-free template on $2(k+1)$ vertices and gain the required order. Otherwise $a<b=O(\sqrt{(k+1)\log(k+2)})\le C^{2/3}$. For its $h\ge(\log C)^2$, the additional depth above $a$ is $o(h^2+b)$. This fits inside its $D=b+\lceil 3h+b/h\rceil 128d_0^2 h$. Thus in the only range where a split could be needed the separated-count alternative holds already. The earlier finite decoding and splitting statements remain valid.

## 3. A near-Ramsey control with a gap

For every fixed $\delta>0$ there is $\kappa>0$ and there are arbitrarily large caps $C$ with a triangle-free graph of order at least $(1-\delta)M(C)$ having exactly one maximal independent set of size above $C-\kappa\log C$, and that set has size $C$.

**Many contacts into a maximum.** Start with a triangle-free extremizer on $M(m)$ points and fix a maximum independent set $B$ of size $m$. For every fixed $\eta>0$ all but at most $\eta M(m)$ outsiders have at least $\lambda\log m$ neighbours on $B$, for some fixed $\lambda>0$ and sufficiently large $m$. Here is a self-contained sampling argument using only the [elementary triangle-free independence estimate](ExteriorContacts.md#3-a-higher-contact-scale-for-near-maxima) and [classical Ramsey growth](RankLoss.md#1-the-price-through-a-vertex).

Suppose $N\ge\eta M(m)$ outsiders have fewer contacts. Omit each point of $B$ independently with constant probability $z\in(0,1)$. Keep outsiders whose contacts were all omitted, thinning independently to marginal $\rho=m^{-1/3}$, possible for $\lambda=1/(3\log(1/z))$. Adjacent outsiders have disjoint contact lists by triangle-freeness. Thus the retained graph has expected order $N\rho$ and expected edge count at most $Nm\rho^2/2$. Its independence number is at most the number of omissions pointwise, of expectation $zm$.

For clarity, in each outcome discard vertices of degree exceeding $2m\rho$. The expected order left is at least $N\rho/2$. A triangle-free graph of maximum degree at most $D=2m\rho$ has independence number at least $c|V|\log D/D$ for large $D$. Indeed in a uniform independent set, condition outside each closed neighbourhood. With $j$ available neighbours the vertex has probability $1/(1+2^j)$ and expected selected neighbour count at least $j/4$. The sum of $D$ times the first quantity and the second is at least a constant times $\log D$ by splitting at $j=(\log_2 D)/2$. Sum over vertices. Thus $zm\ge c' N\log m/m\ge c''\eta m$, impossible on choosing $z$ small first. This argument does not require a four-clique-free independence preprint.

**Making the gap.** Fix small $\theta>0$. Include each point of $B$ in $D$ independently with probability $\theta$. With positive probability $|D|\le 2\theta m$ and all but $2\eta M(m)$ outsiders have at least $\theta\lambda\log m/2$ neighbours in $D$. Indeed on each high-contact list the lower-tail failure probability tends uniformly to zero by the variance bound. Use Markov on the number of such failures and concentration of $|D|$.

Discard exceptional outsiders. Give every point of $D$ one independent false twin with exactly its old neighbours in the remaining graph. The graph stays triangle-free. The enlarged base has size $C=m+|D|$. Any independent set containing an outsider projects to at most $m$ original points and loses at least $\theta\lambda\log m/2$ possible duplicates. If it contains no outsider, maximality forces the whole enlarged base. This proves the gap with $\kappa=\theta\lambda/4$ for large $m$.

**Order comparison.** There are arbitrarily large $m$ with
$$
 M(\lceil(1+2\theta)m\rceil)\le (1+2\theta)^3 M(m).
$$
Otherwise iterating the rounded dilation eventually contradicts $M(m)=O(m^2)$, since the iterates grow at most as a constant times $(1+2\theta)^j$ at step $j$. Choose those $m$. The retained order is at least $(1-2\eta)M(C)/(1+2\theta)^3$. Choose $\theta,\eta$ sufficiently small for the claim. No regularity of individual jumps is assumed.

For any prescribed $f(C)=o(\log C)$, take $\delta$ tending to zero and at each step choose $C$ large enough that $f(C)<\kappa(\delta)\log C$. This gives the asserted sequence at ratio tending to one. These examples cannot be maximum-order failures. Even a new leaf on a point of their unique maximum preserves the cap.

## 4. What remains useful

A polynomial census through a sufficiently large logarithmic deficit can be paid for by arbitrary independent entrants and maximal extension. This does not show that a single selection defeats a proposed allocation. In the controls all exact maxima are hit by one point, while at maximum order every independent row is avoided by some maximum. The distinction persists at vanishing relative order gap. A recovery argument based on counts needs to use the constraints on which witnesses can coexist with the proposed contacts, or genuinely shallow levels. [Finite checks](local_entropy.py) cover the two constructions. No general comparison follows.
