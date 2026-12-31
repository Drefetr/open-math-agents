# How many exchanges can share one trimming?

[LayerPacking](LayerPacking.md) gives many batches on each of a prescribed family of layers. Here we bound the union of **all** entrants possible around one trimming, including incompatible exchanges and all alternative ways to pay for them. The relevant deficit on a peeled layer starts at zero even when that layer is far below the global cap.

There is a quantitative obstruction to combining the batches. For a trimming of size $d$ on a prescribed maximum at Ramsey order, the fraction of the exterior accessible by one further omission is at most
$$
                   O\left(\frac{(d+1)\log C}{C\log(d+2)}\right).
$$
The bound applies to any fixed positive-density exterior. A family reaching almost the entire table in LayerPacking must therefore use many different trimmings **on most of those same layers**. We give a radius and a nonuniform price version, and a direct test for exceeding the cap.

## 1. The finite test

Freeze conflicts (bare edges and triangles) in a four-clique-free graph of safe cap $C$. Hence degrees are at most $C$. Work inside any region of frozen rank $c\le C$. Let $S$ be safe there, $a=c-|S|$. Write $X_q(S)$ for all exterior points in this region which fit after at most $q$ omissions from $S$. In particular every point outside $S$ in any safe $U$ with $|S-U|\le q$ lies in this set. No common choice of $U$ is necessary.

Take any $N$ such entrants and one successful request $D_x\subseteq S$ per entrant. Discard non-neighbours of $x$ from its request. Choose numbers $0<p_i\le1$ at points of $S$, and integers $s_i\ge1$. Put
$$
  P=\sum_i p_i,\qquad
  L=\sum_x\sum_{i\in D_x}s_i^{-1/2},\qquad
  \rho=\min_x\prod_{i\in D_x}\frac{p_i}{2s_i}.
$$
Use nonempty entrant lists. For any $B>0$,
$$
 \boxed{\quad
 \rho N f\left(\rho(C+2BL/N)\right)\le a+P+L/B .
 \quad}                                                            \tag{1}
$$
One can always use $f(z)=1/(1+z)$. One can also use $f(z)=\gamma\log(z+2)/(1+z)$ with a sufficiently small absolute $\gamma>0$ by [Davies et al., Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5). This second choice is an external preprint input. Both functions are decreasing and convex. The first follows by keeping vertices preceding all neighbours in random order and applying Jensen.

**Proof.** This is the hard-user update of [LinkSplitting](LinkSplitting.md) with individual floors and resolutions and no easy users. Start with weight one at each entrant. At $i$ let $Z$ be the weight of the users requesting $i$. Delete $i$ with probability
$$
                u=\max(p_i,\min(1,Z/(B\sqrt{s_i}))).
$$
At $u=1$ leave weights unchanged. Otherwise peel neighbourhoods in the user graph of remaining weight above $Z/s_i$, keeping the threshold fixed. There are at most $s_i$ such independent classes since all users see $i$ and the graph has no four-clique. On deletion retain the remainder with probability $1/2$, or each peeled class with probability $1/(2s_i)$, retaining nobody with leftover probability. Without deletion retain no users. Set unretained user weights to zero and divide retained weights by their full inclusion probabilities. Other weights do not change.

The means stay one, the maximum is at most $1/\rho$, and positive weight certifies all requested deletions. Expected deletions cost at most $P+L/B$. Only edges with both ends in the remainder can increase the conditional expected ordered edge weight among users. Their expected contribution at $u<1$ is at most
$$
                   2 Z^2/(u s_i)\le 2 B Z/\sqrt{s_i}.
$$
Edges with one user have unchanged expectation. Hence final expected ordered edge weight is at most $CN+2BL$.

Sample independently given the weights with probabilities $\rho w_x$. The expected order is $\rho N$ and expected ordered edge count is at most $\rho^2(CN+2BL)$. Applying the independence bound and Jensen with outcomes weighted by sample order gives the left side of (1) as a lower bound on expected independence. Every independent subset fits beside the undeleted part of $S$, giving the right side. A strict reverse inequality actually constructs a larger frozen-safe selection in some outcome. For a global maximum this exceeds the original cap.

## 2. A polynomial bound without the preprint

For $q\ge1$ take $s_i=64q^2$, $B=C$. Then $L\le N/8$. If all request products are at least $1/C$, use sample multiplier $1/C$ in the proof. The elementary version yields
$$
                  (4/9-1/8)N/C\le a+P .
$$
In particular, using the same floor $128q^2 C^{-1/q}$ everywhere gives
$$
       \boxed{\quad |X_q(S)|\le 4C(a+128q^2 C^{1-1/q}).\quad}       \tag{2}
$$
If the floor exceeds one, the same bound is trivial from $|X_q(S)|\le C|S|+|X_0(S)|$ and $|X_0(S)|\le (C+1)a$ by greedy independence. For fixed $q$ at a maximum the exponent is $2-1/q$. This estimate does not need Ramsey growth.

One may charge very popular omissions only once. For example, given any set $F\subseteq S$ of frequent contacts, take the base $S-F$, increase $a$ by $|F|$ and count only omissions outside $F$. More generally, (1) can exploit fractional prices. For $s_i=64q^2$ it suffices that every request has
$$
              \sum_{i\in D_x}\log(128q^2/p_i)\le\log C.
$$
The same budget $4C(a+P)$ bounds their entire union. Prices must be common to the family.

## 3. The logarithmic saving at larger deficits

Put $t=\max(a,128q^2 C^{1-1/q})$. When $t\le C$, take the uniform floor $t/C$ and the same resolutions. Set $z=C(t/(128q^2 C))^q\ge1$. Then
$$
             |X_q(S)|=O\left(\frac{C(a+t)}{1+\log z}\right).         \tag{3}
$$
Indeed use multiplier $z/C$ in (1). For $z$ above an absolute constant the logarithmic lower bound absorbs $L/C\le N/(8C)$. For bounded $z$ use (2). In particular, for fixed $q$ and $a\ge C^{1-1/q+\epsilon}$ this costs $O_{q,\epsilon}(Ca/\log C)$.

For **one** omission there is also a direct argument exposing the obstruction inside each group. Assign every entrant requiring one deletion to one successful owner $i$, necessarily a neighbour. Its group is triangle-free, and any independent subset of the group has size at most $a+1$. Hence its maximum internal degree is at most $a+1$, since neighbourhoods there are independent. The free entrants form a separate group of independence at most $a$.

Select the paying groups independently with probability $p=\min(1,(a+1)/C)$. With $N_1$ paying entrants the expected order is $pN_1$, and the expected ordered edge count is at most
$$
                 pN_1(a+1)+p^2 C N_1 .
$$
Expected independence is at most $a+p|S|\le 2a+1$ by paying the selected owners once. Jensen and the preprint bound therefore give $N_1=O(C(a+1)/\log(a+2))$. The free group costs $O(Ca/\log(C+2))$ by the same input. In sum
$$
             |X_1(S)|=O(C(a+1)/\log(a+2)).                           \tag{4}
$$
At $a=0$ every owner group is a clique of size at most two, so the elementary bound is $2|S|$. For a family of prescribed one-for-one returns at a common trimming one can also force simultaneous **net gain** at least $pN_1 f(a+1+pC)-p|S|$ above the trimmed size. This is expected independence less the expected number of paid owners. A gain above $a$ is impossible.

## 4. Applying the bounds to one actual table

Let $T$ be a maximum in the chosen region. A trimming $D\subseteq T$ serves $x$ if $x$ can be inserted into $T-D$ after at most one more omission. This includes all individual entries in the private menus of LayerPacking. Give trimmings a directed cover by centres $F\subseteq T$ with
$$
                  |F|\le d,\qquad |D-F|\le q-1
$$
for at least one centre per trimming. The centre may omit points that a served trimming keeps. Every outsider served there belongs to $X_q(T-F)$, simply by paying $D-F$ and the possible final omission. Thus if $h$ centres cover the trimmings reaching $A$ distinct outsiders, then
$$
           A\le 4h C(d+128q^2 C^{1-1/q}).                           \tag{5}
$$
For $q=1$ the preprint version gives $A=O(h C(d+1)/\log(d+2))$ by monotonicity. The centres need not themselves be used trimmings, nor do the outsiders need simultaneous extensions. These bounds even apply to completely different exchanges realizing the same table.

Take the successive frozen maxima of [LayerPacking, Section 4](LayerPacking.md#4-how-many-bases-and-how-much-reuse), using $b=m$ and sufficiently small fixed exceptional fraction. Each $T_i$ is maximum on $T_i\cup X$, regardless of its own global deficit. Since each outsider occurs at most once per layer and the total shortfall is at most $\eta mn$, all but $2\eta m n/|X|$ layers reach at least $|X|/2=\Omega(n)$ distinct outsiders. This statement uses the same table throughout. Its existence also follows without the preprint at the increased load in LayerPacking.

Consequently on each such layer, for $q=1$ and $d=o(C)$ the number of centres diverges. More explicitly it is at least
$$
             \Omega\left(\frac{C\log(d+2)}{(d+1)\log C}\right)
$$
using (4). Even without the preprint, for any fixed $q$ and $d\le C^{1-1/q}$, (5) requires $\Omega_q(C^{1/q}/\log C)$ centres. For instance with $d\le C^\alpha$, $0<\alpha<1$, one can greedily extract that many actual trimmings with each later one omitting at least $q$ points outside every earlier one whenever $\alpha\le1-1/q$. Use each chosen trimming as a centre until the family is covered.

## 5. Simultaneous separation of actual erasure witnesses

There is an application with no prescribed layer packing. Choose the [maximum-order extremizer](DistanceRecovery.md#1-which-extremizer) with the two tie-breaks there. It has no isolates, since an isolate would give $n\le1+M(C-1)\le M(C)$ by smaller-cap comparison. For every edge $uv$ fix any safe $(C+1)$-set $W_{uv}$ after erasing that edge. These exist by minimality, and every original conflict in $W_{uv}$ contains $uv$. Thus both endpoints occur and deleting either one gives an original maximum.

For **any** safe $S$ of deficit at most $d$, the union of all witnesses with $|S-W_{uv}|\le q-1$ lies in $S\cup X_q(S)$. Indeed for each point of the witness choose the endpoint deletion retaining it. This is why even incompatible erasures can be tested with one centre.

It follows that $h$ such centres covering all the witnesses must satisfy
$$
                n\le h\big(C+4C(d+128q^2 C^{1-1/q})\big).             \tag{6}
$$
In particular for fixed $q$ there are $\Omega_q(C^{1/q}/\log C)$ pairwise separated witnesses even when each was chosen adversarially. Start with any witness, use one of its endpoint deletions as the next centre, and choose a witness for an edge incident to a point outside the union of the centres and their accessible sets. This continues while the right side of (6) with $d=0$ is less than $n$. Each earlier witness has at least $q$ points outside the new one, and equal sizes give the converse. One can even take the edges vertex-disjoint at the same order of magnitude. For a matching simply exclude the closed neighbourhoods of the $2h$ used endpoints as well, paying only $2h(C+1)$ more in (6).

### Reserving the omissions across the entire sequence

For fixed integer $q\ge 1$, put $r=\lceil(q+1)/2\rceil$. There are
$$
 h=\Omega_q\left(\min\{C^{1/q}/\log C,\ (C/\log C)^{1/2}\}\right)
$$
mutually anticomplete exterior conflicts $P_j$ with an oriented edge $x_jy_j$ in each, and actual erasure witnesses $W_j$ for these edges. Write $S_i=W_i-\{y_i\}$. For each $i<j$ there are $r$ disjoint blockers of $x_j$ in $S_i$, each a singleton or pair completing an original conflict. Reservations are disjoint between different arrival stages $j$ and avoid all chosen cliques. No later clique sees a previously reserved blocker. Within a single arrival, different earlier maxima can share points. We account for that overlap below. Moreover $|W_i-W_j|\ge q$ for every $i<j$.

Here the adversary may choose the erasure witness after the edge is named. Suppose $j-1$ cliques have been chosen. Let $B$ contain their vertices and all reserved points, so $|B|\le 3h+2r\binom h2$. Exclude its closed neighbourhood. Also exclude each $S_i$ and $X_q(S_i)$ at zero deficit. No trimming by $B$ is needed because a new entrant outside its closed neighbourhood has no blocker using any point of $B$. At most
$$
              O_q(h^2 C + h C^{2-1/q})
$$
points are excluded by (2). Taking the constant in $h$ sufficiently small leaves more than $C$ points by Ramsey order. They contain a frozen conflict. Choose it as $P_j$ and either orientation of any edge on it. Every earlier centre $S_i$ needs more than $q$ omissions to take $x_j$. Since $S_j$ contains $x_j$, this proves the witness separation after allowing one point for $y_j$.

For each $i<j$ take any maximal disjoint list of blockers of $x_j$ in $S_i$. Its union suffices for insertion, so it has at least $r$ members. Reserve any $r$. They avoid the new clique because it was chosen outside every $S_i$. Each forces a missing point in $S_j$. Let $U_j$ be the union of those reserved sets minus $S_j$, and $m_j(z)$ count earlier $S_i$ containing $z$. Then
$$
             \sum_{z\in U_j} m_j(z)\ge r(j-1),\qquad
             U_j\subseteq N(x_j)-S_j.
$$
The $U_j$ are pairwise disjoint. In particular with $D=\sum_j|U_j|$ and $H=r\binom h2>0$, Cauchy gives
$$
      \sum_{i<k}|S_i\cap S_k|
          \ \ge\ \sum_j\sum_{z\in U_j}\binom{m_j(z)}2
          \ \ge\ \tfrac12(H^2/D-H).
$$
Use the actual sum of multiplicities in Cauchy and then monotonicity above $D$ (if $H<D$ the bound is trivial). Thus reducing the distinct omission count forces repeated membership on the very points lost at arrival.

One may also impose the same $r$ reservations at every arrival on each of $h$ **prescribed disjoint successive frozen maxima**. Choose those layers before the process. Exclude their union, and for each layer exclude the radius-$q$ set around the whole layer in its own residual region. All available candidates belong to every such region. The same order estimate works since the local deficit is zero and the reservation budget is still $O_q(h^2)$. For these additional layers alone there is no within-stage overlap, so each $S_j$ omits $rh$ distinct reserved points there. Overlap with the witness maxima in that same stage is allowed.

This resolves a limitation of merging private batches. Even letting each entrant make its own last swap cannot compress a dense layer into one sublinear trimming. It does not exclude a different recovery using the distributed trimmings. No cap comparison is claimed. [Finite checks](exchange_radius.py) test the common-trimming implication and the owner calculation.
