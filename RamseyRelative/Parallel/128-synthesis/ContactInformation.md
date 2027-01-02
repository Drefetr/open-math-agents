# Charging the deficit instead of bounding the trace list

The site assignment in [ExcessLaw](ExcessLaw.md) had to expand on an advance list of size $\exp(o(u))$. Here the list can include **every maximal safe selection**, with no size hypothesis. A deficit of $a$ buys $a+1$ units in the exponent before charging sites that miss the trace. At a first failure the law of actual excesses also works with **every compression chosen afterwards**. We separate the information used to identify the deletion and regions from the information used to adapt to the wiring.

The tradeoff is site order. The direct construction below gives $\Omega(c^2/\log^2 c)$ sites at logarithmic price per unit. Section 4 has a linear-size host on which exponentially many traces are essential to the old list hypothesis at linear width, and the new weighted sum pays.

## 1. Finite contact rule

Fix a four-clique-free graph $H$ of safe cap $c$, where safety excludes triangles and bare edges in the indicated graph. Delete $Y\subseteq V(H)$ and use a triangle-free graph $F$ of $m\ge1$ new sites, independence $s\ge1$ and maximum degree $g$. Give each site $v$ a region $X_v$ of old points, with maximum degree at most $\Delta$ in $H[X_v]$. These regions may overlap arbitrarily.

Fix an integer $b>2s$. Write
$$
   D_0=\max(1,g+\Delta),\qquad
   \lambda=\frac{b-2s}{4D_0}-\log(2mc)>0.                              \tag{1}
$$
For any fixed $A\subseteq V(H)$ of size at most $c$ put
$$
   a_A=c-|A|,\quad D_A=|A\cap Y|,\qquad
   B_A=|\{v:|A\cap X_v|<b\}|.
$$
There is a single random installation of bare contacts satisfying, for every $A$,
$$
 \Pr(\text{some safe excess has exterior contained in } A\mid Y,(X_v))
       \le \exp\{-\lambda(a_A+D_A+1-B_A)_+\}.                           \tag{2}
$$
In particular a sum of these bounds below one over the maximal safe selections of $H$ suffices to install all sites at cap $c$. Sets with $a_A+D_A\ge s$ can always be omitted. The sum may instead be over any cover by sets of size at most $c$ under containment of possible exterior parts.

### Sampling all contacts together

Use the graph of possible incidences $(v,x)$ for $x\in X_v-Y$. Join incidences with the same site and adjacent old points, or the same old point and adjacent sites. Its maximum degree is at most $D_0$. Draw an independent set $I$ with probability proportional to $z^{|I|}$, $z=1/D_0$. Install exactly those incidences. No triangle uses any new edge. Thus all new edges are bare and every safe exterior part was safe in $H$.

For clarity, in any induced part of the incidence graph, the ratio of total weight to the weight after removing a vertex is at least $1+z/(1+z)^{D_0}$. Indeed configurations using that vertex have weight $z$ times the weight after removing its closed neighbourhood, and its neighbours have at most $(1+z)^{D_0}$ possible extension weight. Iterating removal shows that any $t$ prescribed incidences are all absent with probability at most
$$
       (1+z/(1+z)^{D_0})^{-t}\le \exp(-t/(4D_0)).
$$
The last inequality follows from $(1+1/D_0)^{D_0}\le e$ and $\log(1+x)\ge x/(1+x)$. There is no independence assumption between missed contacts.

### Counting the unpaid sites

For an excess with exterior $T\subseteq A$, the selected sites are independent. Write $j$ for the number selected with $|A\cap X_v|\ge b$. The other sites contribute at most $B_A$. Therefore
$$
          |(A-Y)-T|\le j-(a_A+D_A+1-B_A).
$$
If $l=a_A+D_A+1-B_A>0$, then $j\ge l$ and the contacts of these $j$ sites in $A-Y$ lie in a set of at most $j-1$ points. Also $D_A<s$. Pad this set to size $j-1$, possible since each of these regions still has at least $b-D_A$ points there. For any fixed sites and padded set at least $j(b-2s)$ incidences must be absent. The union bound is at most
$$
 \sum_{j=l}^s m^j c^{j-1}\exp(-j(b-2s)/(4D_0))
          \le\sum_{j=l}^\infty 2^{-j}e^{-\lambda j}\le e^{-\lambda l}.
$$
This proves (2). The same proof works for a smaller trace $A$ **without** $T\subseteq A$ if the test instead requires $|A-T|\le c-|T|-a$ for some specified $a\ge0$. In that case use $a$ in place of $a_A$. This last version is for the installation test. We use containment in the information theorem.

## 2. A law with no advance list

Suppose no $k$-point deletion with this template and bare contacts can keep cap $c$, where $1\le k<|H|$ and $s<c$. This holds on a maximum-order first failure with $c=C$ whenever $k<m$, since otherwise order increases. On a host of order $N-p_0$ and fewer marks than the minimum-marked maximizer of order $N=L(C)>M(C)$, it suffices that $m-k>p_0-1$ at $c=C$, or $m-k>M(c)-N+p_0$ at $c<C$.

There is one experiment with $W=(Y,(X_v))$, the random incidence set $I$ of §1 and a safe excess $T\cup J$ of size $c+1$. Write
$$
 p_x=\Pr(x\in T),\quad p=\max_x p_x,\quad
 e_*=\min_{\Delta(H[X])\le\Delta}\Pr(|T\cap X|<b).
$$
Here $p\ge(c-s+1)/|H|$. The deletion is supported on points with marginal $p$. The site regions are independent draws from one law on minimizers of $e_*$, independent of $Y$.

**After fixing this experiment**, take any possibly randomized description $A$ with $T\subseteq A$ and $|A|\le c$, even one depending on all the data. Examples include $T$ itself or any maximal safe extension in $H$. Define
$$
 U=\mathcal I(A;W),\qquad V=\mathcal I(A;I\mid W),\qquad
 \bar a=\mathbb E(c-|A|).
$$
Here $\mathcal I$ denotes mutual information in nats. Then for every $\theta>0$,
$$
 \boxed{\ (1-e^{-\theta})kp+\theta(\bar a+1)
 \le U+\min\left\{\theta s,\quad
       m\log(1+(e^\theta-1)e_*)+\frac{\theta}{\lambda}V\right\}. \ }       \tag{3}
$$
In particular $U+V\le H(A)$, but wiring information in the second bound costs only $\theta/\lambda$ per nat. There is no union bound over descriptions in (3).

### Proof

Fix a deterministic choice of excess for every outcome. Use [the coupled fixed point](ExcessLaw.md#3-coupling-the-two-optimizations) with the whole $T$ in place of its chosen subset. Explicitly, from a trial law of replies draw $Y$ with weights proportional to $\exp(t\sum_{x\in Y}p_x)$ on $k$-sets, and the regions independently with weights proportional to $\exp(-t\Pr(|T\cap X|<b))$. Then draw $I$ by §1 and return the chosen excess. This map on the finite probability simplex is continuous. Take a Brouwer fixed point and pass to a converging subsequence as $t\to\infty$. The limiting supports maximize the deletion score and minimize the region score by the probability ratios. There are more than $k$ points of maximum positive marginal, since otherwise each would always be deleted despite occurring in $T$. Thus for $x(S)=\sum_{y\in S}\Pr(y\in Y)$,
$$
                      \mathbb E x(A)\ge\mathbb E x(T)=kp .
$$
This is a marginal price, distinct from the actual intersection $D_A$.

We use relative entropy $\mathrm{KL}(P\Vert Q)=\sum P\log(P/Q)$. For any score $f$ one has $\mathbb E_P f\le\mathrm{KL}(P\Vert Q)+\log\mathbb E_Q e^f$ by Jensen. If $P$ is supported on an event of $Q$-probability $q$, the entropy is at least $-\log q$ by conditioning $Q$ there. Mutual information is the average relative entropy of conditional laws from their marginals, also within each conditioning fibre.

At fixed $A,W$, the conditional law of $I$ must give an excess covered by $A$. Relative to the original law given only $W$, (2) therefore gives
$$
             V\ge\lambda\,\mathbb E(a_A+D_A+1-B_A)_+.                    \tag{4}
$$
For a fixed description $A$ under the original law of $W$,
$$
 \mathbb E e^{-\theta D_A}\le e^{-(1-e^{-\theta})x(A)},\qquad
 B_A\sim{\rm Bin}(m,q_A),\qquad
 q_A=\Pr_{X}(|A\cap X|<b)
$$
where $X$ is a fresh draw from the limiting region law. The first estimate is the product-weight deletion bound of [SurvivorLaw §2](SurvivorLaw.md), passing to the limit. These two counts are independent for fixed $A$. Also $\mathbb E q_A\le e_*$ by containment and optimality of the fresh draw.

Apply the entropy score bound to $W$ conditional on $A$ relative to its original law. Use first $-\theta D_A$, then $\theta(B_A-D_A)$. Average over $A$ and use concavity of the logarithm. This yields
$$
 (1-e^{-\theta})kp\le U+\min\{\theta\mathbb E D_A,\quad
 m\log(1+(e^\theta-1)e_*)+\theta\mathbb E(D_A-B_A)\}.
$$
Since $a_A+D_A+1\le s$ always, this and (4) give (3). The chain rule $U+V=\mathcal I(A;W,I)\le H(A)$ follows by expanding the definitions.

## 3. Scale and interpretation

For any fixed $K>0$ take $b=\lfloor c/4\rfloor$, $\Delta\le\epsilon c/\log c$, and $m=\lfloor\eta c^2/\log^2 c\rfloor$. Divide the sites evenly among $\lceil\log c\rceil$ disjoint triangle-free graphs of independence $O(\sqrt{m})$ each by [Ramsey growth](RankLoss.md). Their union has $g=O(\sqrt m)$ by the neighbourhood bound within each component, and $s=O(\sqrt m\log c)$. Take $\epsilon,\eta$ small enough in terms of $K$ to give $s\le c/32$ and $\lambda\ge K\log c$. This applies directly to the original maximizer without enumerating any of its safe sets.

For example with $\theta=1$, if $(e-1)m e_*\le kp/4$, every description must have either $U\ge kp/8$ or $V\ge\lambda kp/4$, since $1-e^{-1}>5/8$. At $k=\lfloor m/2\rfloor$ the elementary bound $|H|\le c(c+1)$ from safe neighbourhoods gives $kp=\Omega(c/\log^2 c)$. For $A=T$, taking $\theta\to\infty$ in the score bound for $D_T=0$ also gives $U\ge kp$. Extending $T$ can reduce that cost but (3) still applies. Neither a small miss rate nor an inexpensive description is assured. This is the remaining issue at a general first failure.

## 4. Exponentially many indispensable traces on a linear host

Let $u$ grow, $d=\lceil u/\log u\rceil$, $n=u-d$. Take an independent set $P$ of size $u$ and $n$ disjoint four-vertex paths. For each path add a private edge $a_i b_i$, join $a_i$ to all of $P$ and $b_i$ to both path endpoints. This is triangle-free. The designated contact labels are $P$ and the path endpoints, together independent. Selection of any point of $P$ excludes every $a_i$ and permits at most two points per remaining gadget, since taking $b_i$ leaves just the internal edge. Avoiding $P$ permits three per gadget. Hence $c=u+2n$ and the second branch reaches $3n=c-d$.

Take $Y=\varnothing$, $b=\lfloor c/4\rfloor$ and the site scale above with $K=10$. Use all labels as the region of every site, so $\Delta=0$. The traces are $P$ with price $a=0$ and the $2^n$ ways of taking one endpoint per path with price $a=d$. For $T$ meeting $P$, the missing points of $P$ cost at most $c-|T|$. For $T$ avoiding $P$, every path with neither endpoint selected costs at least one of the three possible points. Thus a trace choosing an available endpoint wherever possible misses at most $c-|T|-d$ points. All traces have at least $b$ points eventually. The trace version of (2) gives total failure probability at most
$$
                 e^{-\lambda}+2^n e^{-\lambda(d+1)}<1.
$$
The second branch really lies within reach of the sites. Ramsey growth forces $s=\Omega(\sqrt{m\log m})\gg d$ even without the component structure.

On exactly these labels no list of $\exp(o(u))$ representatives of size at least $\alpha u$ for fixed $\alpha>0$ can meet the earlier requirement $|A-T|\le c-|T|+o(u)$ for all shallow selections. Indeed take all $a_i$ and on each path take either the first and third or the second and fourth vertices uniformly and independently. These selections have deficit $d=o(u)$ and exactly one uniform endpoint per path. A proposed representative containing both endpoints on more than $d+o(u)$ paths or too many points of $P$ cannot qualify. Otherwise at least $\alpha u-o(u)$ singleton endpoint prescriptions remain. Matching all but $o(u)$ of these fair bits has probability $\exp(-\Omega_\alpha(u))$ by the binomial tail. A union bound proves the assertion. This separates list hypotheses on the fixed label interface, below first-failure order. It does not preclude choosing other contacts.

[Checks](contact_information.py) exercise the incidence measure, adaptive descriptions and the two price levels.
