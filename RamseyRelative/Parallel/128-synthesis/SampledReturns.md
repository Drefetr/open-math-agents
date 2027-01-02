# Sampling whole return options at Ramsey order

[ThresholdBarrier](ThresholdBarrier.md) rules out concentrating a linear independent set of sites on a small part of the host. Here the independent set is **chosen after sampling the shared costs**. This works even in the original graph without a site template.

* In the original graph, outside $o(N)$ exceptional points, **every** safe set costs at least its size times $C/\log^3 C$ to return by a common blocker deletion. More generally the points returned can depend on the surviving exterior. We give a finite smaller-cap test with fractional weights and shared payments.
* For an installation of $m=\Theta(C^2/\log^2 C)$ bare sites of maximum site degree $O(C/\log C)$, even a list of $m^{1-\delta}$ different rows cannot serve a positive fraction of the sites, for any fixed $\delta>0$. We bound the full entropy loss. This uses a weighted elementary triangle-free argument with no external independence estimate.

Write $N=L(C)>M(C)$ at the least failing safe cap, $M$ for triangle-free Ramsey order and $M(0)=0$. Use $G$ of order $N$ and safe cap $C$. Safe sets exclude triangles and bare edges. Every neighbourhood is safe by four-clique-freeness, so the maximum degree is at most $C$. We use smaller-cap comparison, disjoint union and [Ramsey growth](RankLoss.md). In particular fix an absolute $\kappa>0$ such that
$$
     N-M(C-d)>M(d)\ge \kappa d^2/\log(2C)\qquad(1\le d\le C).
$$

## 1. Simultaneous returns chosen after the exterior

Pay a common deletion $Y$. For this section test all constraints **frozen in $G$**. Option $i$ has deletion $D_i$ outside $Y$, possible returns $B_i\subseteq D_i$ and guarantee $k_i\ge1$. For every frozen-safe $T$ outside $Y\cup D_i$, require that some $k_i$ points in $B_i$ can accompany $T$ safely. No compatibility between options is required. Intrinsic tests on $G-Y-D_i$ alone would not justify invoking this guarantee after further deletions and restorations.

Take any subfamily $I$ and delete $Y\cup\bigcup_{i\in I}D_i$. For $i<j$ let $e_{ij}$ count ordered pairs in $B_i\times B_j$ that coincide or are adjacent in $G$. Then this deletion drops the intrinsic cap by at least
$$
     d_I=\left(\sum_{i\in I} k_i-\sum_{i<j\in I} e_{ij}\right)_+.       \tag{1}
$$
Indeed, after seeing an intrinsic survivor $T$, choose the guaranteed returns separately against that **same** $T$. Drop one occurrence per conflicting pair between choices. This removes every duplicate and any forbidden clique involving two different options, including a triangle with a point of $T$. Every remaining constraint was already checked within one choice or within $T$. The proof also permits replacing $e_{ij}$ by any uniform bound on the number of actual conflicting pairs under fixed response rules.

Sample the options independently at probabilities $p_i$. Define
$$
 A=\sum_i p_i k_i-\sum_{i<j}p_i p_j e_{ij},\qquad
 Q=|Y|+\sum_{x\notin Y}\left(1-\prod_{i:x\in D_i}(1-p_i)\right).
$$
With $f(0)=0$, $f(d)=N-M(C-d)$ for $1\le d\le C$, let $\underline f$ be the lower convex envelope on $[0,C]$. It is nondecreasing since $f$ is nonnegative and starts at zero. **A funded reduction exists if**
$$
                       Q<\underline f(A_+).                            \tag{2}
$$
Indeed, if no reduction exists then every outcome with positive probability costs at least $f(d_I)$, which by Jensen would require $Q\ge\underline f(\mathbb E d_I)\ge\underline f(A_+)$. Equivalently, if (2) holds, some outcome leaves more than $M(C-d_I)$ vertices at cap at most $C-d_I$, with $d_I>0$. One can use $\kappa A_+^2/\log(2C)$ in place of the envelope. No monotonicity of the individual Ramsey jumps is needed.

## 2. What remains after throwing away exceptional points

Take fractional weights $\lambda_i\ge0$ with $\sum_{i:x\in B_i}\lambda_i\le1$ for every point. Suppose
$$
       |B_i|\le k_i/\eta,\qquad |D_i|\le r k_i,\quad 0<\eta\le1.
$$
Put $K=\sum_i\lambda_i k_i$ and $p=\eta/(C+1)$. At probabilities $p_i=p\lambda_i$, the loss in $A$ is at most
$$
       \tfrac12 p^2(C+1)\sum_i\lambda_i|B_i|\le pK/2.
$$
Each possible return meets at most $C+1$ points including itself and each has load at most one. Consequently
$$
             \frac{\kappa(pK)^2}{4\log(2C)}\le |Y|+prK.                 \tag{3}
$$
In particular when $Y$ is empty, $K=O(r C\log(2C)/\eta)$.

For fixed $\eta$ take a maximal collection with disjoint **possible return sets**, allowing arbitrary overlap in payments. Their union $E$ meets every eligible option and
$$
                  |E|=O(r C\log(2C)/\eta^2)
$$
when $Y$ is empty. For $r=o(C/\log^2 C)$ this is $o(N)$. With $|Y|=o(C^2/\log^3 C)$ the same $o(N)$ conclusion follows by solving (3).

In particular take $B$ any nonempty safe set, $k=|B|$ and $D$ consisting of $B$ and a transversal outside $B$ of all original forbidden cliques touching $B$. This is an option, with $\eta=1$. Hence **simultaneously for all safe $B$ disjoint from $E$**, even the cheapest such $D$ has size greater than $r|B|$. The exceptional set is chosen once, and is not removed from the ambient constraints. Taking $r=C/\log^3 C$ gives the opening assertion. This prices, for example, the shared link covers of a whole safe set even if every individual return is expensive. It does not assert that an eligible cheap family must exist.

## 3. A weighted triangle-free sampling lemma

A different estimate works when the sampling conflicts form a triangle-free graph $F$. Let $U$ be a random subset of its vertices with marginals $p_v$. Suppose adjacent inclusions are pairwise nonpositively correlated. For any $g\ge\max(1,\Delta(F))$,
$$
        \sum_v\log(1+g p_v)\le (4+16\log 2)g\,\mathbb E\alpha(F[U]).    \tag{4}
$$
Nonadjacent vertices may be perfectly coupled. In particular an entire independent group can travel together.

Ignore zero marginals. All logarithms are natural. Give vertex $v$ weight $z_v=1/p_v$. Conditional on its inclusion, the expected weight of its included neighbours is at most $g$. Discard simultaneously those included vertices whose included neighbour weight exceeds $2g$. The remainder $W$ retains each vertex with probability at least $p_v/2$ and has maximum weighted neighbour sum at most $2g$.

On a fixed $W$ draw a uniform independent set, with marginals $u_v$. Exposing outside a closed neighbourhood leaves $b$ available mutually nonadjacent neighbours. The conditional probability of its centre is $1/(1+2^b)$ and the conditional expected number of selected neighbours is at least $b/4$. Thus by convexity
$$
          \log(1/(2u_v))\le4\log 2\sum_{w\sim v}u_w.
$$
Since $2u_v\le1$, $\log(1+x)\le\log(1/(2u_v))+2xu_v$ for $x\ge0$. Use $x=g/z_v$, multiply by $z_v$ and sum over $W$. The right side is at most $(8\log 2+2)g\sum_{v\in W}u_v$ by the weighted degree bound. Taking expectations proves (4). This proof needs no independence between the pruning decisions.

## 4. Even approximate row names must carry almost full entropy

Delete $Y$ and attempt to install a triangle-free graph $F$ of $m$ sites with only bare new edges, leaving the induced old remainder unchanged. Write $R_v$ for the old neighbours of site $v$. Assume success at cap $C$. Then each row is independent, adjacent sites have disjoint rows, and $|R_v|\le C$. For each independent site set $J$ with $j=|J|>0$,
$$
             |Y|+\left|\bigcup_{v\in J}R_v\right|\ge N-M(C-j).          \tag{5}
$$
Indeed every intrinsically safe selection after these deletions can accompany $J$.

Consider any random old set $D$ of size at most $b$ and random site set $U$ satisfying
$$
    |R_v-D|\le h\quad(v\in U)
$$
and the edge correlation condition of (4). For each outcome take a largest independent set in $F[U]$. By (5) its size is at most
$$
 a=\max\big(\{0\}\cup\{1\le j\le C:N-M(C-j)\le |Y|+b+hj\}\big).
$$
Consequently (4) has right side at most $(4+16\log 2)ga$. Only the residual contacts of the **selected** sites are charged. In particular
$$
           a=O\left(\sqrt{(|Y|+b)\log(2C)}+h\log(2C)\right).           \tag{6}
$$

Now let $l=\log C$, $m=\Theta(C^2/l^2)$, $|Y|\le m$, and take $g=\Theta(C/l)$ bounding the site degree. Give each site any name, with a reference set $P_i$ for name $i$, satisfying
$$
             |R_v\triangle P_i|\le h=O(C/l^{3/2}).
$$
Let $n_i$ be the name multiplicities. Then
$$
    \boxed{\quad\frac1m\sum_i n_i\log n_i=O(\sqrt l).\quad}             \tag{7}
$$
In other words the entropy of the name of a uniform site is at least $\log m-O(\sqrt{\log C})$. The conclusion is simultaneous over all choices of names and reference sets.

**Proof.** Put all sites whose reference set has size at most $2h$ into $U$ with certainty. Their rows have size at most $3h$. Each other name class is independent, since any two rows in it intersect. Draw $t=\lfloor m/C\rfloor$ independent uniform sites with replacement. Put every large-reference class drawn into $U$ and its reference set into $D$. Thus $b=t(C+h)$ suffices, and the allowed residual per site is $3h$. For adjacent sites with distinct sampled names of frequencies $x,y$, joint absence has probability $(1-x-y)^t\le(1-x)^t(1-y)^t$. This also gives nonpositive covariance for inclusion. Deterministic inclusions have zero covariance. Hence (4) applies, and (6) gives $a=O(C/\sqrt l)$. We have
$$
      \frac1m\sum_v\log(1+gp_v)=O(\sqrt l).
$$
For a site of name $i$, $p_v\ge 1-\exp(-tn_i/m)=\Omega(\min(1,n_i/C))$. Thus $\log n_i\le 2\log(1+gp_v)+O(\log l)$, using $n_i\le m$ for $n_i>C$. This proves (7).

If a list of $L$ reference sets covers a fraction $\beta>0$ of the sites to this accuracy, assign covered sites accordingly and give all others separate names. Convexity yields
$$
                    \beta\log(\beta m/L)\le O(\sqrt l).
$$
In particular for fixed positive $\beta$, $L\ge m\exp(-O_\beta(\sqrt l))$. This also extracts that many pairwise separated actual rows by taking a maximal separated set as centres. Allowing common deletions and small private changes therefore does not rescue a polynomial compression of the rows.

The two applications have different scopes. Section 2 concerns the original graph, with no installation hypothesis. Section 4 limits proposed cap-preserving installations at the stated scale. An installation with sufficiently diverse rows may still fail to hit the right simultaneous selections. Neither result forces the existence of the returns needed for (2).
