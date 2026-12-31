# Supported pairs in large return pools

[JointReturns](JointReturns.md) bounded how many centres can enter after a specified set of omissions. We can now say what forces a large count. An edge of the pool must have both a surviving exterior witness and an internal witness. Counting these edges **inside neighbourhoods** bounds the internal triangles too.

This gives two results at the least Ramsey depth. The simultaneous escape theorem extends to a tradeoff between the opening size and the number of comparisons. Beyond that range, up to $k=C^{8/7}$, failure of the proposed recovery forces disjoint groups covering a positive fraction of the original graph. Within each group, every large subset must still have many doubly witnessed edges, even after further exterior omissions. Smaller-cap comparison gives large intrinsic safe selections on which the exterior witnesses must be spread out.

## 1. A density lemma with no Ramsey assumption

Use a four-clique-free graph $G$, a safe base $R$ and a disjoint set $X$ of order $v>0$. Here safety excludes bare edges and triangles in $G$. Suppose each point of $X$ can join $R$ individually, but at most $u$ can join together. Count by $E$ the edges $xy$ in $X$ with both
$$
               N(x)\cap N(y)\cap R\ne\varnothing,\qquad
               N(x)\cap N(y)\cap X\ne\varnothing.
$$
Count an edge just once irrespective of its number of tips. Write $p=E/v$. Then for an absolute $K$,
$$
                  \boxed{v\le K\left[u^2(1+p)^{1/4}+up\right].}           \tag{1}
$$
Consequently if $v/u^2$ is sufficiently large,
$$
                  p\ge c_0\min\{(v/u^2)^4,v/u\}.                         \tag{2}
$$

**Proof.** An independent subset of $X$ joins simultaneously since all forbidden sets are cliques. In particular $\alpha(G[X])\le u$. The common neighbours in $X$ of any original edge are independent and number at most $u$.

For $x\in X$ put $A_x=N(x)\cap X$, $d_x=|A_x|$. This neighbourhood is safe in $G$. All that can prevent a subset of $A_x$ from joining $R$ is an edge with a tip in $R$, since individual returns are possible. Each such edge is counted in $E$, witnessed internally by $x$. If $e_x$ counts them, the random-order independent set bound gives
$$
      d_x^2\le u(d_x+2e_x),\qquad \sum_x e_x\le u E .                    \tag{3}
$$
For the first inequality take vertices preceding all neighbours in the graph of those edges, then use Cauchy–Schwarz. The second counts only the internal tips of a supported pair, once per tip. With $\bar d$ the mean of $d_x$, (3) yields
$$
             \bar d^2\le u\bar d+2u^2p,\qquad
             \bar d=O(u\sqrt{1+p}).
$$
Thus the number of triangles inside $X$ is $O(vu^2\sqrt{1+p})$, by at most $u$ tips per edge.

The forbidden pairs for joint return are original bare edges and edges tipped by $R$. Those without an internal tip are bare in $G[X]$, and the bare neighbours of any vertex there are independent. Thus at most $vu/2+E$ pairs need forbidding. Take an independent Bernoulli sample of the vertices with probability
$$
             \theta=\frac{c_1}{u(1+p)^{1/4}+p}.
$$
For small absolute $c_1$, expected sampled order minus sampled forbidden pairs and internal triangles is at least $v\theta/2$. Delete one vertex of each such constraint. The survivors can return together, proving (1). Rearranging gives (2).

If each $x$ sees at most $L$ points of $R$, then $2E\le vu L$ by summing the common-neighbour bound over the edges from $X$ to $R$. Thus
$$
               v=O\big(u^2+u^{9/4}L^{1/4}+u^2 L\big).                    \tag{4}
$$
The gain over the $u^{5/2}$ term of JointReturns comes from (3). It depends on the same exterior contacts that can make an intrinsic return fail.

## 2. Escape theorem and its inverse

Take a maximum-order graph $G$ of order $n=L(C)>M(C)$ at a least failing cap. Now $M$ denotes triangle-free Ramsey order. Fix
$$
 0<\zeta\le 1/7,\qquad l=\log C,\qquad
 \lambda=1-3\zeta+\zeta/1000,\qquad
 \kappa=\lambda-(1+\zeta)/2>0 .
$$
Delete any $Y$ of size $k\le C^{1+\zeta}$ and set $H=G-Y$, $b=\min\{j:M(j)>k\}$. As in [JointReturns](JointReturns.md#1-statement), take $q$ sets $B_i\subseteq V(H)$ safe in $G$, $a_i=C-|B_i|$ and integer margins $t_i\ge4$, subject to
$$
                  \sum_i(a_i+t_i^2 C^{1-1/t_i})\le c C/l                 \tag{5}
$$
for small absolute $c$. Let $W=\bigcup_i B_i$. We seek one inclusion-maximal intrinsically safe selection $T$ of $H$ with
$$
               C-|T|<b,\qquad |T\cup B_i|>C+t_i\quad\text{for all }i .   \tag{6}
$$
All claims below are for sufficiently large $C$ at the fixed parameters.

**Tradeoff.** If $q\le C^\alpha$, $0\le\alpha\le1/4$, then (6) holds whenever
$$
          \boxed{\quad \zeta\le\min\{(1-2\alpha)/7,(3-2\alpha)/29\}.\quad}  \tag{7}
$$
This includes $k\le C^{15/14}$ throughout the budget (5), and $k\le C^{32/29}$ for one comparison. As before $b$ varies with the actual deletion.

**Inverse.** For the whole range $\zeta\le1/7$, suppose (6) fails. There are disjoint groups $X$ outside $Y\cup W$ of total order $\Omega(n)$. For each group there is one index $i$ and one omission set $P\subseteq B_i$ of size $s$ with
$$
     s\le b+t_i,\qquad v=|X|\ge s C^\lambda .
$$
Each member of $X$ can join $B_i-P$ individually. The following conclusions are simultaneous for **all** $X'\subseteq X$ of size at least $v/2$ and $Z\subseteq B_i-P$ of size at most $s$. Use $R=B_i-(P\cup Z)$.

* At most $8s$ points of $X'$ can join $R$ together. Yet the intrinsic safe rank of $G[X']$ is $\Omega(\sqrt{v\log v})$, larger than $s$ by a polynomial factor.
* With internal tips required in $X'$ and exterior tips in $R$, the number of supported pairs per vertex, $E/|X'|$, is at least
$$
         \Omega\left(\min\{(v/s^2)^4,v/s\}\right)
           \ \ge\ \Omega\left(\min\{C^{4\kappa}/l^2,C^\lambda\}\right).   \tag{8}
$$
* Each intrinsic safe $D\subseteq X'$ contains at least $(|D|-8s)/6$ disjoint endpoint pairs witnessed by **distinct** points of $R$ and having internal tips in $X'$. The internal tips for these pairs may repeat. There is also a separate packing of at least $(|X'|-M(12s))/3$ vertex-disjoint internal triangles in $X'$ with one edge each witnessed in $R$, using any one exterior tip at most $\lceil v/s\rceil$ times.

The disjointness of the groups concerns their centres. Their bases, indices and requests may overlap.

## 3. Forcing a large request family in every large remaining pool

Use the centre pool of [JointReturns, Sections 2–3](JointReturns.md#2-excluding-large-joint-returns), taking the incidence cutoff $L=K_0 q l$ on $W$ when $q\ge1$. The case $q=0$ follows by disjoint adjunction of the Ramsey template if no relevant $T$ exists. For clarity, delete $Y\cup W$, exclude the joint exceptions on each base and all centres admitted there with at most $t_i$ omissions. These exclusions use the original $G$. The exceptions cost $O(c C^2/l)$ by (5). Since $n=\Omega(C^2/l)$, $|Y|+|W|=o(n)$ and total incidence on $W$ is at most $q C^2$, the cutoff leaves a pool of size $\Omega(n)$ for large $K_0$. Every request of size $s\ge1$ on a base admits fewer than $4s$ **joint** returns from this pool, even when the request is chosen later.

Work in any subpool of at least half this size, of order $N$. Put $p_*=C/N$. Let $Q$ be triangle-free of order $m=M(b)$ and independence $b$. We have
$$
             b=O(C^{(1+\zeta)/2}\sqrt l),\quad
             m\le k+b+1,\quad mp_*=O(C^\zeta l).
$$
Draw centres independently and uniformly from the subpool and give each site the row of its centre's neighbours in $W$. The sum of weights through a site for adjacent intersections is at most $4bLp_*=o(1)$ by $q=O(C^{1/4}/l)$.

Suppose that for every index and every request of size $1\le s\le b+t_i$ the number of individually admitted centres in this subpool is less than $s C^\lambda$. We recall exactly how this replaces the fixed-request bound in [JointReturns, Section 4](JointReturns.md#4-summing-the-search-records).

A minimal independent failing group of $d$ sites has a minimum hitting set of size $d+t_i-1$ for its original blockers on $B_i$. Here $d\ge2$ since every centre needs at least $t_i+1$ omissions. On fixed sites the paired search can leave $H_d=\lceil d/3\rceil$ sites to the end for $d<1000$, and $H_d=\lceil\beta d\rceil$ for $d\ge1000$, where $\beta=1/3+1/2000$. The search and replay are the purely finite parts of [PairedExposure](PairedExposure.md#3-the-finite-search). Every held site must join the base after the **specific** recorded omissions.

Put $h=d+t_i$. The first held site still pays for the free root by the crude $O(h^3/N)$ bound from independence below $4h$ in the admitted set. Each other held site now costs at most $h C^\lambda/N=h p_* C^{\lambda-1}$. Thus the same record count gives
$$
                  K_1^h(hp_*)^d (C^{\lambda-1})^{H_d-1}.
$$
Weight an event by $2^d$ times its probability. There are at most $(d/m)(em/d)^d$ groups through a given site. Using $t_i=O(l/\log l)$ and $(h/d)^d\le e^{t_i}$, the total weight per size and index through this site is at most
$$
                  C^{o(1)}d p_* A^{d-1}F^{H_d-1},\qquad
                  A=K_2 C^\zeta l,\quad F=C^{\lambda-1}.             \tag{9}
$$
Since $H_d\ge\beta d-1$ even for $d<1000$, (9) is bounded at **all** sizes by
$$
                  C^{o(1)}\frac{d p_*}{A F^2}(A F^\beta)^d .
$$
Here $\zeta+(\lambda-1)\beta<0$ and $p_* /(A F^2)\le C^{-1+5\zeta+o(1)}$. Summing the geometric tail and then over $q$ indices costs $o(1)$, since $-1+5/7+1/4<0$.

The [local avoidance and installation](JointReturns.md#4-summing-the-search-records) therefore works in this very subpool. The output is four-clique-free and all blocker tests survive. Adjacent rows are disjoint and their centres survive in $H$. An excess would have old part $U$ and independent sites $J$ with $|J|>C-|U|$. Extend $U$ to an inclusion-maximal safe $T$ in $H$. If (6) fails, some $B_i-U$ of size at most $C+t_i-|U|$ hits every blocker on $J$, giving a forbidden failure. Hence failure of (6) would yield the impossible order gain $m-k$ at cap $C$.

Consequently when (6) fails every such subpool has a request admitting at least $s C^\lambda$ centres. Take them as one group, remove them and repeat while at least half the starting pool remains. This proves the disjoint extraction. It also shows why one cannot postulate exceptional groups from unrelated assignments.

## 4. Pricing the extracted groups by smaller caps

For one group fix $X',Z,R$ as in Section 2. The joint exclusion on $P\cup Z$ gives the bound $4(s+|Z|)\le8s$. By $t_i=O(l/\log l)$,
$$
               \frac v{s^2}\ge\frac{C^\lambda}{s}
                        =\Omega(C^\kappa/\sqrt l).
$$
In particular $12s<C$ for large $C$, and $M(12s)=o(v)$. Applying the smaller-cap comparison to $G[X']$ gives intrinsic rank $\Omega(\sqrt{v\log v})$ by taking a sufficiently small constant times this quantity as the test cap. This cap is below $C$ if the constant is sufficiently small, since deleting one closed neighbourhood in $G$ gives $n\le C+1+M(C-1)=O(C^2/l)$ by smaller-cap comparison. Applying (2) at $u=8s$ gives (8).

For an intrinsic safe $D$ in $G[X']$, take a maximal disjoint family of triples consisting of an edge in $D$ and a tip in $R$, of size $r$. Each edge has an internal tip in $X'$ by intrinsic safety. Remove the $2r$ endpoints from $D$ and the $r$ tips from $R$. What remains returns jointly, since no tipped pair survives, original bare edges cannot occur in $D$, and all individual returns are valid. Hence
$$
                       |D|-2r\le 4(s+|Z|+r)\le 8s+4r .
$$
This gives the distinct-tip assertion.

For the other packing, greedily take disjoint triangles from $X'$ using an exterior witness in $R$ for an edge of each. Stop using each exterior point when its load reaches $h=\lceil v/s\rceil$. At most $v/(3h)\le s$ points saturate. In the remaining induced graph no edge with an unsaturated witness has a surviving internal tip. Every intrinsic safe set there therefore returns jointly with the unsaturated part of $R$. The enlarged omission set has size at most $3s$, so this graph has intrinsic rank at most $12s$. By smaller-cap comparison its order is at most $M(12s)$. This proves the second packing assertion. The proof recomputes internal supports after each removal.

Finally apply (4) to an entire extracted group at $u=4s$, $R=B_i-P$, $L=K_0 q l$. It implies
$$
            C^\lambda\le v/s
             \le O(s+s^{5/4}L^{1/4}+s L).
$$
For $q\le C^\alpha$ the right side has exponent at most
$$
        \max\{5(1+\zeta)/8+\alpha/4,(1+\zeta)/2+\alpha\}+o(1).
$$
Condition (7) makes both terms inside the maximum at most $1-3\zeta<\lambda$, impossible. This proves the tradeoff.

## 5. A condition in every positive-density region

There is a stronger consequence along a hypothetical sequence of failures of (6) with left side of (5) equal to $o(C/l)$. Fix any $\eta>0$. In **every** $D\subseteq V(G)-(Y\cup W)$ of order at least $\eta n$, after withdrawing **any** $Z_0\subseteq W$ of size at most $C^{\lambda/3}$, at least half of $D$ have degree
$$
              \Omega_\eta\left(\min\{C^{4\kappa}/l^2,C^\lambda\}\right)
$$
in the graph of edges supported internally in $D$ and externally in $W-Z_0$.

Indeed one may start Section 3 inside any prescribed half of $D$. The common exclusions cost $o(n)$ before the incidence cutoff, and increasing its constant in terms of $\eta$ leaves a pool of order $\Omega_\eta(n)$. The same estimates force a group in that half. Its request size satisfies $s C^\lambda\le v=O(s^3)$ by the crude independence bound, so $s\ge C^{\lambda/3}$ eventually. Apply (8) there with $Z=Z_0\cap(B_i-P)$. The group has a vertex of at least the displayed degree, with a uniform constant. Taking the half of lowest degree proves the claim.

In particular there is a packing of triangles on $n-o(n)$ vertices outside $Y\cup W$, each with an edge witnessed from $W$, with no exterior point used more than $\lceil n/C^{\lambda/3}\rceil$ times. Greedily take such triangles, withdrawing saturated points. Fewer than $C^{\lambda/3}$ points saturate. If the leftover were of positive density the preceding conclusion would permit another triangle. Equivalently, any positive-density region that is missing these supported pairs after an allowed withdrawal gives escape.

The result still allows larger dispersed comparison families. Even the inverse theorem does not show that the dense groups are impossible beyond (7). It specifies what would have to survive there in one graph. [Finite checks](supported_pools.py) test the neighbourhood accounting, the two packing arguments and the parameter inequalities.
