# Sharp recovery with a linear allowance for lost returns

For a loss fraction $\rho$ between one third and one half the universal recovery rate is $(1-\rho)/\rho$ sites per label. This gives almost **half the pivots** as a simultaneous loss in [PivotCycle](PivotCycle.md), even while paying additional physical deletions. A second test locates that loss either on a near-maximum or on a selection missing almost every packet. All arguments here are finite or elementary asymptotics.

## 1. A finite code

Use the [SurplusGroups](SurplusGroups.md) convention. There are $t=u+s$ labels. Each site of a triangle-free graph requests a subset of them, disjoint across adjacent sites. Every nonempty independent selection of $j$ sites must jointly request at least $s+j$ labels. Write $F(u,s)$ for maximum site count.

Choose $2k<n<3k$, put $Q=\binom nk$ and divide the labels into $n$ classes of sizes differing by at most one. For each $k$-subset of classes install $m$ independent sites requesting their union. Join sites precisely for disjoint types. Three disjoint types cannot fit. If the selected types use $p$ classes they form an intersecting family, so their number is at most
$$
 h(p)=
 \begin{cases}
 \binom pk & k\le p<2k,\\
 \binom{p-1}{k-1} & 2k\le p\le n .
 \end{cases}
$$
For the second line take a uniform circular ordering of the $p$ classes. Given one selected interval of length $k$, every other intersecting interval starts at relative offset $a$ or $a-k$, $1\le a<k$. Paired offsets give disjoint intervals, so at most $k$ intervals occur. Averaging proves the bound. Both lines are attained on a prescribed set of $p$ classes, by all types or the star through one class.

Write $w(p)$ for the total size of the $p$ smallest classes. For $m\ge1$ the exact code test for this construction is
$$
                 w(p)-mh(p)\ge s\qquad(k\le p\le n).                 \tag{1}
$$
The extremal families just given use all $p$ classes and all their copies may be selected. For a convenient sufficient test put $b=\lfloor t/n\rfloor$. It suffices to check
$$
                bp-mh(p)\ge s\qquad(p=k,2k-1,2k,n).                 \tag{2}
$$
On each of the two ranges the left side is discretely concave by Pascal's identity. This is a test on the joint request, even when a single site could never pay the cost of its entire type family separately.

## 2. The leading constant

Uniformly for $1/3\le s/t\le 1/2-4/n$ with $n=\lfloor(\log_2 t)/2\rfloor$ and sufficiently large $t$,
$$
 \boxed{\quad F(t-s,s)=t\,\frac{t-s}{s}+O(t/\log t).\quad}          \tag{3}
$$
The upper bound $t(t-s)/(s+1)$ counts incidences. Each label has independent users, at most $t-s$, and each site requests at least $s+1$ labels.

For the lower bound set $k=\lceil ns/t\rceil+1$ and
$$
                 m=\left\lfloor\frac{nb-s}{Qk/n}\right\rfloor .
$$
Then $k\ge n/3+1$, $k\le n/2-2$, and $Q\le\sqrt t$ grows at least exponentially in $n$ since $Q\ge(n/k)^k$. The last check in (2) holds by construction. At $k$ there is slack $bk-s\ge t/n-k$ before paying $m=O(t/Q)$. At the two middle checks $h(2k-1)=h(2k)=\binom{2k-1}k$ and
$$
 \frac{h(2k)}{Qk/n}=\frac{\binom{2k-1}{k-1}}{\binom{n-1}{k-1}}
 \le \left(\frac{2k-1}{n-1}\right)^{k-1}.
$$
For $k\le 0.45n$ this tends uniformly to zero. Otherwise the ratio is at most $e^{-4(k-1)/(n-1)}<1/4$ for large $n$, while $(2k-1)b-s\ge (0.45-o(1))t$ since $s\le tk/n$. Thus both checks hold. Finally $mQ=(nb-s)n/k+O(Q)$ proves (3). In particular each fixed $\rho\in[1/3,1/2)$ gives the asserted limiting rate when $s=\lceil\rho t\rceil$. At $s\ge t-s-1$ the exact value is $t-s$, since adjacent requests cannot fit. The shrinking transition window is not resolved by (3).

## 3. Paying for an actual opening

Work in a four-clique-free graph $G$ of maximum order $L(C)$ at safe cap $C$. A safe selection excludes bare edges and triangles. Open $t$ independent pivots $A$ and delete $Y$ outside them. In $H=G-(A\cup Y)$ use disjoint packets $P_a$ with independent union $R$. Requests attach sites to all points of the corresponding packets. All new edges are bare and old supports in $H$ stay fixed.

For a safe $T$ in $H$ write $d=C-|T|$. For $B\subseteq A$ let $\lambda(B,T)$ be the least number of points removed from $B\cup T$ to make it safe in $G$. Thus $\lambda(B,T)\ge |B|-d$. If (1) holds and $mQ>t+|Y|$, the installation must exceed cap. Consequently **one** $T$ misses every packet of some request union $B$ and
$$
           d<mh(p),\qquad \lambda(B,T)\ge w(p)-mh(p)+1\ge s+1.      \tag{4}
$$
Here $p$ counts the classes used by the accompanying sites. Indeed more than $d$ sites must coexist over this $T$. As in PivotCycle the same selection forces this many matching edges in every projection of its active forbidden cliques. With minimum marks and a marked opening, equality of orders suffices too.

For fixed $0\le\beta<1$ and $|Y|\le\beta t$, this forces loss at least
$$
                       t/(2+\beta)-O(t/\log t).
$$
Take $s=\lfloor t/(2+\beta)-K t/n\rfloor$ with a sufficiently large absolute constant $K$ in (3). For fixed $\beta<1$ this eventually lies in range and the gain exceeds the bill. This uses maximum order alone, so it applies also to a maximum-order first failure, without assuming its excess over Ramsey order is one.

## 4. Where can the obstruction live?

At $Y=\varnothing$ one can locate the witness more precisely. Take $n=2k+1$ the largest odd integer at most $(\log_2 t)/2$, $Q=\binom nk$, and $m=\lfloor t/Q\rfloor+1$. Use the same wiring. Write $r(A)$ for the least deficit of a safe selection of $H$ missing $R$. Then either

* $r(A)<mQk/n$, so a single selection misses every packet at deficit below $(1/2-1/(2n))t+O(\sqrt t)$, or
* for every balanced partition there is a safe $T$ avoiding the packets in a proper union $B$ of $p\ge k$ classes, satisfying one of
$$
 \begin{array}{ll}
 d\le t/n, & \lambda(B,T)\ge t/2-O(t/n),\\
 d>t/n, & |B|\ge t-O(t\log n/n),\quad
 d\le t/4+O(t/n),\quad \lambda(B,T)\ge 3t/4-O(t\log n/n).
 \end{array}
$$

Indeed $mQ>t$ forces a cap violation. Full support costs at most $mh(n)$ sites, so in the second case $p\le 2k$. Now $h(p)\le h(2k)=\binom{2k-1}k$ and $h(2k)/Q=(k+1)/(2(2k+1))$. Also $h(p)/Q\le(p/n)^k$. If $d>t/n$ this forces $n-p=O(\log n)$. The assertions follow from $|B|\ge p\lfloor t/n\rfloor$ and $\lambda\ge|B|-d$. This argument needs no uniform loss hypothesis.

There is a trace count in the second case. For each distinct set $D$ of **hit packet indices** retain its least deficit $d_D$. Let $p_D$ be the least $p\in[k,n-1]$ with $mh(p)>d_D$, omitting traces with none. Then
$$
                  1\le\sum_D \binom n{p_D}
                  \frac{\binom{t-w(p_D)}{|D|}}{\binom t{|D|}} .      \tag{5}
$$
Every balanced partition must leave at least $p_D$ classes unhit for some such trace. For a uniform balanced assignment any specified $p_D$ classes avoid $D$ with probability at most the displayed ratio. Take the union bound. In particular if every relevant trace hits $\Omega(t)$ packets there are exponentially many distinct traces. The bound applies even when different blocker matchings are realized by the same hit pattern.

## 5. A direct order test without given pivots

Suppose any fixed deletion of $P$ vertices from a maximum-order graph leaves $H$ with an independent row $R$ whose avoidance costs $a$ ranks at the old cap. For every fixed $\epsilon>0$ and sufficiently large $a$, if $P\le(3-\epsilon)a$, then **exponentially many distinct traces on this very row** occur already at deficits below $3a/4$. In fact one can take exponentially many separated by linear symmetric difference, with constants depending on $\epsilon$. The representatives can all be taken inclusion-maximal in $H$.

Take fixed $k\ge14$ with $1/k<\epsilon$, $n=3k-1$, and $m=\lfloor a/h(n)\rfloor$. Then $mQ\ge(3-1/k)a-Q>P$. Assign each point of $R$ independently a uniform class and use the same sites. A violation is compulsory. Full support is impossible by avoidance, so
$$
 d<mh(n-1)\le a\,\frac{n-k}{n-1}\le 3a/4 .
$$
Extend the violating selection to a maximal safe selection of deficit $j\le d$. On the $p$ classes requested it has at most $d-j$ points. Take a maximal packing of traces of maximal safe selections at deficits below $3a/4$, separated by more than $a/80$ in symmetric difference. Its nearby representative has at most $mh(p)-j+a/80$ points there and size at least $a-j-a/80$, by dropping the extended trace and comparing.

For $x=p/n$ one has $h(p)/h(n)\le x-1/20$. Indeed at $x\le4/5$ use $3(4/5)^k$ as an upper bound, and above that use $3/4$. The resulting threshold $mh(p)-j+a/80$ lies at least $a/40$ below $x(a-j-a/80)$ since
$$
 x(a-j-a/80)-(mh(p)-j+a/80)
 \ge a/20+(1-x)j-(1+x)a/80 .
$$
To avoid any dependence on the deficit of an unknown nearby trace, for each representative of size $l$ use the deterministic threshold $\min(xl,a)-a/40$. This dominates the required hit bound since $x(a-j-a/80)\le\min(xl,a)$. The mean is $xl$. The elementary binomial lower-tail bound gives probability at most $\exp(-a/3200)$, using $(xl-\min(xl,a)+a/40)^2/(2xl)\ge a/3200$. Taking the union over all class subsets and representatives gives packing size at least $\exp(a/3200)/2^n$. The argument uses the physical row only once. Even if the deletion cost includes additional vertices outside the row, no separate payment for the types is needed.

The half-scale loss is sharp to leading order for the **universal allowance** approach by incidence counting. It is not an upper bound for an adaptive installation on a particular graph. A full-packet avoidance witness can still render the local tests vacuous. Proving that a suitable opening escapes these alternatives remains open.

[Checks](dense_surplus.py) compare the support profile with direct independent-family optimisation, verify the finite tests, and exercise the installation and trace count on original graphs.
