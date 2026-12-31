# Paying for a shared contact once

The [common price theorem](RowHomomorphisms.md#6-a-common-contact-potential-above-the-ramsey-scale) permits the overlap of arbitrarily many rows to concentrate on the same vertices. Those vertices are also candidates for deletion. The deletion can depend on the whole proposed assignment, including **all levels**, and can even remove row centres. This gives a finite recovery test with a clipped collision cost and a restriction on the entire ordered overlap profile in a maximum-order graph.

## 1. A common deletion inside the formula

Let $H$ be four-clique-free of intrinsic safe rank $c$. Safety excludes bare edges and triangles. A row $J$ is a subset of an open neighbourhood in $H$. A safe selection compatible with $J$ misses the isolates of $H[J]$ and contains no edge of $H[J]$. Write $d_J$ for $c$ minus the maximum size of a compatible safe selection. All these data are frozen **before** the new payment.

Use the [first-failure accounting](LayeredRecovery.md) for $H=G-Y$ at the least failing cap $C$, $G$ of maximum order $L(C)$, $M(c)=R(3,c+1)-1$. Put $E=|Y|$ if $c=C$, and $E=M(c)-|H|$ if $c<C$. Any construction of order greater than $|H|+E$ at cap $c$ is impossible, by maximum order or the smaller-cap theorem respectively.

For $Z\subseteq V(H)$ define $D_t^Z$ on the original rows with $d_J\ge t$, joining $J,J'$ when
$$
                           J\cap J'\subseteq Z.
$$
Use the ordinary loopless graph if $|Z|<t$. In general **allow a loop** at $J$ if $J\subseteq Z$. A loop permits adjacent sites to have the same type. Put $A(D,b)$ equal to the largest order of a simple triangle-free graph with independence number at most $b$ mapping homomorphically to $D$. If $D$ has a loop this is $M(b)$. Define
$$
 W_Z(0)=0,\qquad W_Z(t)=\max\left(W_Z(t-1),\
       \max_{0\le u<t}[W_Z(u)+A(D_t^Z,t-u)]\right).
$$
Then the certificate bound is
$$
                 \boxed{\ \max_Z\{W_Z(c)-|Z|\}\le E.\ }                \tag{1}
$$

Indeed take anticomplete triangle-free templates at the chosen levels, with site rows given by the maps. Keep $H-Z$ and attach a site of type $J$ to $J-Z$. Each such row induces a triangle-free graph. Adjacent sites have disjoint remaining rows, so no four-clique appears and template edges stay bare. Every old edge that was bare in **$H$** remains bare if retained, since no row ever contains both ends. Edges newly bare in $H-Z$ may regain tips. The old part $S$ of any safe selection is therefore safe in $H$. If it accompanies a site, it is compatible with the full original row, since every original row isolate still present is isolated in the restricted row and no adjacent site can support that contact. No selected row edge is possible. Thus $c-|S|$ pays at least the highest used threshold, covering all selected sites by summing independence budgets. This works even when the original centre is gone. It makes no rank assertion about a residual counting graph.

The recurrence optimizes exactly these frozen-depth layered certificates by removing the last level. Equivalently, fix the templates and row labels first. The **smallest** common payment for their prescribed disjointness is
$$
                     Z=\bigcup_{ij\text{ template edge}}(J_i\cap J_j). \tag{2}
$$
Every point in (2) would otherwise support a template edge. This is exact for the stated disjointness requirement only. It need not be necessary for other constructions. A loop requires $|Z|\ge t$ since dropping the points of $J$ from a maximum shows $d_J\le |J|$.

## 2. A finite collision test for arbitrary laws

Write $M_p(t)$ for the maximum order at independence budget $t$ among triangle-free graphs admitting a proper $p$-colouring. Choose **any joint law** of $p$ rows of depth at least $t$, with repetitions allowed. Give each colour one of these rows and pay for every point occurring in two or more rows. If $R_v$ is its multiplicity, (1) implies
$$
                   M_p(t)-E\le\sum_v\Pr(R_v\ge2).                     \tag{3}
$$
In particular for independent draws from one law with inclusion probabilities $q_v$, the right side is
$$
 \sum_v f_p(q_v),\qquad f_p(q)=1-(1-q)^p-pq(1-q)^{p-1}
              \le\min\{1,\tbinom p2 q^2\}.                            \tag{4}
$$
Any strict violation constructs a gain by averaging. At $p=1$ use $f_1=0$. For a uniform sample without replacement of $p$ out of $m$ labelled rows, replace $f_p$ by
$1-[\binom{m-r_v}p+r_v\binom{m-r_v}{p-1}]/\binom mp$ where $r_v$ counts incident labels. This can remove the entire cost of private contacts.

For $0=t_0<t_1<\cdots<t_s$ take independent samples between levels with possibly different laws, using $p_i$ independent draws at depth $t_i$ with marginals $q_{iv}$. One payment suffices, giving
$$
 \sum_i M_{p_i}(t_i-t_{i-1})-E
 \le \sum_v\left[1-\prod_i(1-f_{p_i}(q_{iv}))\right]
 \le \sum_v\min\left(1,\sum_i \tbinom{p_i}2 q_{iv}^2\right).           \tag{5}
$$
The first bound counts a vertex once even if it collides at every level. No independence between vertices is assumed.

## 3. What concentration must survive

For every law on depth-$t$ rows sort $q_1\ge q_2\ge\cdots$ and pad by zeros. For **each** $h\ge0$ and $p\ge2$,
$$
          \sum_{i>h}q_i^2\ge
               \frac{(M_p(t)-E-h)_+}{\binom p2}.                     \tag{6}
$$
Simply allow the first $h$ points full cost in (4). Optimizing the cut between those charged one and those charged quadratically recovers the clipped bound exactly. This also gives, with absolute constants,
$$
 \sum_{i>h}q_i^2=\Omega\left(\frac{t^2}{E+h+t}\right)
 \qquad\text{if } E+h+t\le a\,t^2/\log(2t)                          \tag{7}
$$
for sufficiently small absolute $a>0$. Indeed [the colour-class estimate](LayeredRecovery.md#2-measuring-the-entire-profile) gives $M_p(t)\ge c_0tp$ up to $p\le t/\log(2t)$. Choose $p=\lceil 2(E+h+t)/(c_0t)\rceil$ with $c_0\le1$ and decrease $a$ to keep it in range.

For any probability distribution on survivors of intrinsic deficit at least $t$, use their full neighbourhoods. They have depth at least $t$ by insertion of the centre into a compatible selection missing it. Now the left side of (6) is expected codegree **outside the $h$ most heavily used vertices**, for two independent draws, including the diagonal. For a uniform family of $m$ distinct centres, (3) without replacement likewise gives
$$
 \frac{1}{\binom m2}\sum_{x<y}|(N_H(x)\cap N_H(y))-Z|
 \ \ge\ \frac{(M_p(t)-E-|Z|)_+}{\binom p2},\qquad 2\le p\le m.         \tag{8}
$$
Use the union bound over sampled pairs outside arbitrary $Z$. Thus neither self-intersection nor a small common core can supply this bill. In particular if $t\ge\epsilon E$, $t$ grows, and $|Z|\le At$, one may choose constant $p=p(\epsilon,A)$ in (8) to force average distinct-pair overlap $\Omega_{\epsilon,A}(t)$ off $Z$ whenever $m\ge p$. The same centres and the same original witnesses work for every $Z$. No new deficits need be proved after the payment.

## 4. A separation at unchanged rank

For every $b\ge2$ the following triangle-free host has $W_\varnothing(c)=b$ but permits net recovery at least $M(b)-2b-1$. Even the full unpaid homomorphism recurrence can therefore lose an unbounded factor by [Ramsey growth](https://arxiv.org/abs/1302.6279).

Take a core $K$ of $2b+1$ leaves and a disjoint set $P$ of $bM(b)$ leaves split into $M(b)$ private groups of $b$. Write $L=K\cup P$, $N=|L|$. Use the [selector construction](RowHomomorphisms.md#3-realizing-an-arbitrary-target-at-every-depth-through-b) with one centre adjacent to $L$ and the family $\mathcal B$ consisting of **all** $(b+1)$-subsets of $K$ and the single set $P$. For each $B$ make $N-|B|$ independent selectors adjacent to $L-B$. Join each pair of selectors from different groups by a private three-edge path. Let $q$ count those paths.

The rank is $c=N+q$. Each path gives one internal vertex unless both endpoints are selected, when it gives none. If several groups occur, dropping a selector of one recovers at least one path vertex until at most one group remains. This optimization works with any leaves forbidden. The centre excludes all leaves, so with the centre the best order is $1+N-(b+1)+q=c-b$. Without it the whole group for $B$ and all allowed leaves of $B$ are optimal for that choice, with the option of just taking leaves and path interiors. Every vertex except the centre occurs in a maximum. Thus only rows at the centre succeed at positive depth, and for $J\subseteq L$ their depth is
$$
               \min\{b,\ (|J\cap K|-b)_+,\ |J\cap P|\}.
$$
Every successful row uses a strict majority of the core. Hence no two are disjoint and the unpaid value is exactly $b$.

Give each vertex of a triangle-free Ramsey extremizer at budget $b$ the core and its own private group as row. Each has depth $b$. Pay for $K$ once. All residual rows are disjoint and the output rank is exactly $c$, since the old maximum using the selector group for $P$ avoids $K$. For a deletion experiment attach $b$ independent sites on the full leaves as input and delete them to recover this host. Its unpaid value only breaks even, while (1) gains at least $M(b)-3b-1$ over the input, positive for all sufficiently large $b$. With distinct draws all repeated contacts are confined to $K$, despite identical large pairwise intersections. This example lies below Ramsey order.

[Checks](collision_recovery.py) test the probability formulas, frozen safety including removal of a centre and restoration of a lost tip, and a strict order gain by the construction. The unresolved step is to force a violation of (1) for some deletion in a maximum-order first failure. The core example illustrates why an untrimmed overlap lower bound cannot by itself rule out a profitable payment.
