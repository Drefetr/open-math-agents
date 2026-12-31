# A common depth through prescribed points

There is an unconditional source of exponentially many separated near-maximum selections through a safe seed, even when earlier selections are charged for reuse. If ordinary exchanges start too far from the cap, a random copy recovery forces a larger family at a depth selected by the graph. No individual deficit or Ramsey jump assumption is needed.

## 1. Statement

Use one four-clique-free graph $G$ of [maximum order](DistanceRecovery.md) $n=L(C)>M(C)$ at a least failing cap. Put $g=\log C/\log\log C$. Fix $A>0$, $0<\delta<1$ and a density $\eta>0$. Consider any of the following data together.

* Delete $Y$ and write $H=G-Y$. Freeze the triangles and bare edges of $H$. A safe set avoids these conflicts.
* Prescribe a safe seed $X$ of $H$ and previously used points $D\subseteq V(H)-X$ with $|Y|+|D|+(C+1)|X|\le Cg^A$.
* Choose any region $W\subseteq V(G)$ of size at least $\eta n$ and any integer $K g^A\log C\le j\le C^{1-\delta}$ for sufficiently large $K=K(A,\eta,\delta)$.

For each inclusion-maximal safe $T$ in $H$ containing $X$ define its depth
$$
           t(T)=C-|T-(D\cup X)|=C-|T|+|T\cap D|+|X|.
$$
Let $a=\min_T t(T)$. We have the following alternatives for large $C$.

1. If $a\le j$, at one depth $t\le 2j$ there are $\exp(\Omega(j))$ such $T$, pairwise separated by $\Omega(j)$ in symmetric difference outside $D\cup X$, and by $\Omega(j/\log C)$ inside $W-(D\cup X)$. Both hold on the same list.
2. If $a>j$, for some **single** depth $a\le t\le O_A(C\log g/\sqrt g)=o(C)$ there are
$$
 \boxed{\qquad \exp\!\left(\Omega\!\left(t\log\frac{t}{g^A\log C}\right)\right)
                 \qquad}                                             \tag{1}
$$
such $T$, pairwise separated by more than $t/4$ inside $W-(D\cup X)$. For $j\ge C^\zeta$ with fixed $\zeta>0$ the exponent is $\Omega_\zeta(t\log C)$. In this range they realize **every subset** of some $\Omega_\zeta(t)$ points in the chosen region as their restriction to those points.

All witnesses are maximal in $H$, including on the previously used points. Their fresh parts have size exactly $C-t$. The deep case does not give $t=O(j)$ or maxima of size $C$.

## 2. Finite recovery test

For any four-clique-free $G$ of rank at most $C$, choose $P$ outside $X$ in $H$ meeting every conflict touching $X$. All external neighbours suffice. Clear $Y,D,X,P$ and call the induced remainder $R$. Write $k=n-|R|$, take $V\subseteq V(R)$ of size $N$, and assume $m=k+1\le N$. For a uniform $m$-subset $I$ of $V$ copy each sampled point once in $R$, with independent fibres and complete adjacency along edges. This is a four-clique-free graph of order $n+1$.

Any excess projects to an intrinsically safe $U$ in $R$ with $|U|+|U\cap I|\ge C+1$. Positive fibres preserve bare edges and triangles under projection. Now $U$ is safe in $H$ and can take $X$ there. Extend to a maximal $T$ **in $H$**. Its fresh part contains $U$, so
$$
                         |T\cap I|\ge t(T)+1.                         \tag{2}
$$
This implication allows new bare edges in $R$ and even additions from $P$ or $D$ in the extension. It is the [conditional copy operation](ConditionalCopies.md) with the cost assigned to fresh points.

For $a\le t\le b$ cover the depth-$t$ traces on $V$ by $F_t$ balls of symmetric difference radius $r_t\le t$ with representatives at that depth. Put $\theta_b=\Pr(\max_S|S\cap I|>b)$ over safe sets $S$ in $H$. Let $\mathrm{Hyp}(N,s,m)$ count distinguished points in a uniform sample of size $m$ with $s$ distinguished among $N$. An order gain is possible if
$$
 \theta_b+\sum_{a\le t\le b}F_t
  \Pr\!\left(\mathrm{Hyp}(N,\min(N,C-t),m)\ge t+1-r_t\right)<1.          \tag{3}
$$
Indeed outside the exceptional samples (2) forces $t(T)<b$, and the representative has at least $t(T)+1-r_{t(T)}$ sampled points. Its trace size is at most $C-t(T)$. The last summand can be dropped. One sample avoiding all events installs the output. Taking $b=C$ gives $\theta_b=0$ without any sampling theorem.

## 3. Inverting the test

Use $V=W\cap V(R)$ with the full clearing above. By [Ramsey growth](https://arxiv.org/abs/1302.6279), $N\ge\eta n/2$, and $m C/N \le B g^A\log C =:\mu$ for a constant $B$ depending on the density. By the [mixed conflict sample estimate, Section 4](MixedConflicts.md#4-one-sample-with-simultaneous-conditional-witnesses), $\theta_b=o(1)$ for $b=\lceil B_A C\log g/\sqrt g\rceil$ with suitable constant. Indeed enlarge the sample to $\lceil Cg^{A+1}\rceil$ on $V$, then take a uniform sub-sample. The estimate applies since $N\ge C^{3/2}$ eventually and every safe set of $H$ is originally safe. Only the sublinear upper endpoint uses this estimate.

For $t\ge a>j$ take $r_t=\lfloor t/4\rfloor$. Sampling without replacement gives tail at most $(4e\mu/(3t))^{3t/4}$ by counting subsets of sample positions, since $K$ is sufficiently large. Use maximal separated families as covers. If every $F_t$ were below $\exp((t/4)\log(t/\mu))$, the sum would be at most $\sum_{t>j}\exp(-(t/4)\log(t/\mu))=o(1)$ by increasing $K$. Then (3) gives an order gain. This proves (1). For an arbitrary region $V$ the same inversion works with $\mu=mC/N$ whenever $j\to\infty$, $j\ge K'\max(1,\mu)$ and $\theta_b=o(1)$.

For the subset assertion, a family on $N$ points realizing no full set of patterns on $r$ points has size at most $\sum_{i<r}\binom Ni$. Indeed split on the last point, count the union and intersection of the two projected families, and induct with parameters $r$ and $r-1$, respectively. For $r>N$ the bound is trivial, and any nonempty family realizes the empty set. Here $\log N=O(\log C)$ by greedy independence and maximum degree $C$. Apply the bound with $r$ a sufficiently small constant times $t$. All patterns have witnesses at the **same** depth through $X$. In each single-omission witness the omitted point has an actual forbidden clique with all its other points present by maximality in $H$.

## 4. The inexpensive case

Take a minimizing $T$ and put $T_0=T-D$. This set is maximal outside $D$ with the conflicts frozen in $H$. Otherwise an enlargement and maximal extension would lower $a$. Apply [exact exchanges](ExchangeFamilies.md#1-exact-exchanges) with this base and labels in $W-(Y\cup D\cup T_0\cup N_H(X))$. Here are the details to handle the frozen boundary.

A positive fraction of the graph is eligible and has $O_\eta(\log C)$ neighbours on $T_0$, by total incidence at most $C^2$. Each label has a positive minimum blocker transversal size on the base, since adjoining it alone fails. Group these sizes dyadically, keeping a largest group with sizes in $[q,2q)$. Greedily choose independent labels with disjoint base neighbourhoods. Each choice removes $O_\eta(C\log C)$ labels, so the resulting list has length $L=\Omega_\eta(C/\log^3 C)$. For each label $i$ fix a minimum transversal $D_i$ on $T_0$ meeting the projections of the forbidden cliques created by inserting $i$. It avoids $X$ by eligibility.

For any $s=\lfloor j/(2q)\rfloor$ labels $B$ insert them and remove their transversals. Independence gives safety, and every removed point has a private blocker still preventing its return. Every unused label retains a blocker. These facts persist in any maximal extension in $H$, even if it takes points of $D$. Thus depth lies in $[a,a+j]$, the trace on the label list is exactly $B$, and the missing base points are exactly the chosen transversals. Greedily pack $s$-subsets with pairwise intersection below $s/2$. At least $2^{-s}(L/s)^{s/2}$ can be kept, since a random subset meets a fixed one in at least half with probability at most $2^s(s/L)^{s/2}$. This is $\exp(\Omega(j))$ since $\log(L/s)=\Omega_\delta(\log C)$ and $q=O_\eta(\log C)$. The differences on the labels and on the base are at least $s$ and $qs$ respectively. Keeping a largest depth class costs at most a factor $j+1$.

## 5. Iteration and the remaining obstruction

For any fixed $B_0>0$, use $A>B_0+2$ and start with $|Y|\le Cg^{B_0}$, $|X|\le g^{B_0}$. Repeat $\lfloor g^{B_0}\rfloor$ times, setting $D$ to the union of all earlier selections minus $X$. At each node one may choose a different positive-density region after seeing all previous choices. Every node has exponentially many children at a common cost, each contributing $C-o(C)$ fresh points. Along a branch the fresh parts are disjoint and safe in $H$, and each retains the same seed when it is adjoined. The maximal extensions themselves may overlap. The proof does not combine extensions from incompatible branches.

If a high individual deficit at $x$ triggers [logarithmic slack](LogSlack.md), one can also prescribe $X=\{x\}$ here within the stated budgets. For deficits exceeding $\lceil K g^A\log C\rceil$ the deep branch applies throughout the iteration at that lower scale. The nearly full selections avoiding $x$ and the conditional families through $x$ live in the same graph, at potentially different depths. Even in the absence of a high deficit the two-outcome result applies. The region can be the vertices of either [residual expansion alternative](TwoScales.md), using only its order. No witness is tested for safety in the residual graph.

The obstruction to recovery by (3) is now localized by depth and region. It remains possible that the required families exist. In particular the deep branch may escape to much larger cost than the minimum, and the inexpensive branch can be generated by ordinary local exchanges. No comparison or new numerical threshold follows here.

[Finite checks](conditional_depth.py) compare actual copied outputs with the depth events, ball covers and extensions across the previously used set.
