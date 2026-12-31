# A common exceptional set for exterior returns

[IntegratedReturns](IntegratedReturns.md) found a dense region but its rank might have been only a constant fraction of the original cap. Use a **linear** penalty for lost rank, and return an independent subset of the owners. This avoids all two-owner charges. The resulting region has rank $C-o(C)$ and order $n-o(n)$. Its exceptional set is chosen **before** the safe maximum, the exterior veto, and the attempted assignments. The test therefore also constrains every original maximum at full cap.

## 1. Finite statement

Suppose $G$ is four-clique-free at the least failing safe cap $C$, of order $n>M(C)$. Here $M(j)$ is the maximum triangle-free order at independence number at most $j$, with $M(0)=0$. Throughout use $s(X)$ for safe rank with conflicts **frozen in $G$**. A safe selection avoids original bare edges and triangles. An intrinsic safe selection on $X$ is originally safe. Hence $s(V)=C$ and $|X|\le M(s(X))$ whenever $s(X)<C$.

For any real $w>0$, take $U$ maximizing $|U|-w s(U)$ over all vertex subsets including the empty set. Put
$$
 Z=V-U,\qquad c=s(U),\qquad r=C-c,\qquad e=n-M(C).
$$
Comparison first with $V$, then with each $U-D$, gives
$$
 |Z|\le wr,\qquad w[c-s(U-D)]\le |D|.                         \tag{1}
$$
If $r>0$, then
$$
              M(r)+e\le n-M(C-r)\le |Z|\le wr                 \tag{2}
$$
by smaller-cap comparison and disjoint union. In particular $r=O(w\log(2+w))$ for $w\ge1$ by [classical Ramsey growth](RankLoss.md#1-the-price-through-a-vertex). This uses no leading constant or assumption on the jumps of $M$.

Take **any** originally safe $S$, even crossing $Z$, and **any** $Y\subseteq V-S$. Put $X=(S\cup Y)\cap U$, $O=U-X$. For each $i\in S\cap U$, let $q_i$ be the minimum size of a subset of $O$ meeting every original blocker wholly in $O$. A blocker is a bare neighbour of $i$ or two vertices forming a triangle with $i$.

For every independent $I\subseteq S\cap U$,
$$
                 \sum_{i\in I}(w-q_i)\le |X|.                  \tag{3}
$$
Indeed remove $X$ and minimum covers for $I$. Every remaining safe selection can take all of $I$ back inside $U$. One-owner conflicts meet their covers and two-owner conflicts are impossible. Apply (1). This argument does not require $S\cap U$ to be a maximum in $U$.

For $0\le h<w$ put $P=\{i\in S\cap U:q_i\le h\}$. The graph on $P$ is triangle-free and (3) gives
$$
 \boxed{\quad |P|\le M\!\left(\left\lfloor\frac{|X|}{w-h}\right\rfloor\right).\quad}       \tag{4}
$$
Every other owner of $S\cap U$ has more than $h/2$ mutually disjoint blockers in $O$, since the union of a maximal disjoint list is a cover. The list uses only actual original conflicts. In particular (4) bounds owners with cheap covers even if one tests the larger exterior $V-(S\cup Y)$ instead.

The same proof bounds **joint** allocations. For integer $t\ge1$ with $2(t-1)<w$, greedily assign $t$ disjoint blockers to one new owner at a time, avoiding every point already assigned. At a maximal allocation the unserved owners inside $U$ number at most
$$
 M\!\left(\left\lfloor\frac{|X|+2t|S|}{w-2(t-1)}\right\rfloor\right).          \tag{5}
$$
Use the union of assigned blockers as an additional veto. These reservations are disjoint across all owners, though they need not form one safe selection.

## 2. The size of the common exception

Fix $0\le\sigma<1/2$ and $\varepsilon>0$ with $\sigma+\varepsilon<1/2$. Take
$$
                 w=C^{1/2+\sigma+\varepsilon}/\sqrt{\log C}.
$$
Then
$$
 r=O(C^{1/2+\sigma+\varepsilon}\sqrt{\log C}),\qquad
 |Z|=O(C^{1+2\sigma+2\varepsilon})=o(n).
$$
For every $S$ and every $|Y|=O(C^{1+\sigma})$, (4) with $h=w/2$ leaves at most $O(C^{1-2\varepsilon})$ poor owners in $S\cap U$. The same bound holds for the unserved owners in (5) with $t=\lfloor C^\sigma\rfloor$, using $M(j)=O(j^2/\log(2+j))$. This includes every frozen maximum of $U$ and every maximum of $G$.

There is a useful sharper tradeoff at $\sigma=0$. For fixed $A$ and any $\eta>0$ use $w=K\sqrt{C/\log C}$ with a sufficiently large constant $K=K(A,\eta)$. Then $|Z|=O_{A,\eta}(C)$ and $r=O_{A,\eta}(\sqrt{C\log C})$. For **every** $|Y|\le AC$, at most $\eta C$ owners of any safe $S$ inside $U$ have $q_i\le w/2$, by (4). Consequently if a family of original maxima each has at least $2\eta C$ such poor owners (even for different allowed vetoes), each has at least $\eta C$ of them in the same $O_{A,\eta}(C)$-point set $Z$. Only $O_{A,\eta}(1)$ pairwise disjoint such maxima are possible. Their existence forces $r\ge\eta C/w$ by (1), matching the upper scale up to constants.

If $Y=\varnothing$ and **all** owners of $S$ are poor, the conclusion strengthens to $S\subseteq Z$ for sufficiently large $K$. Otherwise take $m=|S\cap U|>0$ and $a=\alpha(G[S\cap U])$. Then $m\ge wa/2$ by (3), whereas $m/a=O(\sqrt{m/\log(2+m)})=O(\sqrt{C/\log C})$ by $m\le M(a)$. The same $Z$ works for all these sets.

## 3. Exact maxima and a common safe comparison

Here is a uniform result even if a maximum meets $U$ only sparingly. Fix $0<\theta<1/2$ and use $w=C^{1-\theta}$. For **every** original maximum $S$ with $m=|S\cap U|>0$, all but $o(m)$ of those $m$ owners admit $\Omega(w)$ disjoint compensation records each, with a separate originally safe comparison $T\subseteq V-S$ of deficit $O(\sqrt{Cw\log C})=o(C)$ per owner.

Indeed (4) with $Y=\varnothing$, $h=w/2$ gives $O((m/w)^2)=o(m)$ exceptions, uniformly even for bounded $m$. Fix a good owner $i$. Choose $\lfloor w/4\rfloor$ disjoint blockers in $U-S$ and one start from each. The starts $X$ lie in $N(i)$ and are therefore safe. All conflicts in $X\cup(S-\{i\})$ are mixed, and every transversal costs at least $|X|-1$ by the cap. Pick a mixed conflict and reserve it and the entire blocker of each of its starts. This uses at most five points, and at most three in the set on which the transversal is measured. Repeat on unused points with conflicts frozen. This gives at least $(|X|-1)/3$ records, reading the inequality with integer rounding upwards. Each gives a path from $i$ through a start to a point of $S-\{i\}$, and the full original cliques are reserved even if the second conflict uses two starts. This is the [mixed assignment](PrescribedBatches.md#2-local-packing) applied to the already fixed maximum.

The union of all first blockers lies in $N(i)$, hence is safe. Exclude $S$ and the closed neighbourhood of this union at cost $O(Cw)$. Smaller-cap comparison and $M(d)=\Omega(d^2/\log d)$ give a safe remainder of size at least $C-O(\sqrt{Cw\log C})$. Adjoin the union to obtain $T$. At [maximum order](DistanceRecovery.md) every vertex occurs in an exact maximum, by adding an independent twin. Thus there is always an original maximum meeting $U$ in that setting. We do not claim a prescribed vertex is one of its good owners.

### Several owners at once

Let $f=\lfloor C^\alpha\rfloor$, $t=\lfloor C^\beta\rfloor$ for positive exponents with $3\alpha+2\beta<1$. Choose $\theta>0$ small enough that $3\alpha+2\beta+2\theta<1$. With the same $w=C^{1-\theta}$, take any original maximum $S$ with $|S\cap U|=\Omega(C)$, or any frozen maximum of $U$. In any prescribed $W\subseteq S\cap U$ of size $\Omega(C)$ there are $f$ independent owners, each with $t$ records as above, all reservations disjoint, and **one** common safe $T\subseteq U-S$ with
$$
                     C-|T|\le r+O(Cft/w)=o(C).
$$
For every subset $A$ of the chosen owners, safety of $(T-D)\cup A$ forces $|D\cap T|\ge t|A|$. The records allow a second triangle to use two starts at its owner.

Build one group at a time. Mark as unavailable in $S$ all earlier owners and reserved points of $S$, at most $O(ft)$. In $U-S$ veto all neighbours of these unavailable points and the closed neighbourhoods of all earlier first blockers. This costs $O(Cft)$. By (4) with $h=w/2$, at most
$$
              O((Cft/w)^2)=o(C/f)
$$
owners in $S\cap U$ are poor at **any** stage. Each good owner supplies $3t+1$ disjoint blockers since $t=o(w)$. Apply the preceding mixed assignment to their starts against $S$ minus the current owner. Use cap $C$ for a global maximum and cap $c$ inside $U$ for a regional one. No mixed conflict can use an earlier unavailable base point, since it must be adjacent to a start. Reserve $t$ records and discard unused blockers.

For independence keep a candidate domain initially $W$, removing the chosen owner and its neighbours as well as newly reserved base points. If some current vertex has at least $|W|/(4f)$ neighbours in the domain, switch permanently to that independent neighbourhood, using triangle-freeness on $S$. Otherwise choose any good owner. Before a switch, fewer than $f$ choices lose at most $|W|/4+O(ft)$ points. After a switch, only $O(ft)=o(C/f)$ points are lost. The bound on poor owners always permits the next choice.

The first blockers are safe within each group and anticomplete across groups. Complete their union in $U$ by removing $S\cap U$ and its blockers' closed neighbourhoods at cost $O(Cft)$, applying (1), and adding the blockers back. This gives the stated deficit and the disjoint blockers prove the omission bound. In particular, failure of this construction on **every** original maximum would force every such maximum to have only $o(C)$ points in $U$ along that sequence of failures.

## 4. Why growth alone cannot close the gap

Here is an integer control for both the rank loss and the [harmonic test](IntegratedReturns.md#3-an-arithmetic-obstruction-at-the-original-cap). It is not a graph or an assertion about actual Ramsey numbers.

Put $b_i=3+\lfloor i/\log(i+e^4)\rfloor$ for $i\ge1$, where $e^4$ here denotes the exponential of four. Use increments $a_1=2$ and $a_i=b_i$ otherwise. For every sufficiently large power $N$ of four, replace the last $L_N=\lfloor N/\log N\rfloor$ increments through $N$ by $b_{L_N},b_{L_N-1},\ldots,b_1$ in that order. Write $F(k)=\sum_{i\le k}a_i$ with $F(0)=0$.

* The $b_i$ are nondecreasing, $b_1=3$, and $3\le a_i\le i+1$ for $i\ge2$. We have $F(k)\sim k^2/(2\log k)$ by summing the base increments, since the total change through $k$ is $O(k^2/\log^2 k)$ by geometric spacing.
* For $1\le j\le k$, the interval $(k,k+j]$ meets at most one reversed block because successive blocks are separated by a factor greater than two. If it meets $t$ entries there, their sum is at least $\sum_{i=1}^t b_i$. The other $j-t$ entries are unmodified with indices greater than $j$, so the total is at least $\sum_{i=1}^j b_i\ge F(j)+1$. This gives strict superadditivity with the gluing bonus.
* At every block end $N$ and $1\le j\le L_N$ one has $F(N)-F(N-j)=\sum_{i=1}^j b_i$. Thus for every fixed $0<\delta<1$ the harmonic test sum with $F$ in place of $M$ is $O_\delta(N/\log^2 N)=o(N)$. Also for $w=K\sqrt{N/\log N}$, the numerical inequalities $F(r)+1\le F(N)-F(N-r)+1\le wr$ permit $r=\lfloor K\sqrt{N\log N}/2\rfloor$ for all large block ends, by the same asymptotic for the unmodified partial sums.

The control rules out inferring a vanishing loss or the harmonic threshold from those scalar facts. The remaining issue is geometric. Can every original maximum be concentrated on the same small complement of a region of rank $C-o(C)$? The argument does not show that such concentration is realizable at first-failure order, or that the disjoint witnesses alone give an order gain. [Checks](linear_core.py) exercise frozen prices, assignments and the scalar control.
