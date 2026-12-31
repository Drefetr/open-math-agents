# How a deep conditional witness resists splitting

[Conditional depth](ConditionalDepth.md) left open why its second outcome could escape far above the minimum. One can select the witnesses so that every such escape carries a separator obstruction against **every** inexpensive base. The new ingredient is to vary the number of sample points needed to certify a witness. The varying price is a proof device. The output still uses ordinary unit copies.

## 1. The alternative

Use one four-clique-free graph $G$ of maximum order $n=L(C)>M(C)$ at a least failure. As in ConditionalDepth, delete $Y$, freeze the bare edges and triangles of $H=G-Y$, prescribe a safe seed $X$, and charge previously used vertices $D$ disjoint from $X$. Safety means avoiding every frozen conflict. Write
$$
 F=V(H)-(X\cup D),\qquad t(S)=C-|S\cap F|,\qquad
 a=\min_{S\supseteq X,\ S\ {\rm safe}} t(S).
$$
Assume the **deep case** there. In detail, $g=\log C/\log\log C$, $|Y|+|D|+(C+1)|X|\le Cg^A$ for fixed $A>0$, $|W|\ge\eta n$ for fixed $\eta>0$, and $a>K g^A\log C$ for sufficiently large $K$. Put
$$
                     f(q)=q+\frac{q}{2+\log(1+q/a)} .
$$
Then there are common integers $t,r$ with
$$
       a\le t\le O_A(C\log g/\sqrt g),\qquad f(r-1)\le t<f(r)
$$
and $\exp(\Omega(t\log(t/(g^A\log C))))$ inclusion-maximal safe sets $U$ through $X$ at depth $t$, pairwise separated by more than $t/4$ on $W\cap F$. Each has a fixed set of $r$ distinguished points $P\subseteq U\cap W\cap F$ satisfying
$$
  \boxed{\quad t(S)\ge f(q)\quad
       (S\supseteq X\ {\rm safe},\ q\le |S\cap P|,\ 0\le q<r).\quad}       \tag{1}
$$
Here and below $q$ is integral. The distinguished sets can vary with $U$. For each $U$ its one choice works simultaneously against all bases and all splittings.

Thus either these families already occur at $t=O(a)$ or the following structure is forced when $t/a$ grows.

* Against any depth-$a$ base, every permissible bipartite projection of the original conflicts needs $\Omega(r/(2+\log(1+r/a))^2)$ vertices to separate the distinguished points into balanced parts.
* Splitting into groups of size at most $200a$ using $\lceil r/(200a)\rceil$ parts incurs **linear** total loss. This holds even for arbitrary rearrangements of the points of several different minimum bases. Section 4 makes the price explicit for projections, counting each shared base point according to the groups it actually touches.

These are claims about the same near-maximum sets, with $r=\Theta(t)$. They do not prove that the deep alternative is impossible.

## 2. Selecting the witnesses and the finite recovery test

For the finite argument it suffices that $a>0$. Clear $Y,D,X$ and the external neighbours of $X$ in $H$, leaving $R$. Put $m=n-|R|+1$, $V=W\cap V(R)$ and assume $N=|V|\ge m$. For any $m$-sample $I\subseteq V$, make one extra copy per sampled vertex in $R$, using independent fibres with complete adjacency along edges. The output is four-clique-free of order $n+1$. As in [the finite test](ConditionalDepth.md#2-finite-recovery-test), an excess projects to an intrinsically safe set in $R$. It can take $X$ in $H$ and extend there to a maximal $T$ with $|I\cap T|\ge t(T)+1$.

If there is such an excess, take the **least positive** $r$ for which some maximal $U$ through $X$ has $|I\cap U|\ge r$ and $t(U)<f(r)$. This exists since $f(q)\ge q$. Distinguish any $r$ of its sampled points. Minimality gives (1) since extending a safe set cannot raise its depth. In particular $t(U)\ge f(r-1)$, including when $r=1$. The new $U$ need not itself violate the unit-copy cap. This distinction is needed for the argument.

Consequently if for one sample every candidate fails (1), or even fails any necessary splitting test below, the actual unit copies gain order. There is also a counting version. At each depth $t$ cover the traces on $V$ of the eligible maximal sets by $F_t$ balls of radius $\lfloor t/4\rfloor$ with representatives in the family. Eligibility can use any necessary tests, allowing arbitrary distinguished sets in $V$ before sampling. Write $\theta_b$ for the probability that a safe set of $H$ meets a uniform sample in more than $b$ points. If
$$
 \theta_b+\sum_{a\le t\le 3b/2}F_t\,
 \Pr\left(\mathrm{Hyp}(N,\min(N,C-t),m)\ge \lceil 5t/12\rceil\right)<1,     \tag{2}
$$
there is an order gain. Indeed outside the exceptional event $r\le b$, while $t<3r/2$. A representative retains at least $2t/3-t/4$ sampled points. The hypergeometric parameters are population, distinguished population and sample size. This proves (2) by a union bound.

For Section 1 the [same sampling estimate](ConditionalDepth.md#3-inverting-the-test) gives $b=O_A(C\log g/\sqrt g)$ with $\theta_b=o(1)$ and $mC/N\le\mu=B_\eta g^A\log C$ by Ramsey order. The tail in (2) is at most $(12e\mu/(5t))^{5t/12}$ by counting subsets of sample positions. For sufficiently large $K$ this is at most $\exp(-(t/3)\log(t/\mu))$. Use maximal separated lists. If every $F_t<\exp((t/6)\log(t/\mu))$, (2) holds for large $C$, a contradiction. Take a largest class of equal $r$ in the resulting list, losing at most a factor $t+1$ since $r\le t+1$. In fact $f$ increases by more than one per step. This proves Section 1's count with the strengthened eligibility.

## 3. The simultaneous splitting inequality

Use one witness $U$ and its $P$. Choose $k-1$ arbitrary safe bases $B_2,\ldots,B_k$ through $X$. Start with the fresh parts of $U,B_2,\ldots,B_k$ as a multiset. Redistribute these occurrences into $k$ sets without repeats within a set. Distinguish only the occurrences from $P$ in $U$. Let the bins receive $q_i<r$ distinguished occurrences each, summing to $r$. Include $X$ in every bin.

Delete $z$ fresh occurrences altogether to make all bins safe, losing $p$ distinguished occurrences. With $p_i$ such losses in bin $i$, (1) applies there to $q_i-p_i$. Total depth after deletion is exactly $t+\sum_{i=2}^k t(B_i)+z$. Since $f$ is increasing with derivative at most $3/2$,
$$
 \boxed{\quad z+\tfrac32 p+\sum_{i=2}^k t(B_i)
                > \sum_{i=1}^k f(q_i)-f(r).\quad}                     \tag{3}
$$
This counts actual deletions, including a tip covering several triangles in its bin only once. The proof never requires the redistributed sets to extend back to their starting bases.

For two bins with smaller load $s\le r/2$ the right side is at least
$$
 s\left(\frac1{2+\log(1+s/a)}-\frac1{2+\log(1+r/a)}\right).
$$
For $s\ge a$ this is at least $s\log(3/2)/(2+\log(1+r/a))^2$. For $k=\lceil r/(200a)\rceil$ and every $q_i\le200a$ the right side is at least
$$
       r\left(\frac1{2+\log 201}-\frac1{2+\log(1+r/a)}\right).
$$
When all bases have depth $a$, their total charge is below $r/200$. Thus for $r/a$ sufficiently large, $z=\Omega(r)$ even allowing $p=z$. The ratio $200$ is only a convenient constant.

## 4. All projections, with a price for repeated contacts

Use a common base $B$ and write
$$
 E=(U-B)\cap F,\qquad J=(B-U)\cap F,\qquad L_0=X\cup(U\cap B\cap F).
$$
Each forbidden pair or triple in $E\cup J\cup L_0$ meets both $E$ and $J$ by safety of the two inputs. Choose any one such cross pair per conflict, giving a bipartite graph $Q$ on $E,J$. Put $L_0$ in all bins. Assign each point of $E$ to one bin and each point of $J$ to all but one bin. A distinguished common point can nominate any one of its copies. This respects the multiplicities of one $U$ and $k-1$ copies of $B$.

For any $Z\subseteq E$, discard $Z$ from its assigned bins. Let $h_y$ count the distinct bins containing projected neighbours of $y\in J$ outside $Z$. Omit $y$ from one such bin when possible, and delete its copies in the other touched bins. All projected edges have been avoided, so all outputs are safe. Consequently whenever the nominated counts before deletions satisfy $q_i<r$,
$$
 |Z|+\tfrac32|Z\cap P|+\sum_{y\in J}(h_y-1)_+ +(k-1)t(B)
                 > \sum_i f(q_i)-f(r).                               \tag{4}
$$
A single base point can charge many groups but never more than once per additional touched bin. In particular for the bounded group sizes of Section 3, even after discarding $o(r)$ entrants the sum of repeated group contacts is linear when $t(B)=a$ and $r/a\to\infty$.

For two bins let a vertex separator of $Q$ leave each component with at most $2r/3$ distinguished points. Group those components, the removed vertices as individual items, and the common distinguished points as individual items into two loads between $r/3$ and $2r/3$ for $r\ge 2$. Take any item in this interval or accumulate smaller ones until reaching $r/3$. Give each entrant its group's bin, each base-only point the opposite bin and nominate common points by group. Every conflict remaining in a bin projects to an edge between groups, hence touches the separator. Deleting the separator's single occurrences suffices. Now (3) gives the claimed bound since $a=o(r/(2+\log(1+r/a))^2)$ as $r/a\to\infty$. This argument also works if common points outside $X$ are first removed from both copies to extinguish their actual triangle constraints before projection, charging two deletions per point and at most one lost nomination. Assign any such lost nominations as individual items before deleting.

## 5. Why select a new witness?

Take an isolated seed $X$ of size $a$ and no previous points. In $H-X$ put $l>a$ disjoint copies of the complete bipartite graph with shores of sizes two and three. Sample all short shores. For the finite setup, add $2l-a-1$ disjoint extra edges to form the original graph with one endpoint of each edge in $Y$ and the other retained as an isolate in $H$. This keeps the displayed modules and the seed in $H$ and adds the same number to both the original cap and the fresh rank. Then $m=2l$.

Taking all short shores gives a genuine excess at depth $a+l$ with $2l$ sampled points. But taking only $a+1$ short shores already gives an excess at depth $2a+1$. In particular the selected $r$ is at most $2a+2$. The large observed depth need not reflect an obstruction.

In contrast, take one complete bipartite module with shores $l,2l-a-1$ for $l>a+1$, the same seed, and $l-a-1$ extra edges treated as above. Sample the short shore. The only maximal selection through the seed using any sampled point has depth $l-1$ and contains the whole short shore. Thus the selected $r$ is of order $l$ even with fixed $a$. The projection against the long shore is complete bipartite. Both examples are far below first-failure order. The second only resists interpolation on the indicated sample.

[Checks](depth_splitting.py) test the finite copy and splitting bounds, including triangle tips and the two families. The outstanding issue is whether the required highly connected exchanges can persist at Ramsey order throughout the sample space. The proof is on paper.
