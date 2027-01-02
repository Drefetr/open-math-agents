# Packing whole supports inside a single near-maximum

[RecordTransversals §3](RecordTransversals.md) obtained disjoint supports across different selections, or disjoint witness points in one selection. Here we obtain **disjoint supports in one selection for adaptively grouped returns**. The groups can grow polynomially. We also handle prescribed bounded blocks, with a precise exception involving edges between different blockers. The proof extends [CommonTipPacking](CommonTipPacking.md) to sampled blocks and controls the number of edges losing support, including edges with no opened tip.

## 1. Statement

Use a four-clique-free graph of safe cap $C$ at a least failure, of order $n>M(C)$. Safety excludes triangles and bare edges. The Ramsey order $M(c)$ is the largest order of a triangle-free graph with independence number at most $c$. We use smaller-cap comparison, $n=\Theta(C^2/\log C)$ and maximum degree at most $C$ as in [RainbowReturns §3](RainbowReturns.md). All asymptotics below are for sufficiently large $C$.

Prescribe any collection of at least $\delta n$ disjoint nonempty blocks of at most $w$ vertices, with $\delta>0,w$ fixed. Singletons are allowed. One may also take original bare edges and induced diamonds. Indeed a maximal disjoint packing of those records leaves $m$ vertices with no originally bare edge and at most one internal triangle per edge. Sampling these vertices at rate $1/\sqrt C$ and discarding a point per sampled triangle gives original safe rank at least $5m/(6\sqrt C)$ since there are at most $mC/6$ triangles. Hence $m=O(C^{3/2})=o(n)$.

There is a preliminary deletion $Y$ and a choice of $p=\Theta(C/\log C)$ surviving blocks, pairwise anticomplete, with union $W$. Put $j=\lfloor p/8\rfloor$. For every further exterior veto $Z$ of at most $c C/\log^5 C$ points, the graph
$$
                   H=G-(Y\cup W\cup Z)
$$
has an intrinsic safe set $T$ of size at least $C-j+1$. The following hold for **each** such $T$. All blockers are original. A point $x$ of a block is blocked by a bare neighbour in $T$ or two points of $T$ forming a triangle with $x$. For the latter the opposite edge needs a tip in $H-T$, called a direct tip.

1. At least $c C/\log^5 C$ whole blocks can be completely blocked with disjoint witness points and direct tips between blocks. Reuse within a block is allowed.
2. Designate any one point per block, even after seeing $T$. For any integer $a\ge1$, one can form at least
$$
                   \left\lfloor\frac{c C}{a^3\log^5 C}\right\rfloor        \tag{1}
$$
disjoint groups of $a$ designated points each, with **full** disjoint supports between groups, provided $|Z|\le c C/(a\log^5 C)$. Each designated point has a blocker. Each group has an intrinsic witness in $T$ consisting of its blocker points. Its support adds a chosen surviving tip outside $T$ for every edge among those points, including edges between blockers. Thus deleting all the other groups' supports at once leaves this witness intrinsically safe and still blocking the whole group in the original comparison.

The same opening works for every $a$. For singleton blocks this is the full [support test](RecordTransversals.md#2-a-bounded-transversal-for-a-prescribed-total-loss) for total blockage on the selected groups, using singleton rank one. For larger blocks (1) does not promise full support for all vertices of each block together. We detail this distinction in §4.

## 2. Two bounds for the same set of lost tips

Partition all vertices into the given blocks and remaining singletons. In this section measure tip lists in **blocks**. A block supplies a tip of an edge if it contains at least one common neighbour of its endpoints. Delete only whole blocks in the preliminary step. Fix small constants $\lambda,\eta>0$, in that order, set
$$
 \rho=\lambda/C,\quad p=\lfloor\delta n\rho/8\rfloor,\quad
 y=\lfloor\min(\delta n/4,M(j)/4)\rfloor,\qquad B=4wnC/y=O(C\log^2 C).
$$
Write $L_e$ for the current tip list. Whenever for any block set $U$ and integer $r\ge0$ more than $B(r+1)^2|U|$ edges satisfy
$$
              L_e\cap U\ne\varnothing,\qquad |L_e-U|=r,              \tag{2}
$$
delete $U$. Charge each counted edge $1/(r+1)^2$. Each new charge on a surviving edge strictly decreases $r$, so its total charge is below two. This spends at most $y$ vertices since the total charge is at most $nC$ and a deleted block costs at most $w$. Freeze the resulting graph $K=G-Y$. Including **zero** in (2) will control incidental edges.

Sample each surviving candidate block independently with probability $\rho$, obtaining $\mathcal X$. For every integer
$$
  100\log n\le h\le h_*=\lfloor\eta p^2/B\rfloor,\qquad
  |U_0|\le h/(16\log n),
$$
consider the edges with
$$
     L_e\cap U_0\ne\varnothing,\qquad L_e\subseteq U_0\cup\mathcal X. \tag{3}
$$
With high probability simultaneously for all these choices,

* fewer than $p/32$ sampled blocks outside $U_0$ occur in the lists of (3),
* at most $5Bh$ edges satisfy (3).

Here are details of the uniformity. Starting at $U_0$, whenever an edge meets the current set in a tip block and all its $r\ge2$ remaining tip blocks are sampled, absorb all $r$. With high probability no sequence reaches $h$. Up to the first crossing, bound the sum over abstract sequences of probability times $\exp(\text{number absorbed})$. The extension factor is at most
$$
                 Bh\sum_{r\ge2}(r+1)^2(e\rho)^r=o(1)
$$
since $Bh\le\eta p^2$ and $p\rho=O(1/\log C)$. Each fixed sequence requires disjoint sampled batches, so the product bound is valid without conditioning on unsuccessful trials. The sum for positive lengths is at most one. A crossing costs at least $\exp(h-|U_0|)$, dominating the at most $n^{1+h/(16\log n)}$ starts even after summing over $h$.

At termination the edges of (3) have zero or one remaining tip block, giving the second bound by (2). For any terminal set of size below $h_*$ there are at most $4Bh_*$ possible sole outside blocks. The chance of sampling at least $p/64$ is at most $(256 e\rho Bh_*/p)^{p/64}$, with base $O(1/\log C)$. This beats $n^{1+h_*}$ choices because $h_*\log n=o(p)$. Adding the absorbed blocks proves the first bound. Both conclusions persist upon thinning the sample.

The expected sample size is at least $6p$, and with high probability the size exceeds $4p$. The expected number of edges between sampled blocks is at most $nC\rho^2/2<p$ for small $\lambda$. With positive probability one can remove a block per conflict and retain $p$ blocks satisfying both bounds. These give $W$. The bill $|Y|+wp+|Z|<M(j)<n-M(C-j)$ guarantees the claimed $T$ by comparison.

## 3. Packing in that selection

For any forbidden set of exterior tips $D\subseteq H-T$, take $U_0$ to be all blocks meeting $Z\cup D$. If $|Z|+|D|\le h/(16\log n)$, every edge of $T$ with no tip left in $H-D$ satisfies (3). Indeed it had a tip in $H$, all such tips are in $D$, and any other tips in $K$ were removed in $W$ or $Z$. Thus at most $5Bh$ edges are lost and fewer than $p/32$ opened blocks contain **any** tip of a lost edge. This is a virtual deletion. We never assume $T$ remains safe after it.

Remove also $Q\subseteq T$ from the comparison. At most $j-1+|Q|$ blocks have even one insertible vertex against $T-Q$, by returning one per such block in $G$. Every other block outside the $p/32$ exceptions has blockers for every vertex with direct tips avoiding $D$. This proves assertion 1 greedily with $h=h_*$, putting used witness points into $Q$ and used tips into $D$, skipping already assigned blocks. Each step spends at most $2w$ witness points and $w$ tips. Since $h_*/\log n=\Omega(C/\log^5 C)$ and $h_*=o(p)$, the stated number of steps fits for small $c$.

For assertion 2 use $h=\lfloor h_*/a\rfloor$. Whenever (1) is positive, $h\ge100\log n$ for large $C$. Before each group, let $Q,D$ be all earlier witness points and tips respectively. A group uses at most $2a$ witness points and $a^2$ tips since its witness is triangle-free. Hence (1) steps fit the tip budget including $Z$, and use $o(p)$ blocks and witness points, uniformly in $a$.

With $D$ fixed, greedily choose $\lfloor p/8\rfloor$ distinct unused blocks and a blocker of their designated point with mutually disjoint witness points outside $Q$. Add the at most two points per choice temporarily to $Q$. At every step the preceding insertion bound, the skipped blocks and the $p/32$ exceptions together exclude fewer than $p$ blocks. The direct tips need only avoid $D$, since these choices compete for places in one group.

On this list join two entries if their witness points have any lost edge across them. This graph has at most $5Bh$ edges by disjointness. Writing $m=\lfloor p/8\rfloor$, it has an independent set of size at least
$$
            \frac{m^2}{m+10Bh}\ \ge\ a
$$
by taking earlier vertices than all their neighbours in a random order and applying Cauchy. The last inequality follows from $Bh\le\eta p^2/a$, $a=o(p)$ and sufficiently small fixed $\eta$. Keep $a$ such entries and discard the temporary choices elsewhere. Every internal edge of the new witness now has a tip outside $D$. All tips are outside $T$ by triangle exclusion. This proves (1). In particular the method pays the quadratic cost of a group's tips and one extra factor of $a$ to avoid conflicts between its members.

## 4. The remaining obstruction for prescribed blocks

Suppose the greedy packing of fully supported whole blocks stops early at the scale of assertion 1. Use its $Q,D$ and the same argument as in §3 to extract $\lfloor p/(8w)\rfloor$ further whole blocks with complete blocker lists on disjoint witness points, each direct tip available outside $D$. Each list uses at most $2w$ points. Each list must contain an edge between blockers of **different** vertices with all surviving tips in $D$. Otherwise that block extends the packing. In particular for bare-edge blocks $xy$ there are disjoint four-cycles $xuvyx$ with $u,v\in T$ and $uv$ supported only in $D$ in $H$. The direct blocker for each endpoint uses at most one pair, so the lost edge cannot be internal to either blocker.

This exception is real on a fixed selection. Take disjoint four-cycles $x_i u_i v_i y_i x_i$ and one extra point $z$ adjacent to every $u_i,v_i$. Open the bare pairs $x_i y_i$. All $u_i,v_i$ form an intrinsic safe selection. Each endpoint has a unique bare blocker there and no direct tip is needed. Yet every whole pair needs $z$ for its witness edge. At most one whole pair can have a disjoint full support in that selection, whereas grouping the $x_i$ alone has no such restriction. This control does not meet Ramsey order.

The open issue is forcing a cheap transversal, or ruling out the surviving supports at Ramsey order. The proof provides neither a universal cap drop nor full support for arbitrary prescribed groups. [Checks](joint_supports.py) test block absorption, lost edges and packing against actual tip lists.
