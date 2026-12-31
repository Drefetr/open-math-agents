# Paying only for the erasure columns that need replacement

[RestorationTable](RestorationTable.md) replaced the entire family at once and cleared every endpoint neighbourhood. Here retained columns keep actual erasure witnesses. The others pay a rank loss governed by their **total number of requested records**, even if many other columns are heavily used. One packing serves both kinds of columns.

There is also a common obstruction for all alternative witnesses of each replaced edge. It concerns the availability of whole records, so counting intersections of witness sets alone is unnecessary. Section 5 gives a version without the external independence preprint.

## 1. Setting and quantitative result

Use the maximum-order graph with both tie-breaks at the least failing cap $C$. Write $n=L(C)>M(C)$, where $M$ is triangle-free Ramsey order, and $B_j=n-M(C-j)$ for $1\le j\le C$. Freeze all bare edges and triangles in $G$. Safety excludes those conflicts. In particular degrees are at most $C$. Use $n=\Theta(C^2/\log C)$ as in [RankLoss](RankLoss.md).

Choose an induced matching of $m$ edges with endpoints $I$ and disjoint private pools $P_x$ as in [RestorationTable, Section 2](RestorationTable.md#2-a-linear-supply-at-both-endpoints). Each pool consists of $r$ disjoint blockers of $x$ and lies in $N(x)-N[y]$ for its mate $y$. We specify the order of construction in Section 4. With the same preprint input as that theorem one can take
$$
                 r=\Theta(C),\qquad m=\Theta(n/C).
$$
Take $r$ divisible by 1024, $b=r/1024$. A row is an endpoint $x$ and a column is an edge $j$. Give arbitrary nonnegative integer demands $b_{xj}$ on columns no later than the row's edge, with every row and column sum at most $b$. Write $w_j=\sum_x b_{xj}$ and ignore zero columns. For diagonal demands either endpoint of the edge can request records. On earlier columns the row is a source of paths, with no requirement that its root be selected in that column.

A column uses one common safe core. Each unit requests a whole record from the row pool to the core as in [RestorationTable, Section 1](RestorationTable.md#forcing-whole-records). It uses an original conflict in their union meeting the pool outside the core, with the full assigned blocker of each conflict point in the pool. Resources are the resulting at most five vertices. Neither the root nor any other endpoint may be spent. All requested records must be disjoint globally.

**Result.** Choose the edges, pools and a bank of disjoint safe sets before the demands. For every demand matrix there is a choice of columns and a simultaneous packing. Some columns keep cores of actual erasure witnesses. Write $J$ for the others and $K=\sum_{j\in J}w_j$. Each changed column admits either endpoint separately on the same replacement core. For $K>0$ its core deficit is at most
$$
 \boxed{\quad d_L+O(\log C\,\log^2(2L)),\qquad
 L=\lceil K/b\rceil,\qquad
 d_L=\min\{d\ge0:(L-1)C<B_{d+1}\}.\quad}                            \tag{1}
$$
Here $d<C$. In particular the loss is $O(\log C+\sqrt{K\log(2+K)})$ at the displayed linear scale of $r$. Indeed $d_1=0$, and for $L>1$ use $(L-1)C=O(K)$ and $B_{d+1}>M(d+1)$ by disjoint union. The polylogarithmic term is absorbed when $K>b$. Thus even for a total demand of order $n$, a changed volume $o(n)$ only costs $o(C)$ rank. With $K=0$ the original cores have deficit one.

The replacement cores can overlap. They must support their own two endpoint choices and their prescribed records. Requiring every replacement to support all endpoints simultaneously would be stronger.

## 2. Choosing actual witnesses before changing any column

For column $j$ let an option consist of an actual witness after erasing edge $j$, its core $R$ after removing both endpoints, and a terminal set $A\subseteq R$. Only records whose points **outside their row pool** belong to $A$ are offered. Before excluding the endpoints require that, for every demanded row, the minimum size of a set meeting all its offered records is at least $r/4$. The core is unchanged when $A$ is restricted. Options exist by using the online witness and its full core. The hitting bounds there are $r/2$ on the diagonal and $r-1$ on earlier columns. For diagonal demands every actual witness works with its full core.

Choose one option per column minimizing
$$
               \Phi=\sum_v(\ell(v)-4b)_+,\qquad
               \ell(v)=\sum_{j:v\in A_j} w_j .
$$
Only optimality under changing a single column is needed. Put
$$
    H=\{v:\ell(v)\ge5b\},\qquad Z=\{v:\ell(v)\ge3b\},\qquad
    J=\{j: |A_j\cap H|>r/16\}.
$$
These are the columns we replace. For **every option** $(R',A')$ of every $j\in J$,
$$
                 |A'\cap Z|\ \ge\ |A_j\cap H|>r/16.                  \tag{2}
$$
Remove the old column first. At each of its points in $H$ this saves exactly $w_j$ in the objective since $w_j\le b$. Adding the new column can cost at most $w_j$ per point, and only at points of $Z$. This proves (2), including points common to both options.

In fact, for every actual erasure witness of a changed column, restricting outside-pool terminals to $R'-Z$ must leave **some demanded row** with hitting number below $r/4$, or that restriction would be an option contradicting (2). For a diagonal column this means at least $r/4$ distinct points of $Z$ outside that row pool in the core of every witness, by the original $r/2$ hitting bound. For off-diagonal requests another witness might already lack enough offers even before restriction. The failed-row formulation still applies.

The cost can be bounded before replacements by the actual overload, or by pair intersections:
$$
 \frac{rK}{16}\le\sum_{v\in H}\ell(v)
 \le 5\Phi,\qquad
 4b\sum_{v\in H}\ell(v)
 \le \sum_{j\ne k}w_j w_k |A_j\cap A_k| .                           \tag{3}
$$
For the last bound the ordered pairs at each hot point contribute at least $\ell(v)(\ell(v)-b)$. The first inequality uses $J$, and $\ell\le5(\ell-4b)$ on $H$. Any trial options upper-bound the minimum $\Phi$. Also $3b|Z|\le C\sum_j w_j$. In particular if some trial family has zero overload, all columns can remain actual. This is a sufficient selection rule. A positive $K$ does not prove that a different packing needs replacements.

### A smaller-cap price for failure at a prescribed deficit

One can run the choice rule again with a fixed rank allowance $1\le D\le r/8$. In addition to the actual cores allow any safe $R$ of size at least $C-D$ excluding the column endpoints and admitting either separately. Impose the same $r/4$ record test. Recompute all loads and $J,Z$ in this larger system. If $J$ is empty the joint packing below already works within that allowance. Otherwise there is a price on the same $Z$ for every $j\in J$.

Let $E_j$ be the two endpoints. Let $Q_j$ consist of $N[E_j]$ together with the pools of all demanded rows in that column. For a diagonal column $Q_j=N[E_j]$. When $|Q_j|<B_{D+1}$ we have
$$
    \boxed{\qquad |Z-Q_j|\ge r/2,\qquad
       B_{D+1}\le |Q_j|+|Z-Q_j|-r/2 .\qquad}                         \tag{4}
$$
The unconditional statement is
$$
    B_{D+1}\le |Q_j|+(|Z-Q_j|-r/2)_+ .
$$

Indeed delete $Q_j$ and all but at most $r/2$ points of $Z-Q_j$. If the cost is below $B_{D+1}$, smaller-cap comparison supplies a safe $R$ of size $C-D$ in the remainder. It admits either endpoint. Since it misses the demanded pools, the designated-point test gives hitting cost at least $r-D$ on each. Suppressing its at most $r/2$ contacts in $Z$ still leaves at least $3r/8$ on **each** row. Hence $(R,R-Z)$ is an option contradicting (2). This also gives an explicit smaller-cap reduction if the price fails and no such $R$ exists. For diagonal columns the test costs at most $2(C+1)$ outside the common obstruction, independent of the number of columns.

## 3. One packing for old and new columns

Take the first $L$ bank sets from Section 4 when $K>0$. Assign each changed column to one acceptable set, placing total weight at most $4b$ on any bank set. At least half of the first $L$ are acceptable for each column. In any order, before placing a column, at most $K/(3b)\le L/3$ sets have load above $3b$, so this is possible. Trim the assigned set only against the two endpoints of the column, giving a core $T_j$ of deficit at most (1), which we ensure is at most $r/4$. Bank sets miss every pool and all endpoints. A changed cell has hitting number at least $r-r/4$ by the designated-point test of RestorationTable. It uses one fixed point per blocker when testing conflicts, still retaining the whole blocker.

For unchanged columns use the selected options, forbidding terminals in $H$. This removes at most $r/16$ from each hitting lower bound, since every discarded record contains such a point of $A_j$. Finally veto all endpoints everywhere. For large $C$, $2m\le r/32$. Every cell now has hitting number at least
$$
                         r/4-r/16-r/32=5r/32.
$$

For any subcollection of $u$ individual units, let $D$ hit all their offers. Sum the required hits over the units, using only points in their respective row pools or allowed terminal sets. Each point of $D$ is counted at most $b$ times in its unique pool, at most $5b$ times through retained terminals, and at most $4b$ times through bank sets by disjointness of the bank. Thus
$$
                     10b|D|\ge (5r/32)u,\qquad |D|\ge16u .
$$
By the [alternating-list lemma](WitnessBundles.md#1-a-finite-disjointness-lemma), a failed packing would have such a hit with $|D|\le10(u-1)$ on some nonempty subcollection. This proves the joint assignment, even when an actual terminal serves elsewhere as a candidate pool point or a bank point. The two types of records have never been packed separately.

## 4. Preparing all prefixes

Take $m=\lfloor\kappa n/C\rfloor$ for small fixed $\kappa$. Use successive frozen maxima $T^1,\ldots,T^m$ in the remaining graph. Each of the first $L$ has size at least $C-d_L$ by smaller-cap comparison after at most $(L-1)C$ deletions. Intrinsic safety in the remainder implies frozen safety. If that size fails, this is an actual smaller-cap reduction. By Ramsey growth choose $\kappa$ sufficiently small for $d_m\le r/8$. The constants in $r$ are fixed first using RestorationTable for half the prescribed candidate density.

For each dyadic prefix $p=2^a\le m$ the total incidence into its sets is at most $p C^2$. Exclude vertices having more than
$$
                    D_0 p (1+a)^2\log C
$$
contacts there. Across all prefixes this excludes at most $O(n/D_0)$ points. Choose $D_0$ large and exclude the bank itself as well. The remaining prescribed region still has at least half its original density. Now apply the online construction of RestorationTable inside it. In particular the pools avoid the bank, although the erasure witnesses may use it.

To guarantee **half of each prefix** acceptable, also impose the same incidence test for the full length $m$, charging one more term with $a=\lceil\log_2 m\rceil$. Use the first tested prefix of size at least $L$, of size at most $2L$. For each edge the sum of both endpoint contact counts across the first $L$ sets is $O(L\log C\,\log^2(2L))$. At least half of these sets cost at most twice that average. These are the acceptable choices. Trimming means deleting the union of the two neighbourhoods inside the set. The resulting polylogarithmic loss is below $r/8$ for large $C$.

## 5. A version without the four-clique-free independence preprint

Write $l=\log C$, $t=\log l$, $g=l/t$. We can take
$$
               r=\Theta(C/t),\qquad m=\Theta(n/(Ct^2)).
$$
The same formulas (1)–(3) hold, in particular total demand $\Theta(n/t^3)$ is possible. For $L>1$ the square-root estimate now uses $(L-1)C=O(tK)$. The bank size is chosen so that $mC<M(\lfloor r/8\rfloor)$ by classical Ramsey growth. Only the induced matching construction needs a replacement proof.

In any fixed positive-density region all but an arbitrarily small fixed fraction of its vertices have $\Omega(C/t)$ disjoint blockers per root. Indeed on a positive-density set of failures retain spokes to the points of each root's maximal disjoint list. These edges cover every original conflict there, contradicting [MixedConflicts, (1)](MixedConflicts.md#1-a-uniform-lower-bound-on-every-conflict-cover) if the constant in the list length is sufficiently small. Here $ng/C=\Theta(C/t)$.

**Finding an edge of low codegree.** In any positive-density set of good vertices there is an edge with at most $K_0 Ct^2/l=o(C/t)$ common neighbours in the entire graph. To prove this, suppose every edge there has more. Put $k=\lfloor g/64\rfloor$. Sample vertices of the whole graph independently at rate $k/(4C)$ and take their neighbourhoods. Discard good vertices lying in more than $k$ sampled neighbourhoods. Expected discards are $o(n)$ by the binomial tail since degrees are at most $C$. For sufficiently large $K_0$ the expected number of uncovered good edges is at most $nC/l^5$, since each edge misses all sampled tips with probability at most $\exp(-kK_0 t^2/(4l))$. Some outcome leaves $N=\Omega(n)$ vertices of membership at most $k$ and $O(nC/l^5)$ uncovered edges, by Markov's inequality.

Run [SharedHistory, Sections 2–3](SharedHistory.md#2-finite-setup) on the remaining vertices with all memberships active, $D=k$ and $s=\lceil l^3\rceil$. Every sampled neighbourhood is safe. The weights have mean one and maximum at most $e(2k(s+1+\lceil4k\log C\rceil))^k\le C^{1/4}$. Covered edges cost expected product sum $O(CNk/s)$, and uncovered edges at most $e$ each by freshness. Sample independently given the weights at probabilities $\rho w_x$, $\rho=l^{3/2}/C$. After deleting one point per surviving edge the expected independent order is at least
$$
                \rho N-O(\rho^2(CNk/s+nC/l^5)).
$$
This is $(1-o(1))\rho N=\Omega(C\sqrt l)>C$, impossible. Thus the low-codegree edge exists. Discard blockers meeting the mate or any shared neighbour and take $r$ remaining blockers per endpoint. Exclude the two closed neighbourhoods and the revealed witness before the next stage as in RestorationTable. The total excluded is at most $3m(C+1)$, preserving the required density. This proves the smaller scales with no use of the preprint.

## 6. Scope

The new cost is charged to the changed columns. The bank was fixed in advance, while the assigned prefix, trims and whole records respond to the actual demands. When an edge changes, the new core supports either endpoint separately, with both choices safe in the original graph. It need not be a full erasure witness, and one replacement need not support endpoints of other columns. The missing comparison is still to extract an order gain when every available actual option concentrates on the common set in (2). [Checks](column_loads.py) exercise the potential, prefix selection and the joint resource bound. The general statements are paper proofs.
