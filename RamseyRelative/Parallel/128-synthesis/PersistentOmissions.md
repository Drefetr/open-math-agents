# Persistent omissions and simultaneous triangle contacts

Two refinements of [OppositeEndpoints](OppositeEndpoints.md) use the same actual list of erasure witnesses. First, the cost persists under every weighting, and a large subset of extras has high average cost in **every** witness meeting it. Second, using one witness per neighbour of the chosen labels forces a rectangular array of actual triangles at the square-root scale. Its tips are distinct and present together in one witness maximum. No hypotheses about independent choices of maxima are used.

## 1. The weighted bound

Use the finite notation of [the two-pass inequality](OppositeEndpoints.md#1-a-finite-inequality-for-any-list). In particular $T$ is a prescribed maximum of size $C$, $S=W-\{x\}$ ranges over the given list, $Y$ consists of all extra entrants, $q=|Y|$, $U$ consists of the labels appearing, $a=q+|U|$, and $D=\bigcup_S(T-S)$. Put
$$
 L=\max\{0,(|D|-2a-H-e_G(U,Y))/2\}.
$$
For **every ordering**, one of the two passes matches at least $L$ distinct opposite pairs of types $Y,T$ and $Y,Y$ to distinct first-omitted tips in $T$. Indeed add the two separate bills before upper bounding either by the number of available pairs. The pass and matching may depend on the ordering. In the label-free version counting all entrants as extras, one pass suffices with $L=\max(0,|D|-q)$.

Give the list arbitrary positive weights and draw $S$ proportionally to them. Then
$$
 L\le e(G[Y])+\sum_{y\in Y}\sum_{w\in T\cap N(y)}
                       \Pr(w\notin S\mid y\in S). \tag{1}
$$
Order the records by independent exponential clocks of their respective rates. Among the records containing $y$, the chance that a given one comes first is its rate divided by their total rate, by integrating its density against the survival probabilities of the others. Thus (1) follows by averaging the first-appearance bill. Equal weights recover the uniform-list formula, with repetitions counted. In particular the base-only sum is $\Omega(C)$ if $L=\Omega(C)$ and $e(G[Y])=o(C)$. Small $q=O(\sqrt C)$ alone does not make that edge term negligible.

There is a sharper bound on the edge term. Count only pairs occurring together in the list and having a common tip in $T$. For a pair $y,w\in Y$ let $u,v,z$ be the masses of records containing only $y$, only $w$, or both, respectively, where $z>0$. Replace its unit contribution by
$$
                  1-\frac z{u+z}-\frac z{v+z}+\frac z{u+v+z}. \tag{2}
$$
A charge needs both endpoints to have appeared separately before their first joint occurrence. Formula (2) is exactly that probability by inclusion-exclusion. For base pairs in (1) one can also omit pairs never occurring together or lacking a common base tip.

## 2. An order-independent subset of extras

For each occurrence $y\in S\cap Y$, make a bipartite graph with left side $(T\cup Y)-S$ and right side $T\cap S$. Join $w$ to $t$ if $ywt$ is an original triangle and some record contains $y,w$ together. Let $b_y(S)$ be its matching number. If the two-blocker hypothesis of [OppositeEndpoints](OppositeEndpoints.md) holds, then $b_y(S)\le q+|T-S|\le3q$.

For any ordering, orient each matched opposite pair from section 1 out of an extra $y$ (choose either for two extras). At the first record $S_y$ containing $y$, the other endpoint was absent and the tip was present, since the charge occurs strictly later at the tip's first omission. For each $y$ these are distinct other endpoints and distinct tips. Hence
$$
 L\le\sum_y b_y(S_y),\qquad
 L\le\sum_y \mathbb E[b_y(S)\mid y\in S]. \tag{3}
$$
The second inequality holds for every positive weighting. A single absent point cannot be counted repeatedly at the same extra.

Suppose $L>0$. Start with $B=Y$. Whenever a record meeting $B$ has
$$
            \sum_{y\in S\cap B} b_y(S)<\frac{L}{2q}|S\cap B|,
$$
append that record to a prefix and remove $S\cap B$ from $B$. At termination append all remaining records arbitrarily. The prefix contributed at most $L/2$ to the first sum in (3). Thus $|B|\ge L/(2\max b_y(S))$, in particular at least $L/(6q)$ under the two-blocker hypothesis. **Every record meeting the surviving set** has average cost there at least $L/(2q)$. This is an average within that record, not a pointwise assertion for every occurrence.

At the square-root scale of [OppositeEndpoints](OppositeEndpoints.md), $L=\Omega(C)$ and $q=O(\sqrt C)$, so $|B|=\Omega(q)$ and the guaranteed average is $\Omega(q)$. If $e(G[Y])=o(C)$, the same argument can use base points only on the left, with $L$ reduced by $e(G[Y])$.

## 3. A simultaneous rectangle in one maximum

Use the graph hypotheses and fixed prescribed maxima of [OppositeEndpoints](OppositeEndpoints.md). Choose the labels there, with the small sampling constant specified below. Now take one arbitrary incident label and one actual erasure witness for **each** point of $N(I)$ outside the prescribed maxima. This larger list is important. Fix a prescribed $T$ and suppose $q\le K\sqrt C$ for a fixed $K$.

There is an ordering of a sublist, one record $S_*$ in it, rows $R\subseteq Y\cap S_*$ and columns $J$ entirely in $Y-S_*$ or entirely in $T-S_*$ with
$$
 |R|=\Omega(\log\log C),\qquad |J|\ge \sqrt C/(\log C)^{O(1)}.
$$
For every $y\in R,w\in J$ there is a triangle $ywt_{yw}$ with **all** $t_{yw}$ distinct in $T\cap S_*$. Each cell has a later record containing $y,w$ together for the first time and omitting $t_{yw}$ for the first time. Cells in one row or one column have distinct such times.

### Short sublist with a linear bill

Recall the label selection with sampling parameter $\theta$. It leaves at least $A\theta n/3$ opposite endpoints outside the prescribed maxima. In [the point-sampling estimate](PatternSampling.md#2-a-bare-or-triangle-alternative-in-one-prescribed-maximum) take $\eta=A\theta/6$. Its permitted common deletion fraction $\xi$ can be taken at least $c_2\theta$ with $c_2>0$ depending only on $A$ and the absolute inputs. Indeed that proof requires $c_0 r\eta n\log C/C>3C$, so by Ramsey order one may use $r=\lceil c_3/\eta\rceil$ for a sufficiently large absolute constant and $\xi=1/(2r)$. Fix $\xi=c_2\theta$ small enough. In the label selection require $\sum_T H\le\xi C/4$ instead of the earlier tolerance. Its failure probability is at most $4h\theta^2/\xi$, small enough for the same argument by choosing $\theta$ sufficiently small.

Start with no omissions. While the union $D'$ of omissions so far has size below $\xi C$, apply point sampling to $T-D'$. Some opposite endpoint $x$ requires at least $k=\Omega(\log\log C)$ further deletions to enter. Indeed fewer than $\eta n$ outsiders have even one deletion pattern of size below $k$, taking $k$ below both thresholds there. The corresponding record $S$ must omit at least $k$ new points, because the opposite maximum contains $x$ and $S\cap T$. Append this record. It cannot already have been used. Stop upon reaching $\xi C$. There are at most $C/k$ steps, and the final union has size at least $\xi C$. The order may depend on $T$.

### Simultaneous charges

In each pass at each step replace the point-to-pair matching by any maximal **vertex-disjoint triangle packing** among the restoration conflicts. Removing the vertices of packed triangles destroys all such conflicts. Thus the restored count is at most the first-time entrant count plus three times the packing size. Across steps within each pass tips remain distinct and opposite pairs remain distinct. Writing $P_j$ for the number of packed triangles of types $Y,Y$ or $Y,T$ in pass $j$, the private pass gives
$$
 \sum_i|N(i)\cap K_i|\le H+a+3P_1.
$$
The full pass gives $|D'|\le a+3(P_2+e_G(U,Y)+\sum_i|N(i)\cap K_i|)$. Thus the direct combined bound is
$$
          |D'|\le4a+3H+9P_1+3P_2+3e_G(U,Y).
$$
Here all counts may be taken on the sublist. Since $a=o(C)$ and $e_G(U,Y)\le q\lceil\log C\rceil=o(C)$, one pass has $\Omega(C)$ packed triangles of the indicated types. Keep the more frequent type and orient each pair from an extra. There are at most $3q$ outgoing pairs per extra by the first-appearance argument, and only one per extra per step.

### From time order to a common set of columns

Some fixed $\delta>0$ leaves $\Omega(C)$ oriented pairs after discarding rows of outdegree below $\delta q$, since $q^2\le K^2 C$. Keep just the first half of each remaining row's pairs in time order, rounding down. Some step has $\Omega(k)$ kept pairs because there are at most $C/k$ steps. Use its maximum as $S_*$ and take $m=\Theta(\log\log C)$ of their distinct rows. Each has at least $\delta q/2$ later pairs. For each later pair its tip is still present at $S_*$ and the column is missing, since its row is present. The available column universe has size at most $3q$.

Consequently $\Omega(q)$ columns each meet at least $\delta m/12$ rows among these later pairs, by counting incidences. For $\ell=\lfloor\delta m/24\rfloor$ some $\ell$ rows have at least $\Omega(q)(\delta/24)^\ell$ common columns, by averaging over $\ell$-subsets. This proves the claimed sizes since $q=\Omega(\sqrt C)$ by the packing bill. All distinctness assertions follow from the chosen pass and vertex-disjointness within a step.

One can even split $R$ into two nearly equal parts $R_1,R_2$ so that, after thinning the columns, every recorded activation of a cell in $R_1$ excludes **all** of $R_2$. For each column take the first half of its rows in activation order. Retain the most frequent such subset as $R_1$ and just its columns, losing a factor at most $2^{|R|}$, still polylogarithmic. The column cannot occur with a later row before their first joint occurrence.

For any original maximum $S'$ we therefore have
$$
        |S_*-S'|\ge |R-S'|+|R\cap S'|\,|J\cap S'|.
$$
Each retained row and entering column costs its own tip. This does not imply that a later maximum must take many columns together. The existence of the square-root obstruction at Ramsey order remains open.

[Finite checks](persistent_omissions.py) exercise weighted orders, the subset argument and the time-ordered array extraction. These are paper proofs.
