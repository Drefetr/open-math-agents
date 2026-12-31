# Private triangle arrays in erasure maxima

Averaging first appearances controls a conditional sum. Grouping the same random order into short time intervals gives **simultaneous privacy**. Each cell of a large rectangle has its own maximum. Every other maximum in the rectangle retains the tip omitted at that cell. The tips therefore remain first omissions under *every* permutation of the extracted records.

## 1. Statement

Use a $K_4$-free graph of safe rank $C$ and order at least $M(C)=R(3,C+1)-1$ where each edge erasure admits a safe $(C+1)$-set. This includes the [maximum-order extremal choice](DistanceRecovery.md) with both tie-breaks. All conflicts below are original bare edges and triangles. Put $g=\log C/\log\log C$.

Fix a positive candidate fraction for the labels, a fixed positive number of prescribed maximum safe sets, $K>0$, $0<\rho\le1$ and $0<\epsilon<1/2$. Choose common independent labels $I$ as in [RobustTriangles, Section 2](RobustTriangles.md#2-robustness-at-ramsey-order), with exceptional fraction $\rho/2$. For **each** $x\in N(I)$ outside the prescribed maxima choose any incident label $i$ and any erasure witness $W$ for $ix$. Record $S=W-\{x\}$. Both $S$ and $W-\{i\}$ are original maxima.

Fix any prescribed $T$ for which the union $Y$ of all $S-(T\cup I)$ has size $q\le K\sqrt C$. Keep any fraction at least $\rho$ of the records. Exclude any $Q\subseteq T$ and any set $F$ of unordered pairs with $|Q|+|F|\le\beta C$ for a sufficiently small fixed $\beta>0$. For sufficiently large $C$ there are a retained maximum $S_*$, rows $R\subseteq Y\cap S_*$ and columns $J$ entirely in $Y-S_*$ or entirely in $T-S_*$ with

$$
             |R|=\Omega_\epsilon(g),\qquad |J|\ge C^{1/2-\epsilon}.
$$

Constants can depend on the fixed sampling parameters. Each cell $(y,w)$ has a triangle $ywt_{yw}$ with $t_{yw}\in (T\cap S_*)-Q$ and $\{y,w\}\notin F$. The tips are distinct. Writing $D_0$ for their set, there are pairwise distinct retained maxima $S_{yw}$ satisfying

$$
 S_{yw}\cap(R\cup J)=\{y,w\},\qquad
 D_0-S_{yw}=\{t_{yw}\}. \tag{1}
$$

Moreover **each** of these maxima, including $S_*$, has $\Omega(g)$ additional vertex-disjoint triangles of the same type, respecting the exclusions. Each has its opposite pair present and its tip in $T$ absent there. In every other displayed maximum its tip is present and its pair is not jointly present. Disjointness of whole triangles is within a record. Tips are globally distinct. In particular any two displayed maxima differ on $\Omega(g)$ points of $T$ in each direction.

## 2. A finite grouping lemma

Give $m$ records independent uniform times in $(0,1]$. For $r>1$ group them in intervals $(r^{-i-1},r^{-i}]$, $i\ge0$, of sizes $m_i$ in records. Call a point spoiled if its two earliest omissions are in the same group. Points omitted at most once are never spoiled.

Conditional on the second omission time $v$ of a point omitted at least twice, its first time is uniform on $(0,v)$. Sharing a group requires the first time to exceed $v/r$. Hence among $C$ points the expected spoiled count is at most $(1-1/r)C$. Also

$$
 \mathbb E\sum_i r^{i/2}m_i
 =m(1-r^{-1})/(1-r^{-1/2})\le 2m.
$$

By Markov and a union bound some order has at most $4(1-1/r)C$ spoiled points and $m_i\le8m r^{-i/2}$ for every $i$. Every unspoiled first omission is unique in its group. This works even if the triangles charged to first omissions are chosen **after** seeing the times.

## 3. Applying the lemma

Use the [short sublist argument](PersistentOmissions.md#short-sublist-with-a-linear-bill) on the retained fraction, with the [link splitting threshold](LinkSplitting.md#5-exchanges-and-exclusions). To recall the dependencies, for a sufficiently small fixed label sampling constant $\theta$ the retained endpoints number at least $\rho A\theta n/3$. Use exceptional allowance $\rho A\theta n/12$ in link splitting. Its common deletion tolerance $\xi$ can be taken proportional to $\rho\theta$, allowing the label choice to ensure shared incidence $H\le\xi C/12$ on every prescribed maximum. While the union of omissions has size below $\xi C$, some retained endpoint has $\Omega(g)$ disjoint blockers on the remaining base. Its record must omit one point of each since the opposite maximum contains that endpoint and $S\cap T$. This yields a fixed sublist of $m=O(C/g)$ records with omission union $D$ of size at least $\xi C$.

For **every** ordering of this sublist, the [two restoration packings](PersistentOmissions.md#simultaneous-charges) give

$$
 |D|\le4(|I|+q)+3H+3e_G(I,Y)+9P_1+3P_2 .
$$

Here each pass counts triangles at first omissions $t$ with opposite pairs in the current record of types $Y,Y$ or $Y,T$. Each step packs vertex-disjoint triangles. In a pass all tips are distinct and all pairs are distinct since each pair is together for the first time. The label size is $O(C/\log C)$ and $e_G(I,Y)\le q\lceil\log C\rceil$. Exclusions cost at most $12\beta C$ on the right by [RobustTriangles, Section 1](RobustTriangles.md#1-the-finite-estimate). Taking $\beta\le\xi/48$, some pass and one type therefore supply at least $cC$ unexcluded triangles for a fixed $c>0$.

Apply Section 2 with $r=1+c/16$, then choose that pass and type. Discarding spoiled tips loses at most $cC/4$. In each group, every remaining charged pair occurs together in exactly its charging record, since every other record there contains its tip and is safe. In the graph of charged pairs of that group, each record thus induces precisely its own matching. This assertion concerns the charged pairs only.

## 4. Extracting a rectangle

Some group $i$ has $E\ge cC/(4z^2)$ remaining charges, where $z=i+1$, since $\sum_{z\ge1}z^{-2}<2$. We have $z=O(\log C)$ by the bound on $m_i$. Orient the pairs from $Y$, arbitrarily for type $Y,Y$. Form the simple bipartite incidence graph of records and oriented rows, one edge per charge. Iteratively remove records of current degree below $E/(4m_i)$ and rows below $E/(4q)$. At most $E/2$ edges are lost. Remaining degrees on the two sides respectively are at least

$$
      \Omega(g r^{i/2}/z^2),\qquad \Omega(\sqrt C/z^2).
$$

Take any surviving record $S_*$ and its $a$ surviving rows. At each such row discard its one charge in $S_*$. All its other columns are absent from $S_*$ by pair privacy. They are distinct at that row. The common column universe has size at most $2q$ since $|T-S_*|\le2q$ by the [two private blockers](OppositeEndpoints.md) per entering label.

Thus there are at least $b\sqrt C/z^2$ columns each incident to at least $ba/z^2$ of these rows for some fixed $b>0$. Indeed the total incidence is at least a constant times $a\sqrt C/z^2$ and the columns below the threshold contribute at most $2Kba\sqrt C/z^2$. Since $\inf_{i\ge0} r^{i/2}/(i+1)^4>0$, we can take $\ell=\lfloor\lambda g\rfloor\le ba/(2z^2)$ for sufficiently small fixed $\lambda>0$. Averaging over $\ell$-subsets of the rows gives common columns numbering at least

$$
       (b\sqrt C/z^2)\left(b/(2z^2)\right)^\ell .
$$

As $\log z\le\log\log C+O(1)$, choosing $\lambda$ sufficiently small in terms of $\epsilon$ proves the asserted sizes. Alternatively $\ell=\Theta(g/\log\log C)$ gives $\sqrt C\exp(-O(g))$ columns.

Each cell's tip belongs to $S_*$ by group privacy. A record charging a cell cannot contain a second rectangle row, since that row with the same column is charged in another record by the matching property. The same holds for a second column. This proves (1) and injectivity of the cell records. Removing the single cell charge from each such record leaves the claimed additional packings by the record degree bound. No cell charge belongs to $S_*$.

This strengthens first-appearance timing to mutual exclusion across the displayed maxima. The proof does not require the restoration procedure to reproduce the same packings after reordering. It remains open whether these arrays can coexist with Ramsey order in the sparse-extra case. This is a paper argument using the independence input in [LinkSplitting](LinkSplitting.md). [Finite checks](private_arrays.py) test the grouping probabilities and extraction.
