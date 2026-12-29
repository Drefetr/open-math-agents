# The original projection test at a smaller budget

This note checks the separate route in [Eight §§2,5,7](../48-synthesis/Eight.md). The two families in the [main theorem](README.md) use a different test.

## 1. The weakened inequality suffices

Let $J$ be triangle-free of diameter two, regular of degree $r=\alpha(J)$, with $1\le h<r$. Fix $S=N(0)$ and use the independent $r$-sets $\mathcal A$ avoiding 0, $\mathcal B$ through 0, and $\mathcal P\subseteq\mathcal A$ meeting $S$ once. Write $E(X)=E(J[X])$, $e(X)=|E(X)|$, $x=X\setminus S$. Call $X$ eligible if $e(X)\le h$ and $X$ hits $\mathcal A$. Assume the following.

1. $|x|\le e(X)$ for each eligible $X$.
2. For any eligible $X,Y$ with $|E(X)\cup E(Y)|\le h$ some member of $\mathcal B$ misses both. Include $X=Y$.
3. For every eligible $X$ and every $D$ containing $x$ with $|D|\le h$, let $L(D)$ consist of the indices $i\in S$ for which all members of $\mathcal P$ through $i$ meet $D$. Require
$$
 c(D,X)+r-|L(D)|>h,\qquad
 c(D,X)=e(X)+|D|-|x|+
 \sum_{j\in D\setminus(S\cup x)}|N(j)\cap(S\setminus D)|.
$$

Then the construction in Eight with **all $r$ layers** gives price in $[h+1,r]$ and retains the unedited adjacent pair at the upper witness. Use [Core](Core.md) with $h$ senders per rim requirement, $h$ markers per core point in $W$, the same $Y_i$ for each $i\in S$, and no cycles. At class 0 use $m-|W|-1$, at $S$ use $m-k$, elsewhere $m$. Use the complete joins and prescribed covers of Eight. If $D_0$ counts all points off classes, repeat every tuple at least $D_0+2r+10$ times and take $m>D_0+2r+10$ large enough for all repetitions. The maximum-support count in README §3 now uses $C=rm$. Each $\mathcal A$ support meets $S$ by maximality. The same pair and walk apply. Nonedges used between classes, from classes to represented layers, across layers and at $W$ have $h$ common neighbours by diameter two, tuple repetition, and the markers as in Eight. Opposite rims are protected by the senders.

Take any triangle-free final old graph of cap at most $C$ at distance at most $h$. As in README §4 let $D_1$ record layer-internal or layer-to-$M$ toggles, and $Z$ record class-to-$M$ insertions. In particular $Z$ avoids $S$. Put $D=x\cup D_1\cup Z$. Suppose every edge of $E(X)$ already costs a distinct class-to-class or class-to-layer erasure with that index pair. Then
$$
 |D|\le |x|+|D_1|+|Z|\le e(X)+|D_1|+|Z|\le h.
$$
There are at least $c(D,X)$ edits **off** $W$ and excluding edits internal to $M$. The erasures already charged and the damage outside $x$ give the first three terms. For every $j\in D\setminus(S\cup x)$ choose an inserted edge $uv$ with $u\in U_j$ and $v\in M$. Such $j$ necessarily belongs to $Z$. For each $i\in N(j)\cap(S\setminus D)$ the cover prescribed to $u$ contains a neighbour of $v$ whose incidence to $v$ survives since $i\notin D_1$. Final triangle-freeness forces the erasure from $u$ to that neighbour. These erasures are distinct for different ordered $(j,i)$, even if the core endpoint repeats. They are outside the earlier erasures since $j\notin X$, and are neither type of recorded damage. We charge only one insertion per new damaged index and need no erasure for layers already counted as damaged.

**Present rim test.** Use $X=S$, which is eligible before any row argument. There are no index edges to charge and $x$ is empty. Erasing a present rim would leave $c(D,S)\le h-1$, so condition 3 yields $|L(D)|<r$. Take a single-layer support disjoint from $D$. Its full classes with the link witness from Core §2 give an independent $(C+1)$-set. Of the $h$ possible centres at most $h-1$ can have an inserted leg, and all other required pairs are secured by protection or avoidance. This proves the rim hypothesis separately.

For a candidate row use the identical enlargement $R\subseteq X$ of README §5, with $V_i=Y_i$. The missed-cover argument gives eligibility and the union of the index edge sets of any number of rows has at most $h$ edges. For $i\in S\setminus R$ one must have $i\in L(D)$. Otherwise a single-layer support there avoiding $D$ misses $R$, and the intact disjoint response gives a missed top. Hence $|R\cap S|\ge r-|L(D)|$. A row touching $W$ would pay at least this many further erasures, contradicting condition 3. Now condition 2 supplies the joint missed near for every pair, and README §1 applies.

For the upper choose fresh representatives at $\{0\}\cup S$, erase exactly the $r$ star edges and give them to an isolated third site. If both ends of an erasure occur, the class indices after putting the representatives aside can be augmented by 0. Thus at most $(r-1)m+D_0+(r+1)+2<C$ points occur. Otherwise each selected site costs a different omission on $\mathcal A$, and on $\mathcal B$ the unit of slack and the omission at 0 suffice. This proves the relaxed transfer, even when $h$ is much smaller than $r-1$.

## 2. Why changing only multiplicities cannot work

More generally suppose a fixed finite triangle-free quotient has positive integer index weights $\lambda_j$ and maximum independent weight $R$. Consider class constructions with independent classes, complete joins exactly on quotient edges, class sizes $m\lambda_j-O(1)$, fixed off-class order, and cap $mR$. Suppose every original side-independent selection of size at least $mR-2$ uses a maximum support. Assume a partition of these supports into types $\mathcal A,\mathcal B$ with bounds $mR-b$ and $mR-1-b$ respectively, where $b$ counts class omissions. Assume there is an independent index hit $S$ of $\mathcal A$.

For **any** two index hits $X,Y$ of $\mathcal A$ whose union hits $\mathcal B$, take disjoint fresh representatives on $X,Y$ as leaves of a three-site path and a disjoint set on $S$ as centre. Erase only the internal edges of the two leaf rows. The cost is $e(X)+e(Y)$ and the result is triangle-free. For an old part originally independent, each selected site forces a distinct omission on $\mathcal A$. On $\mathcal B$ the unit of slack handles one site and both leaves together force an omission. For an old part containing both endpoints of an erasure, put aside all representatives. The remaining indices are independent and can be augmented by one of those endpoints' indices, since its own class is excluded by the other endpoint. Their weight is at most $R-1$ and the bounded number put aside is harmless for large $m$.

In particular take $X=S$ and $Y=N[v]$ at a minimum-degree index. Maximality gives all required hits and triangle-freeness gives cost $\deg(v)$. The bound is independent of the positive weights when $m$ is sufficiently large for the chosen construction. Independent twins with identical quotient neighbours can be grouped for this argument since positivity forces a support using one to use all. Thus mere multiplicity changes in this class cannot give unbounded price. This is a sufficient upper attack. The lower proof in the main theorem allows even shared representatives and completely different site graphs.
