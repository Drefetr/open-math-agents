# Obtaining simultaneous prices by growing a prescribed seed

[SharedTipDeletion](SharedTipDeletion.md) required a price on every safe selection. One can generate it from an arbitrary safe seed, even starting where **every vertex belongs to a maximum**. There is a cost. The seed may have to grow before the price holds. At maximum order we can force this growth whenever the proposed clearing and recovery would pay. The added sets have an exact conditional deficit increment for unit requests.

## 1. A finite procedure with arbitrary changes of the requests

In a four-clique-free graph $G$ of safe rank $C$, forbid bare edges and triangles with their original supports. For originally safe $Y$ let
$$
 \delta(Y)=C-\max_{S\supseteq Y}|S|,\qquad D(Y)=|Y|+\delta(Y)
$$
using original safe selections. Start with any such $Y$, including the empty set. Choose $K$ outside $Y$ hitting every original forbidden clique meeting $Y$ at a point outside it. Extra deletions are allowed. Write $U=V(G)-(Y\cup K)$ and $r=C-D(Y)$. Every intrinsically safe subset of $G[U]$ can accompany $Y$ in $G$.

Choose labels $A\subseteq U$, positive integer requests $h_i$ and a graph $Q$ on $A$. Put $h(B)=\sum_{i\in B}h_i$. The following two installations suffice.

* With $Q$ empty use arbitrary labels and ordinary extra twins, keeping complete adjacency along old edges.
* With $Q$ bipartite use independent labels in $G[U]$. Use the prefix and suffix installation of [SharedTipDeletion §3](SharedTipDeletion.md) on $G[U]$. Include any preliminary deletion in $K$. Explicitly, copy $j$ of label $i$ drops the first $j$ slots of a common list on the left or last $j$ on the right. Join opposite copies of $i,i'$ along $Q$ when $j/h_i+j'/h_{i'}>1$. The dropped slots must then cover every common neighbour in $U$. Lists may differ between components.

**Growth rule.** Seek a nonempty $Q$-independent $B\subseteq A$ with $Y\cup B$ safe and
$$
                  \delta(Y\cup B)-\delta(Y)<h(B).                 \tag{1}
$$
If one exists take any inclusion-minimal such $B$, replace $Y$ by $Y\cup B$ and repeat. All of $K,A,h,Q$ and the lists can be chosen anew. Even a previously paid point may be used again. If none exists, the installation gives a four-clique-free graph of order
$$
                     |G|-|Y|-|K|+h(A)
$$
and safe rank at most $r$. The process terminates since the seed strictly grows.

**Proof.** At termination each intrinsically safe $T$ in $G[U]$ satisfies
$$
 r-|T|\ \ge\ \max\{h(B):B\subseteq T\cap A,\ B\text{ independent in }Q\}.  \tag{2}
$$
Indeed $Y\cup T$ is safe, so $r-|T|\ge\delta(Y\cup B)-\delta(Y)$, and (1) failed. This is exactly the required simultaneous price. For ordinary copies project to the original labels. For the second installation any excess restores all occupied labels into one intrinsic $T$ at deficit strictly below the sum of their highest selected indices. Dividing these indices by their respective requests gives fractions summing to at most one on every edge of $Q$. Threshold rounding on the two shores contradicts (2), as in the linked proof.

One may instead **test the output first**. An actual excess decodes to a violating $B$ by the same argument, using a threshold attaining at least the sum of the indices. Minimize inside that $B$ by the original conditional test. An excess is sufficient to continue. If the output already has rank at most $r$, one can use it directly.

## 2. How much growth is forced at Ramsey order?

Take one maximum-order graph at a least failure, $n=L(C)>M(C)$. Write $P_0=0$ and $P_d=n-M(C-d)$ for $1\le d\le C$. Whenever
$$
                   |Y|+|K|< P_{D(Y)}+h(A),                        \tag{3}
$$
the output must have an excess, hence (1) is forced. This uses maximum order for $D=0$ and the smaller-cap comparison otherwise. The exact price at each step uses only the current clearing. Costs from alternative earlier clearings are never added.

Minimality gives, for $e=\delta(Y\cup B)-\delta(Y)$,
$$
               h(B)-\min_{i\in B}h_i\le e\le h(B)-1.             \tag{4}
$$
Indeed remove a least-weight label from $B$ and apply failure of (1) to that subset, then use monotonicity. The empty subset also satisfies the weak reverse inequality. Thus for unit weights and $m$ successive funded tests with batches $B_j$ we have
$$
 \delta(Y_m)=\delta(Y_0)+\sum_j(|B_j|-1),\qquad
 D(Y_m)=D(Y_0)+2\sum_j|B_j|-m\le C.                               \tag{5}
$$
There is one actual selection of size $C-\delta(Y_m)$ containing the entire enlarged seed. No claim of simultaneous conditional optimality at earlier stages is needed. In particular, with unit requests, if all candidates at each test individually raise the current deficit then each batch costs at least three units of $D$. This needs only positive individual increments, regardless of the total deletion cost.

**A fixed menu bound.** Fix an initial $Y_0$, a domain $A_0$ outside it, a bipartite $Q$ on that domain, and unit weights. At each stage restrict the labels to a subset of $A_0$ outside the accumulated seed and its $Q$-neighbours, using the induced $Q$. Let
$$
 f=\max_B (|B|-\delta(Y_0\cup B)+\delta(Y_0)),
$$
over $Q$-independent subsets of $A_0$ safe with $Y_0$, including the empty set. Each funded step increases the displayed objective on the accumulated additions by exactly one, by (5). Hence after at most $f$ such steps the next legal test must fail (3). This gives a sufficient reduction criterion on a trial input with the corresponding order target. It suffices to fund one legal test at every reachable state through that depth. One can instead choose the initial seed extension maximizing the displayed objective in a single step. Growth permits much smaller, prescribed first choices and changing the later menus.

## 3. An opening with no initial deficits

Let $h\ge2$, $m\ge2$. Take $m$ disjoint blocks. In each put two independent labels $x_i,y_i$, $h+1$ common independent neighbours and one private leaf at $x_i$. Add $h$ independent vertices in that block adjacent to all $h+2$ of these neighbours (including the private leaf, which now has additional contacts). The two labels have no edges to these added vertices. Finally add a hub $v$ adjacent to all $hm$ added vertices and one new leaf $u$ adjacent just to $v$. There are no further edges.

This bipartite input has rank $C=m(h+2)+1$. Each block has a matching covering the two labels and the $h$ added vertices, and $uv$ covers the remaining two points. Both shores are maxima. Every vertex occurs in a maximum, so positive ordinary copying fails everywhere.

At the empty seed one can take $v$ as a singleton improving batch with unit request. At $Y=\{v\}$ take $K=N(v)$, of size $hm+1$. The surviving blocks have only the two labels and their old $h+2$ contacts. Relative to taking all contacts, requiring $x_i$ alone, $y_i$ alone or both costs respectively $h+1,h,h$ places in the block. Through $v$ no added vertex or $u$ is allowed, so the minimum cost of requiring **at least** any nonempty subset of the two labels is $h$ (one may always take both). These costs add across blocks.

Use $Q$ the matching of the pairs and requests $h$ at every label. No further batch exists. Use the $h+1$ common points in each block as its list. We obtain cap $C-1$ and order
$$
                  |G|-(hm+2)+2hm=|G|+hm-2.
$$
Ordinary copies on the same remainder at cap $C-1$ recover at most $hm$: the all-contact maximum forbids copying contacts and the all-label selection has deficit $hm$. Thus the seed alone and unjoined recovery both miss the simultaneous gain. The example is below Ramsey order. The choice of the singleton was deliberate, and the result does not assert that all choices succeed.

[Checks](extension_batches.py) test conditional growth, projection and the control. The open question is whether a first failure permits choices keeping (3) funded until growth becomes impossible. The terminal simultaneous price alone does not pay the clearing.
