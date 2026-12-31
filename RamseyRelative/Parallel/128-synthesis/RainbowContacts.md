# Disjoint blocking contacts for every safe pool

**Result.** In a minimum-marked first failure, every originally safe pool admits a simultaneous assignment of disjoint exterior blocking contacts, one per point. A common veto and a private veto per point may forbid even a supporting tip. For independent pools the resulting forbidden cliques are vertex-disjoint. With a small loss in coverage one may also make the supporting tips disjoint, keep the entire pool out of the witnessing selections and repeat the construction in layers.

The distinction from [quadratic witnesses](QuadraticWitnesses.md) is the quantifier on the selection. We pack actual contacts across selections. We do not assume that all these contacts are selected together.

## 1. Paying for every subpool

Use [one first failure](StructuralGuide.md) at cap $C$, order $M(C)+1$, where $M(c)=R(3,c+1)-1$. Put $\Delta_a=M(C)-M(C-a)$. We use the [inherited comparison through twelve and merge](../111-synthesis/Bridge.md#2-global-constructions-and-reusable-outputs), in particular $C\ge13$, $M(13)\ge66$ and
$$
                 M(x+y)\ge M(x)+M(y)+x+1
                  \quad(1\le x\le y,\ y\ge3).
$$
Then for **every** $1\le a\le C$,
$$
                       \Delta_a\ge5a-2.                         \tag{1}
$$
Indeed $M(j)\ge4j-3$ for $j\ge1$ by an edge, pentagon and eight-cycle with opposite chords, then the merge with one. For $j\ge8$ merging four with $j-4$ gives $M(j)\ge4j-1$. Write $b=C-a$. If $b\ge8$, build from rank $b$ by increments of $b$ and one possible final increment $r<b$. Each full increment gains at least $5b$ and a positive remainder gains at least $5r-2$.

For $0\le b\le7$ use $M(b)\le b(b+3)/2\le5b$ by deleting a vertex and its independent neighbourhood from an extremizer. Also $M(C)\ge5C-1$. Indeed start at thirteen, use further increments of thirteen gaining at least $66+14$, and handle a last positive remainder as before. This proves (1) without monotonicity of individual jumps.

## 2. A full assignment with vetoes

Let $P$ be any nonempty safe set of size $p$. A contact for $i\in P$ is an original bare pair or triangle $e$ containing $i$. Its exterior part $e-P$ has size one or two. Give each $i$ an arbitrary veto set $F_i$ outside $P$. Fix $1\le d\le p$. Suppose for every nonempty $A\subseteq P$, writing $a=|A|$,
$$
           a+\left|\bigcup_{i\in A}F_i\right|+3(a-1)
                          \le\Delta_{\min(a,d)}.                 \tag{2}
$$

Then choose a contact $e_i$ for every $i$ with pairwise disjoint exterior parts. Each has a certificate consisting of some $A_i\subseteq P$ containing $i$ and an intrinsically safe selection $T_i$ in $G-(A_i\cup F_i)$ with
$$
           |T_i|\ge C-\min(|A_i|,d)+1,\qquad e_i\subseteq A_i\cup T_i.
$$
In particular, when both exterior points of a triangle occur, their edge has an actual tip outside $T_i\cup A_i\cup F_i$. When $P$ is independent the cliques themselves are disjoint and $e_i-\{i\}\subseteq T_i$.

**Proof.** Form a bipartite hypergraph with left side $P$ and right side $V(G)-P$. Give $i$ all right sets $e-P$ having the stated certificate. If a right cover $Y$ for the lists of $A$ costs at most $3(a-1)$, physically delete $A$, all its vetoes and $Y$. By (2) and smaller-cap comparison there is an intrinsic selection $T$ of size $C-\min(a,d)+1$. It stays safe when vertices are restored. Since $|A|+|T|>C$, some original forbidden clique lies in their union. It meets $A$ by safety of $T$ and has an exterior point by safety of $P$. At any $i$ in its intersection with $A$ this gives a certified contact missing $Y$, a contradiction.

Apply [Haxell's theorem, stated as Theorem 1.1 in Annamalai](https://arxiv.org/pdf/1509.07007#page=2) with uniformity three. A singleton right set can be padded with its own fresh point, since every cover using that point can instead use the singleton. This preserves cover numbers on all subfamilies and disjointness. The resulting matching covers the left side.

**Unconditional choice.** Take one common veto and one private veto per point, either optional. The bill in (2) is at most $5a-2$. Hence one can take
$$
                 d=\min\{j\ge1:\Delta_j\ge5p-2\}
$$
by (1) and strict growth of $M$. In fact if there are no vetoes one can ask for a second disjoint contact at any one prescribed label, with $d$ as just chosen **provided** $\Delta_d\ge4p$. For the duplicate the worst bill is $a+3a=4a$. For $a\ge2$ use (1), and for $a=1$ use the merge with one, giving $\Delta_1\ge4$. Apply the same matching theorem to the copied list.

More generally multiplicities $m_i\ge1$ work with $3(\sum_{i\in A}m_i-1)$ in place of $3(a-1)$ in (2). Test a set of copies on the underlying distinct labels, deleting each label only once.

## 3. Reserving all tips

Suppose now $P$ is independent. Let $Y$ be an arbitrary initial exterior deletion. Choose any $1\le d\le p$ and any positive integer $q$ with
$$
                p+|Y|+3\big(q(p-d+1)-1\big)\le\Delta_d.         \tag{3}
$$
One can make $q$ rounds, in each using $p-d+1$ distinct labels of $P$. All the exterior parts **and one supporting tip per triangular contact** are pairwise disjoint across all rounds, outside $P\cup Y$. The choice of labels may change. Each individual contact lies, apart from its label, in an intrinsic $(C-d+1)$-selection after removing the whole pool, $Y$ and every earlier reservation. Its tip remains in that graph and is outside this selection.

Indeed at each step delete these points. The order gives a fresh selection $T$ as above. With at least $d$ unused labels in the current round, their union with $T$ exceeds the cap. A conflict uses exactly one unused label. For a bare pair reserve the other end. For a triangle reserve the two selected ends and one surviving tip of their edge. At most three points are spent. Inequality (3) pays even for the last step.

In particular these are rooted copies of a bare edge or a diamond, disjoint also at their roots within each round. In a diamond the two tips are nonadjacent by four-clique exclusion. For any desired set of $d$ labels at least one is used in every round.

### Reducing the number of selections

Under (3) there is a second guarantee. Allow tips to be shared within each batch while keeping different batches completely disjoint on all exterior resources. Each round can then use at most
$$
                  1+\lfloor\log_{3/2}(p-d+1)\rfloor
$$
intrinsic selections. Every batch of contacts occurs in one selection, including its selected ends but excluding its labels and tips.

Indeed take the same fresh $T$ as before with $a\ge d$ unused labels. The transversal number of conflicts on those labels and $T$ is at least $h=a-d+1$ by the cap. A maximal disjoint family of conflicts has size at least $\lceil h/3\rceil$ since its vertices cover all conflicts. Use that many, with arbitrary surviving tips for the selected pairs. These tips are outside $T$ and hence cannot collide with any selected end. Reserve their union with the ends and continue. The positive residual $h$ falls to at most $2h/3$ and the same deletion budget still suffices. This trades distinct tips inside a batch for logarithmically many actual selections.

### Scale without a Ramsey table

For fixed $q$ and $|Y|=O(p)$, (3) holds with $d=o(p)$ as $p$ grows, uniformly for $C\ge p$. The same sublinear depth is available in section 2. Indeed $\Delta_d\ge M(d)$ by disjoint union, and $M(d)/d\to\infty$. For completeness, on $n$ vertices use independent edge probability $n^{-3/4}$. The expected triangle count is $O(n^{3/4})$, and for $k=\lceil n^{3/4}\log n\rceil$ the expected number of independent $k$-sets is at most
$$
                 (en/k)^k\exp(-n^{-3/4}k(k-1)/2)=o(1).
$$
Delete one vertex per triangle in a realization with fewer than $n/2$ triangles and no such set. Taking $n$ any sufficiently large fixed multiple of $d$ gives the claim. Equivalently take the least $d$ with $M(d)$ above the required linear bill.

## 4. Compatibility boundary

Arbitrarily many disjoint contacts with separate certificates can coexist with failure of a single common selection. Take a complete bipartite graph with shores $X,Y$ of size $n\ge4$. Add independent labels $a,b$ seeing respectively $X,Y$. Its rank is $n+1$. Add any number of disjoint stars with $n$ leaves, using the centres as extra labels. Let $C$ be the resulting rank. All edges are bare. After deleting the pool, either shore with all the leaves gives a $(C-1)$-selection. Each label can have any of its $n$ contacts certified at this depth, but no safe set contains an endpoint from each shore. This tests the disjointness conclusion with no vetoes. The graph is triangle-free and below first-failure order.

Thus the remaining issue concerns compatibility even when all endpoints are distinct. In section 2 different certificates may use different subpools. Section 3 removes that freedom at the cost of missing up to $d-1$ labels. Neither step yields a single selection realizing the whole matching.

[Checks](rainbow_contacts.py) exercise the cover implication, vetoes, physical tip reservations and the compatibility example.
