# Choosing the sample and assigning triangle tips

[ProjectionPrices](ProjectionPrices.md) made a sample edge bare between copies by withdrawing **both** contacts to every exterior tip. One withdrawal per tip suffices. We use this freedom in two ways. Protecting a maximum independent set forces a matching of competitors in any failed sample. Assigning whole groups of tips instead gives a direct rank certificate even when every mandatory-neighbour prescription fails.

## 1. Sample selection with a competitor requirement

Use a four-clique-free remainder $G$ of order $n-k$ and safe rank at most $C$. Safe sets avoid triangles and bare edges in $G$. Let $A$ be a pool of $N\ge m=k+1$ points. Freeze the intrinsic conflicts of $G[A]$ separately. Let $r$ be its intrinsic safe rank. Take a nondecreasing price $p$ such that
$$
 C-|T|\ge p(q)\qquad(T\text{ safe in }G,\quad 0\le q\le |T\cap A|).
$$
Assume $p(q)\ge q$ through $r$, as in the short sample regime of ProjectionPrices. For $p(0)<j\le\min(r,m)$ put
$$
 h_j=j-\max\{0\le q\le j:p(q)\le j-1\},
$$
using integral prices and indices. Thus $h_j\ge1$. Let $H$ consist of the edges bare in $G[A]$ that have a tip in $G-A$ (that is, a common neighbour outside $A$). In particular original bare edges are absent from $H$.

**Theorem.** Unless there is an order gain above $n$ at cap $C$, every $m$-subset $S$ of $A$ contains an intrinsically safe $J$ of $G[A]$ of some size $j$ in the range above and an $H$-matching of size $h_j$ from $J$ into $S-J$. More precisely, for **every** maximum independent set $I$ of $H[S]$, one can choose $J$ so that all of $J-I$ match into $I-J$, and at least $h_j$ labels of $J-I$ are absent from the same old safe witness $U$ of size $C+1-j$.

**Installation.** Add one copy of each point in $S$, keeping the edges of $G[S]$ between copies and every original contact from a copy to old points of $A$. For each old exterior point $x$ independently choose an independent subset of $H[S\cap N_G(x)]$ containing $I\cap N_G(x)$ and attach $x$ to those copies. Include every isolate of this local graph. Projection is a homomorphism, so there is no four-clique and old bare edges stay bare. An originally bare contact to an exterior point is kept since its label is locally isolated.

Every edge of $H[S]$ is now bare between copies since no old exterior tip sees both and there is no sample tip, old or new. Thus any selected copy labels are safe in $G[A]$, even if the smaller sample has acquired extra bare edges. All contacts at protected labels in $I$ are retained.

**Proof.** In the absence of gain, trim an excess to exactly $C+1$ points, with old part $U$ and copy labels $J$. In particular $j=|J|>p(0)$. The set
$$
                  T=U\cup (I\cap J)
$$
is safe in $G$. Indeed any forbidden clique would occur on its old representatives and protected copies, since protected contacts are complete and bare edges cannot gain a tip. Now $C-|T|\le j-1$, so $|T\cap J|\le j-h_j$. At least $h_j$ labels lie in $J-(I\cup U)$. Since $J$ is independent in $H$, every subset of $J-I$ has at least its size in neighbours in $I-J$, or exchanging it into $I$ increases $|I|$. Hall gives the matching. Its edges have actual exterior supports, which need not be distinct or selected. The matching is an exchange certificate and need not specify which contacts were withdrawn.

## 2. A finite order gain test

For each intrinsically safe $j$-set $J$ of $G[A]$, let $b_j(J)$ count the different $h_j$-sets in $A-J$ that can be matched into $J$ along $H$. Use zero when $h_j>m-j$. Write $(a)_b$ for a falling factorial. There is an order gain if
$$
 \sum_j\frac{(m)_j}{(N)_j}
 \sum_{J}\min\left\{1,\ b_j(J)\frac{(m-j)_{h_j}}{(N-j)_{h_j}}\right\}<1,       \tag{1}
$$
with the whole minimum interpreted as zero for $h_j>m-j$. Indeed condition a uniform sample on containing $J$. At least one matched competitor set must also be sampled for this $J$ to certify failure. Count each competitor set just once regardless of how many matchings or tips witness it, then take the union bound. The outer range is that of Section 1. In particular sizes $j+h_j>m$ disappear entirely. One can upper bound $b_j(J)$ by $\binom{|N_H(J)|}{h_j}$.

There is a stronger version using actual witnesses. For each $J$, range over safe $U$ of size $C+1-j$ and inclusion-minimal $L\subseteq J-U$ with $U\cup(J-L)$ safe. Retain the sets $B\subseteq A-J$ matchable bijectively onto such an $L$. Every $|L|\ge h_j$ by the same price argument. For each $J$ discard supersets of already retained competitor sets. In (1) one may replace the term inside the minimum after $1$ by
$$
             \sum_B (m-j)_{|B|}/(N-j)_{|B|},
$$
ignoring $|B|>m-j$. Indeed start from the matched labels $J-(I\cup U)$ in the proof and shrink until minimal. Every surviving label is indispensable for hitting an actual projected conflict. In an excess those conflicts are triangles involving at least one exterior vertex, since all original bare contacts and all sample contacts were kept. One may impose that condition on the witness search too. Either estimate can be used separately for each $J$.

## 3. Assigning whole groups of tips

Here is a different installation which also permits dropping old sample contacts. Write $V(G)=A\sqcup X$. Give each $x\in X$ a weight $0\le w_x\le1$ satisfying
$$
      |O|+\sum_{x\in X-O}w_x\le C
        \qquad(O\subseteq X\text{ safe with conflicts frozen in }G).          \tag{2}
$$
In particular unit weights work if $|X|\le C$. For each $u\in A$ distribute one unit of load among its blockers in $X$, namely original bare neighbours as singletons and pairs completing triangles with $u$. A blocker charges its full load to **each** of its members. Let $c_x$ be the total charge at $x$, with $c_x\le w_x$.

Take a collection of pairwise disjoint independent subsets $D$ of $X$ with
$$
                          \sum_{x\in D}(w_x-c_x)\ge1.                     \tag{3}
$$
One can append one site per group at cap $C$, joined precisely to that group. The sites may also induce any triangle-free graph. Thus more than $k$ groups pay. To see this, all new contacts are bare by independence and disjointness. In a safe output with exterior part $O$, each selected old label charges at least one unit to missing exterior points because each of its blockers is hit by an omission. Every selected site loses its whole group from $O$. The residual weights there pay for the site, proving the claim by (2).

For instance take candidate edges on $A$ with pairwise disjoint groups of exterior tips satisfying (3). Each group is independent by four-clique-freeness. To make sites copies attached only to tips of their own edges, assign distinct incident edges to chosen labels. This is possible precisely when every subset of those labels meets at least its size in candidate edges, by Hall. Minimum candidate degree two suffices. With overlapping pools of tips exclusive to no edge, one can instead allocate distinct tips directly. If each has residual weight at least $1/b$ and each label specifies one incident edge, $b$ distinct tips per label suffice. The Hall condition is then at least $b|Y|$ available tips in the union for every label subset $Y$.

There is a limitation at maximum order. For any union $D_*$ of $q$ groups, deleting $A\cup D_*$ leaves intrinsic rank at most $C-q$ by (2). Thus $k+|A|+|D_*|$ must already pay at least the corresponding order difference $n-M(C-q)$ in a least failing cap, where $M$ denotes triangle-free Ramsey order. This can make direct deletion stronger. In contrast Section 1 assumes no exterior weight budget.

## 4. Separation on cycles of arbitrary length divisible by twelve

Take $L=12s$ labels in a cycle $A$, $s\ge1$. For every edge give it three private tips, one per layer. In each layer join consecutive tips cyclically, following the order of the edges. Use no other contacts. Write $X$ for the $3L$ tips. The triangles are a sample edge with its tip, or a sample point with the two incident tips from a single layer. These descriptions show there is no four-clique, every edge is marked and $X$ is safe.

The old rank is $3L$. In fact selecting $q$ labels requires at least $\lceil q/2\rceil$ omitted tips per layer, since each selected label demands one of its incident tips and each tip serves at most two labels. Take cap $C=3L+3s$. For $q\le r=6s$ the exact price for at least $q$ labels is
$$
                         p(q)=3s+\lceil q/2\rceil\ge q.
$$
The lower bound follows by subtracting the selected labels from the omissions. For equality take $\lceil q/2\rceil$ pairs of consecutive labels separated by at least one unused label and omit just their shared tips. This works also at $q=0$.

* Ordinary doubling fails. Take $4s$ separated consecutive pairs, both representatives of every chosen label and all tips except their shared tips. This gives $3L+4s$.
* Every [mandatory-neighbour prescription](ProjectionPrices.md#1-data-and-construction) on the full sample fails. Each copy has to keep both adjacent old labels as bare contacts and therefore loses all its incident tips. All tips and alternate copies give $3L+6s$.
* The group construction pays at cap $3L$ itself. Give unit weights to $X$, and at each old label give weight $1/3$ to the incident pair in each layer. Every tip is charged $2/3$. Assign each edge's three tips to its first endpoint cyclically. Keep the sample cycle on the copies. All $L$ sites are paid by (3).

The order comparison here is local. One may charge $k=L-1$ to force the full sample for a gain by one copy per label. The family is far below first-failure order and direct deletion is cheap. It isolates the cost of requiring both old sample contacts, without suggesting that the group test alone can settle the comparison.

[Checks](tip_assignment.py) verify the installation, competitor count and cycle calculations. What remains open is to force an affordable assignment or sample at Ramsey order. No new fixed-cap endpoint or formal proof is asserted.
