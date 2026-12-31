# Cross edges between old labels and new sites

**Result.** A single hub can pay for arbitrarily many sites. Each new site is joined to the other old centres in its group. This prevents two sites from needing the hub simultaneously. For disjoint neighbourhoods the optimal gain in the construction is the number of labels minus a domination number. With overlaps the exact decoder test is Hall on cliques of a specified graph.

Even without a hub there is an exact rank formula. In an arbitrary smaller-cap remainder of order $M(k)-\ell$, fix any independent labels with disjoint neighbourhoods. After forbidding any $y$ old vertices, all but at most $\ell+y$ labels have a maximum of size $k$ meeting the pool just in that label and avoiding all forbidden points.

These are symbolic paper proofs. The new edges go between the two layers of [local requests](StarRequests.md). No Ramsey template needs to be chosen first.

## 1. One hub, then many

Work in a four-clique-free graph $H$ with an independent pool $I$ of $p$ labels. Delete $X$ outside $I$, writing $J_i=N_H(i)-X$ and $J(B)=\bigcup_{i\in B}J_i$. A legal request $B$ has $J(B)$ safe in $H$ (no bare edge or triangle), with every original bare neighbour of a member of $B$ isolated in the union. Keep all surviving old edges.

First let $I$ consist of a hub $h$ and centres $D$, with all $J_i$ pairwise disjoint. Assume each pair $\{i,h\}$ with $i\in D$ is legal. Add the following edges and vertices.

* Join every centre to $h$.
* For each centre $i$ add a site $z_i$ joined to $J_i\cup J_h$ and to **every centre except $i$**.

There are no edges among the sites. On the pool and sites the graph is bipartite, with one side $D$. Every edge there is bare by row disjointness. A site cannot introduce a four-clique or mark an old bare edge by legality. A selected site certifies that both $i$ and $h$ can join the old selection in $H$. Its contacts to their original bare neighbours remain bare, and each edge in either link forms a triangle with the site.

Replace $z_i$ by $i$ whenever $i$ is missing. If both $z_i$ and $i$ are selected, no other site can be selected and $h$ is missing. Use $h$ instead. The old rank therefore suffices for **$|D|$ extra vertices** before the cost of $X$. There is no test on the union of two centre rows, which can contain arbitrary triangles.

### Exact optimization with disjoint rows

Assume the $J_i$ are pairwise disjoint. Draw the graph $K_X$ on $I$ joining legal pairs. For any dominating set $L$ assign each label outside $L$ to an adjacent hub in $L$. Use the construction separately in these stars, with no new edges between groups. All returns coexist by independence of $I$. Writing $\gamma$ for domination number gives net gain
$$
                        p-\gamma(K_X)-|X|.                          \tag{1}
$$
This is exact for the construction, even allowing the multiple choices below. Each centre needs at least one hub, and any hub in a legal request forms a legal pair with that centre by restriction. Thus the labels without sites must dominate. If the original rows are disjoint, the best gain as $X$ varies is $p-\min_X(|X|+\gamma(K_X))$.

For a fixed assignment of centres to hubs one need only delete points of the hub rows when optimizing net gain. A deletion in a centre row can instead be undone by dropping that centre's site and added edges, at no loss. Disjointness makes the undone deletion irrelevant to the other requests. This observation concerns disjoint original rows.

## 2. The exact test with overlapping rows

Split $I$ into centres $D$ and leaves $L$. For each $i\in D$ choose $Y_i\subseteq L$, require $B_i=\{i\}\cup Y_i$ legal and require $J_i\cap J(Y_i)=\varnothing$. Join $i$ to $Y_i$. Attach $z_i$ to $J(B_i)$ and to every other centre $j$ with
$$
                         J_j\cap J(B_i)=\varnothing.
$$
These are all new edges. Again the graph on labels and sites is bipartite with every edge bare. Old bare edges remain bare, since site rows are safe and the only new edges between old labels are bare. No triangle through a site can use a label and the site rows are triangle-free.

On $D$ draw $P$ joining $i,j$ when **neither** cross edge $z_i j,z_j i$ was added. The exact condition for decoding each selected site into its own missing centre or a distinct missing leaf from its list is
$$
       \left|\bigcup_{i\in W}Y_i\right|\ge |W|
                      \qquad(W\text{ a clique of }P).              \tag{2}
$$
Indeed the indices selected both as old centres and sites form a clique. Their listed leaves are missing, so Hall applies to every subset of the indices. Conversely take just the centres of a clique and their sites. They are independent, and the indicated leaves are the only permitted replacements. This proves necessity for this decoder.

In particular if every $Y_i=L$ and the leaf union is disjoint from all centre rows, then $P$ is exactly the intersection graph of the centre rows. The condition is $\omega(P)\le |L|$. It does not require partitioning the centres into $|L|$ disjoint-row families. For example rows with intersection graph an odd cycle need only two leaves in this test, though three colours are needed. Such rows can be realized by giving each consecutive pair a common neighbour and taking no other exterior edges.

### Exact common deletion cost for fixed lists

Start with the rows before deletion. For every centre record the following failures, each with that centre and a set of physical points.

* A singleton shared by the centre and a listed leaf.
* A bare edge, a triangle or an edge violating the isolation condition inside its request row.

For each inclusion-minimal $W$ violating the numerical inequality in (2) **without imposing the clique condition**, record all ways to certify that $W$ is a clique. For each unordered pair in $W$ choose a point preventing each of its two cross edges. Use the union of these points, with the centre set $W$. A certificate uses at most $2\binom{|W|}{2}$ exterior points. For this formulation assume every list is nonempty, so these records have nonempty supports.

Every record is broken by dropping any recorded centre or deleting any recorded point. Conversely, if (2) fails after dropping and deleting, a minimal violating subset of a surviving clique and its actual contacts give an unbroken record. Project every record independently to one recorded centre and one recorded point and form the bipartite graph $K_\pi$ of these edges. Exactly as in [the matching proof](StarRequests.md#2-an-exact-matching-formula-for-the-net-gain), the best net gain for these lists is
$$
                     |D|-\min_\pi \nu(K_\pi).                       \tag{3}
$$
Indeed every projected vertex cover meets the records, and a minimum transversal gives a projection covered by it. Dropped centres remain old vertices with no added edges. Newly available cross edges are installed after the common deletion.

## 3. Order tests in a first failure

Write $M(k)=R(3,k+1)-1$. Under the [first-failure hypotheses](StructuralGuide.md) take any $H$ of rank at most $k<C$ and slack $\ell=M(k)-|H|$. Every gain above is at most $\ell$. In particular, for disjoint original rows,
$$
                  \min_X(|X|+\gamma(K_X))\ge p-\ell.               \tag{4}
$$
For example, in $H$ take a vertex $h$ and any mutually distance-at-least-three centres at distance at least four from $h$. There are at most $\ell$ centres. The distance assumptions make all rows disjoint and ensure legality of each pair with $h$.

For the original graph $G$, take independent $A\cup I$ with $a=|A|>0$. Delete $A$ and $Z$ outside the pool hitting all bare neighbours and all link edges of $A$. Use the construction on the remainder with status frozen in $G$. The proof decodes all selected points in $G$ and then returns $A$. Thus with $\Delta_a(C)=M(C)-M(C-a)$, every projection in (3) must satisfy
$$
            \nu(K_\pi)\ge |D|+\Delta_a(C)+1-a-|Z|.                  \tag{5}
$$
The disjoint-row version gives $|Z|+|X|+\gamma(K_X)\ge p+\Delta_a(C)+1-a$. If only intrinsic returnability is known, use (4) in the actual remainder with its own bare edges.

## 4. No hub and an exact rank formula

Now work in $H$ without preliminary deletion. For any $D\subseteq I$, add a copy $z_i$ for each $i\in D$ with row $N_H(i)$. Join $z_i$ also to every $j\in I-\{i\}$ whose row misses $N_H(i)$, including labels without a copy. Call the result $H_D$. No site edges or label edges are added. Since $I$ is independent all cross edges are bare. The old marks stay unchanged and the added mark count is exactly the sum of the old marked degrees of $D$.

For an old safe selection $T$ define
$$
 U(T)=\{i\in T\cap I:\ N_H(i)\cap N_H(j)\ne\varnothing
                     \text{ for all }j\in(T\cap I)-\{i\}\}.
$$
Writing $s$ for intrinsic safe rank, we have
$$
             \boxed{s(H_D)=\max_{T\text{ safe in }H}
                                  (|T|+|D\cap U(T)|).}             \tag{6}
$$
For the upper bound project every selected copy to its original, retaining all original points. This gives a safe $T$ since each copy sees the full old neighbourhood and no conflict involves two labels. Every index selected twice belongs to $U(T)$ by the cross edges. For the reverse direction take $T$ and all the indicated copies. The cross edges are avoided, and every link test at a copy is passed because its original is in $T$.

Thus if the row intersection graph on $D$ has clique number $w$ then $s(H_D)\le s(H)+w$. When $s(H)+w<C$, this gives $|H|+|D|\le M(s(H)+w)$ without any request compatibility test.

**Private maxima after arbitrary omissions.** Suppose the rows of $I$ are pairwise disjoint, $s(H)\le k<C$ and $|H|=M(k)-\ell$. For every $Y\subseteq V(H)$ at least
$$
                          p-\ell-|Y|                               \tag{7}
$$
different labels $i$ have an old safe $k$-set avoiding $Y$ and meeting $I$ exactly in $i$. Take $D$ to be all labels without such a set. Delete $Y$ from $H_D$, retaining the copies even of omitted points. A surviving safe set was safe before deletion. If its size exceeds $k$, the proof of (6) forces exactly one double selection, at some $i\in D$. **No other label or copy can occur** because each would conflict with one of the two selected points. The projection therefore avoids $Y$, including when $Y$ contains labels. This contradicts the choice of $D$. Smaller-cap comparison gives $|H|+|D|-|Y|\le M(k)$, proving (7).

There is a same-order version. For any old omission $Y$ in $G$, let $D$ consist of labels without a private $C$-set avoiding $Y$. If $|D|\ge |Y|$ and the marked degrees of some $|Y|$ labels in $D$ sum to less than the number of original marks incident to $Y$, the same construction on those labels contradicts minimum markedness. Only incident marks are counted because copies may keep other old marks supported.

### At a maximum marked degree there is no exceptional label

Let $v$ have maximum marked degree in the first failure $G$ and put $H=G-v$. Fix **any** $i\in V(H)$. For an independent $R$ outside $N_H[i]$, suppose all common neighbours of $i$ with members of $R$ together amount to at most one point, which if present is a marked neighbour of $i$ in $H$. Then an intrinsic $C$-set of $H$ contains $i$ and avoids $R$. In particular **every** label of a pool with pairwise disjoint rows in $H$ has a private intrinsic maximum there.

Use the [one-point exchange](MarkedRequests.md#4-consequences-at-first-failure-order). If $i$ has any marked neighbour in $H$, omit one such point $x$ from its copy row, taking the common neighbour if present. Otherwise omit nothing. Attach one site to this reduced neighbourhood together with $R$. Its contacts to $R$ are bare by independence and the omission. Every old edge in the row already has tip $i$. The new marked degree is strictly below the marked degree of $v$ in $G$, since that degree is positive and dominates the marked degree of $i$ before the omission. The order is restored with fewer marks. An excess therefore uses the site and an intrinsic $C$-set avoiding $R$ in $H$. If this set misses $i$, delete $x$ if present and insert $i$. All bare neighbours were covered and every remaining link edge was covered by the site triangle. The resulting set still avoids $R$ and has size at least $C$, proving the claim.

## 5. Separation at arbitrary width

Use one hub and $d\ge2$ independent centres. Give each centre one private pentagon and the hub $M(d+1)+1$ private pentagons. Each has its label and one fresh point as nonadjacent universal tips. For each pair of centres $i,j$ take $M(d+1)+1$ private copies of a triangle $xyz$ with $i$ joined to $x,y$ and $j$ joined to $z,w$ for a fourth point $w$ adjacent to $z$. All edges are marked and the graph is four-clique-free. The label rows are disjoint. A hub and any centre have a legal union, whereas any two centres have a triangle in their union even after at most $M(d+1)$ exterior deletions. Section 1 gains $d$ sites.

Under the [independent-pool cover construction](CoverRequests.md#1-installing-the-graph) without cross edges, every singleton site selection must request both ends of some installed label edge to pass the cover test. Hence each request consists of the hub and exactly one centre. Any two such requests share the hub row while it survives, so their sites cannot be adjacent. The private pentagons ensure the hub row survives through the whole deletion budget. Then two sites violate the cover test because the hub alone covers both requested edges and a third edge would give a triangle. Even allowing repeated requests gives at most one site. With more deletions the stated comparison only concerns net gain. For the no-cross-edge decoder any independent site selection uses at most $d+1$ labels, so even an arbitrary triangle-free site graph has at most $M(d+1)$ vertices. Thus its net gain is at most one on the designated pool.

This separation concerns the specified decoder and pool. These controls lie below first-failure order. The universal question is whether some returned set and choice of labels force a violation of the order tests. [Checks](cross_sites.py) exercise the constructions and rank formula.
