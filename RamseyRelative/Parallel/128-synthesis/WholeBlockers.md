# Disjoint whole blockers by a smaller-cap reduction

The repeated partner in [ReverseBatches](ReverseBatches.md) arose when the first triangle at a label was required to use a second point of the prescribed maximum. Allow the other two points to **both lie outside**. Then at a least failure, in the polynomial range below, we always get disjoint whole witnesses. If the enlarged matching test fails at any step, the proof constructs a smaller-cap counterexample.

The sparse graph on the maximum from the previous argument could still exist. It measures only triangles with two points on that maximum. We also allow a start to see partners of its own group other than its own partner. Safety of the whole group follows from a common tip.

## 1. Result

Let $G$ be four-clique-free of order $n>M(C)$ and safe cap $C$ at the least failing cap, so comparison holds at every smaller cap. Here $M(d)$ is the maximum triangle-free order with independence number at most $d$. Safety excludes original bare edges and triangles. No maximum-order or mark tie-break is needed.

Fix any maximum $S$ of size $C$ and any region $W\subseteq S$ of size at least $\eta C$ for fixed $\eta>0$. Take fixed positive exponents with
$$
                  2\alpha+6\beta<1,\qquad
                  a=\lfloor C^\alpha\rfloor,\quad t=\lfloor C^\beta\rfloor .
$$
For all sufficiently large $C$ there exist $a$ independent labels $I\subseteq W$ and an originally safe set $T$ disjoint from $I$ with $C-|T|=O(\sqrt{Cat\log C})$. For each $i\in I$ there are $t$ records of the following form.

* A first conflict $\{i\}\cup B$ with the whole blocker $B\subseteq T$. This can be a bare contact, a triangle with a retained partner in $S$, or a triangle with both other points outside $S$.
* A start $x\in B-S$ and a second conflict $\{x\}\cup F$ with $F\subseteq S-I$ and $F-T\ne\varnothing$. In particular $i,x,y$ with $y\in F-T$ is a path to an actual entrant in the very same maximum $S$.

All sets $B\cup F$ are disjoint across records, including within each label. The starts are independent and each sees only its owner among $I$. The two witnesses **within** a record may share a partner as well as the start. The first conflicts can all be chosen of one type throughout the entire batch. In either the bare or the two-outsider type we also obtain $T\cap S=\varnothing$.

Consequently for every $A\subseteq I$, safety of $(T-D)\cup A$ implies $|D\cap T|\ge t|A|$. Every safe $U$ containing $A$ at deficit $e=C-|U|$ satisfies
$$
          |U-(T\cup A)|\ \ge\ (C-|T|)+(t-1)|A|-e.                 \tag{1}
$$
This counts the extra cost above filling the existing deficit of $T$. The prescribed $S$ attains the maximum unit score $C+a$ on $I$. The order of choice matters throughout. The comparison base is constructed after $S$.

## 2. Finite return test

Let $L\subseteq S$ be allowed owners, and $O\subseteq V(G)-S$ the allowed outsiders. At an owner $i$ list all sets $B$ with $\{i\}\cup B$ an original conflict in $L\cup O$. Such a blocker always meets $O$ because $S$ is safe. Fix $r\ge1$ and let $P\subseteq L$ consist of owners with matching number below $r$ in their lists. For every $1\le d<C$ we have
$$
 \boxed{\quad C+|(V(G)-S)-O|+2(r-1)d<n-M(C-d)
             \quad\Longrightarrow\quad |P|<(2r-1)d.\quad}          \tag{2}
$$

Indeed at each poor owner the union of a maximal disjoint list has at most $2(r-1)$ points and hits every blocker. If $|P|\ge(2r-1)d$, successively select $d$ owners from $P$, skipping selected owners and their covers in later choices. Each choice rules out at most $2r-1$ points of $P$. Delete all of $S$, all disallowed outsiders and the outside parts of those $d$ covers. Every intrinsic safe set in the remainder can take back all $d$ owners in the original graph. A crossing conflict would have an earliest chosen owner whose blocker evaded its cover. The remaining graph therefore has intrinsic cap at most $C-d$ and order above $M(C-d)$, impossible.

This is a [successive return](SuccessiveReturns.md) with the cost of deleting $S$ shared across the entire run. It is essential to test triangles with two outsiders. Otherwise the earliest owner could be blocked by an untested pair.

**Uniform consequence.** Even with an arbitrary veto of $O(C)$ outsiders, on every domain $L\subseteq S$ all but $o(C)$ owners have matchings of size at least $r$ for any $1\le r=o(\sqrt{C/\log C})$. Indeed take $d=\lceil K\sqrt{C\log C}\rceil$ in (2). The term $2(r-1)d$ is $o(C)$ and $M(d)$ exceeds the other costs for $K$ sufficiently large. This applies simultaneously to all choices of domain and veto, with the exceptional owners depending on those choices.

## 3. Building separated groups

Choose $2\beta<\lambda$ with $2\alpha+3\lambda<1$, and then choose
$$
       2\lambda<\delta<1-2\alpha-\lambda .
$$
Put $r=\lceil C^\lambda\rceil$, $m=\lceil4a^2\rceil$. We build $m$ groups, each with a different owner in $W$ and $r$ disjoint whole blockers. Initially $L=W$. Initially $O$ consists of outsiders with at most $C^\delta$ neighbours in $S$. Omitted outsiders number at most $C^{2-\delta}$ by $\Delta(G)\le C$, since each neighbourhood is safe.

On choosing a group, remove from $L$ its owner, its retained base partners and every neighbour in $S$ of its outside points. Remove from $O$ all its outside points and all outside neighbours of the owner and of every point of every chosen blocker in the group. At all stages
$$
 \begin{aligned}
 |W-L|&=O(mr C^\delta)=o(C),\\
 |(V(G)-S)-O|&\le C^{2-\delta}+O(mr C).
 \end{aligned}
$$
No owner or partner chosen later meets an earlier outside point by an edge. A later outside point misses all earlier groups and owners. Edges between points of $S$ in different groups need no exclusion.

Take $d=\lfloor\eta C/(8r)\rfloor$ (assuming $\eta\le1$). Then $(2r-1)d\le\eta C/4$. By disjoint union and [classical Ramsey growth](RankLoss.md#1-the-price-through-a-vertex),
$$
        n-M(C-d)> M(d)=\Omega_\eta(C^{2-2\lambda}/\log C).
$$
The entire left bill in (2) is $O(C+C^{2-\delta}+C^{1+2\alpha+\lambda})=o(M(d))$. Thus a qualifying owner exists at every step. In fact all but fewer than $(2r-1)d$ remaining owners qualify. This proves the construction with all lists, conflicts and covers in one graph.

If $S$ is fixed and the restricted test with just bare contacts and triangles having a second point in $S$ has matching number below $r/2$ at a qualifying owner, more than half of any $r$ disjoint blockers there must be two-outsider pairs. This statement compares the tests on the same domains $L,O$.

## 4. Selecting records with no shared resources

A triangle-free graph of order at least $p^2$ has $p$ independent vertices, by taking a neighbourhood or greedily colouring if the maximum degree is below $p$. Give each owner a most frequent type among the three kinds of first conflict. At least $m/3\ge a^2$ owners share one type, so we can keep $a$ independent ones since $G[S]$ is triangle-free. At each kept owner restrict to the common type and choose one outside representative from each of its at least $r/3$ corresponding blockers. These representatives lie in its triangle-free neighbourhood, so we can keep
$$
                            l=16t+1
$$
independent representatives there since $r/3\ge l^2$ eventually. Keep their corresponding blockers. Denote the provisional starts at $i$ by $X_i$ and the union of their blockers over all labels by $B_*$. This union is originally safe. Within a group it lies in a neighbourhood. A conflict crossing groups would have to lie entirely in $S$ because outside points have no cross contacts. The starts are independent even across groups, and see no other labels.

For any $A\subseteq I$, put $R=\bigcup_{i\in A}X_i$. In $R\cup(S-I)$ every conflict consists of a single $x\in R$ and one or two points $F$ of $S-I$. Every transversal has size at least $(l-1)|A|$. Indeed we can remove $A$ from $S$, insert $R$ and delete the transversal. Retained labels see none of $R$, so the result is safe. Also $F$ must meet $S-B_*$, since $B_*$ is safe.

For each label give $t$ slots the same offers. An offer for $i$ is the resource set $B_x\cup F$ for such a conflict at $x\in X_i$, where $B_x$ is its chosen blocker. Each offer has size at most four. If no disjoint assignment exists, [the alternating-list lemma](WitnessBundles.md#1-a-finite-disjointness-lemma) gives $u>0$ slots whose offers are all hit by a set $Z$ of size at most $8(u-1)$, padding smaller offers and replacing padding hits by real members. Take $A$ to be the represented owners. On $R\cup(S-I)$ use $Z$ and also every start whose blocker meets $Z$. Since all chosen blockers are disjoint this is a transversal of size at most $2|Z|$. But
$$
       2|Z|\le16(u-1)<16t|A|=(l-1)|A|,
$$
a contradiction. Keep the assigned records. This pays for the whole first blocker even if a second conflict uses another start's retained partner.

## 5. Completing the comparison set

Let $B_0$ be the union of first blockers in the assigned records. Exclude $S$ and the closed neighbourhood of $B_0\cup I$, costing $O(Cat)$ vertices. As in [ReverseBatches](ReverseBatches.md#5-completing-the-comparison-base), comparison after this deletion gives an intrinsic safe set $U$ of size $C-\lceil K\sqrt{Cat\log C}\rceil$ for sufficiently large constant $K$. Take $T=B_0\cup U$. It is originally safe, avoids $I$, and no entrant of $S-B_*$ has been put into $T$. The first conflicts prove the removal bound, and (1) follows by counting.

This result removes the shared-partner loss for the enlarged blocker test. It does not rule out concentration of the edges internal to $S$, prove the analogous conclusion for a preassigned $T$, or produce an unconditional order gain. [Checks](whole_blockers.py) test the finite return construction, the missing type of triangle, and the role of full blocker reservation.
