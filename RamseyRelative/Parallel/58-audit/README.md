# 58 · Unbounded price with three deletions

**Theorem.** For every integer $h\ge1$ there is a finite $r>h$ such that, for every sufficiently large integer $m$, a finite $K_4$-free host of exact safe cap $C=rm$ has the following properties.

* It is noncolourable. Every execution of the adaptive trials from the whole host deletes the same three independent roots in some order and stops.
* In every good signing of the resulting labels the full link at each root is the two pentagons with words $01010,10101$ from their common hub, up to simultaneous inversion. The ten clauses are minimally inconsistent. The three links may even be identical.
* On **each side of every such signing**, an adjacent pair works unedited. No triple works with at most $h$ old pair changes. The same pair extends to a triple by $r$ specified bare erasures, simultaneously on all those sides.

Thus the minimum price even allowing either sign, arbitrary final rows and new edges, and mixed old edits, lies in $[h+1,r]$. In particular **no absolute budget suffices**. The number of roots and the gain being priced are both three throughout. Safe means avoiding triangles and edges in no triangle. Marks stay frozen under deletion. The cost counts the symmetric difference on old unordered pairs, with no intermediate rank condition.

This is a paper theorem. It uses the distant senders of [Forced §1](../../DegreeThree/Forced.md) and the construction audited in [Transfer](Transfer.md). The proof below uses no finite search result. Separately, the original exact price eight stands with the independent [finite verification](Finite.md). The [Lean formalisation](Lean.md) proves the cube classification, a simultaneous majority bound, and the grouped-layer transfer. It includes an unconditional price result for finite triangle-free sides and a reduction of the full three-root conclusion to the construction of an unsigned host. The existence of that host is still a paper step.

## 1. A sufficient condition using a selection of supports

Let $J$ be finite, simple, triangle-free, $r$-regular of diameter two, with $\alpha(J)=r$. Distinguish $0$ and put $S=N(0)$. Call the independent $r$-sets supports, with $\mathcal A$ avoiding 0 and $\mathcal B$ containing 0. An eligible $X$ meets every member of $\mathcal A$ and induces at most $h$ edges. Assume $1\le h<r$.

Use **all $r$ private layers** of Eight. Assign each layer an index in $S$, called its home. Write $a_i$ for the multiplicities and $T=\{i:a_i>0\}$. Use the following three hypotheses.

1. $T$ hits $\mathcal A$.
2. There is a family $\mathcal F\subseteq\mathcal A$ such that $\sum_{i\in t}a_i=1$ for every $t\in\mathcal F$ (extend $a$ by zero). For **every** set of at most $2h$ labels of $J$, some member of $\mathcal F$ avoids that set.
3. For every set of at most $2h$ labels outside $S\cup\{0\}$, some member of $\mathcal B$ avoids it.

The change from [Eight](../48-synthesis/Eight.md) is to let several layers use the same index. A class at $i\in S$ has size $m-a_i K_0$ for private cap $K_0$. Prescriptions to a layer follow adjacency to its home. **All** $S$ classes still see $W$, including those with $a_i=0$. The upper witness still erases the $r$ edges of a star on $N[0]$.

Here is the proof of sufficiency. [Transfer §§1–4](Transfer.md) proves the host, cap, route, unedited pair, protections, projection and star claims for precisely these multiplicities. Fix a signing and one side, and one final old graph $K$ of cost at most $h$, triangle-free with $\alpha(K)\le C$. Denote by $D_1$ the homes of layers with a toggle inside the layer or between it and the old core $M$. Let $Z$ be the indices of class-to-$M$ insertions. These two sets together have size at most the number of such edits.

* If a present link edge was erased, take $t\in\mathcal F$ avoiding $D_1\cup Z$. The single layer at $t$ is intact. Of the $h$ private opposite centres for the erased edge at least one has neither leg inserted, since at most $h-1$ further edits remain. Its layer witness together with all represented classes gives $C+1$ independent points, by the protections of Transfer. Opposite link insertions are themselves protected. Thus all prescribed side statuses are intact.
* For any independent row hitting every $C$-set of $K$, let $R$ be its represented class indices. Transfer gives an eligible $X\supseteq R$ by adding only indices in $T$, with $E(X)$ paid by class-to-class or class-to-layer erasures. The union of these index edges over any number of rows costs at most $h$. For every $j\notin S$, **including $0$**, $N(j)\in\mathcal A$. Hence every $j\in X\setminus S$ is an endpoint of a paid edge. If $0\in X$, all $S$ points in $X$ are endpoints too, so $|X|\le2h$, contradicting hypothesis 2 and eligibility. This replaces test (i) of Eight.
* If the row touches $W$, each index in $R\cap S$ costs a further erasure to $W$. Writing $e=|E(X)|$ gives
  $$
    |R\cup D_1\cup Z|
      \le 2e+|R\cap S|+|D_1|+|Z|\le h+e\le2h .
  $$
  The ledgers are disjoint by pair type. Choose $t\in\mathcal F$ avoiding this union. Its unique layer gives the disjoint response of Transfer, which joins the classes of $t$ in a missed $C$-set. This contradiction excludes $W$ without test (iii).
* For two such rows, even equal ones, the outside parts of both projections together lie among the endpoints of at most $h$ edges, and avoid 0. Hypothesis 3 gives one $t\in\mathcal B$ missing both, since $t$ also avoids $S$. Its classes and $W$ are a missed independent $(C-1)$-set in $K$. The two sites must be adjacent. A triple would force a triangle.

This argument needs no bound on sharing of erasures by different insertions. It charges just the insertions themselves at $Z$. [Transfer §5](Transfer.md) separately checks the sharper simultaneous erasure count needed by the original projection test.

## 2. The cube and its supports

Put $b=32(2h+1)$, $k=2^b$, $n=3k+1$. Use **all** subsets of $[n]$ as labels, with $0=\varnothing$. Join two labels when their Hamming distance (symmetric difference size) is greater than $2k$. Put
$$
 r=\sum_{j=0}^k {n\choose j}.
$$
This exceeds $h$. Each neighbourhood $N(v)$ is the radius-$k$ ball around the complement of $v$. It is independent, proving regularity and triangle-freeness. For distinct nonadjacent labels the two complementary centres have distance at most $2k$, so a midpoint on a shortest path gives a common neighbour. The diameter is two.

We give the diameter bound with equality to ensure that **all** supports have been accounted for. In dimension $d\ge 2k+1$, a family of diameter at most $2k$ has size at most $\sum_{j\le k}{d\choose j}$. If $d\ge2k+2$, equality forces a ball.

**Proof.** The case $k=0$ is immediate. At $d=2k+1$ take at most one member from each complementary pair. For the induction step first compress down each coordinate (move a 1 to 0 if the target is absent), repeating until closed under subsets. Next shift from $j$ to $i<j$ (move pattern $01$ to $10$ at $i,j$ if the target is absent) until stable. These operations terminate by the sum of element indices. Neither increases diameter. An increased distance would require a moved member and a retained member with the old moving pattern. The latter had its target present, so the original pair of the first member and that target had the increased distance already.

Left shifts preserve closure under subsets. For a moved image, deleting $i$ gives an original subset without $j$, and any other deletion gives an image or already present target. For a retained set the only risk is a deletion leaving $j$ but no $i$, with the resulting subset moved away. If $i$ was deleted the target was the original set minus $j$. Otherwise the retained set itself had its target present, hence so did its subset.

Split the shifted family into slices $F_0,F_1$ on the first $d-1$ coordinates, stripping the last bit. The first has diameter at most $2k$. The second has diameter at most $2k-2$. Indeed for a pair in $F_1$ delete the intersection from both, leaving disjoint $A,B$ of total size equal to the distance. The sets $A$ and $B\cup\{d\}$ coexist by closure, so the total is at most $2k-1$. At equality a spare $i<d$ outside both permits shifting $A\cup\{d\}$ to $A\cup\{i\}$, now at distance $2k+1$ from $B\cup\{d\}$. Apply induction to both slices and add by Pascal's identity.

At equality $F_1$ is a ball of radius $k-1$ by induction and is centred at the origin by closure (a 1 in the centre would allow a boundary member losing that bit to leave the ball). A $(k+1)$-set in $F_0$ conflicts with a disjoint $(k-1)$-set in $F_1$ with the last bit restored. Thus $F_0$ is the entire origin ball of radius $k$, and the whole family is the origin ball. Left shifts kept all size counts, so the down-compressed family was already that ball.

Undo one down-compression whose output is a ball. Its centre has 0 at that coordinate because the fibres are compressed. Off that coordinate, fibres at distance less than $k$ from the remaining centre are double and those farther than $k$ are empty. At distance $k$ each has just one bit. Index those fibres by the $k$ coordinates of difference. Two disjoint $k$-sets must choose equal bits to avoid distance $2k+1$. Their disjointness graph is connected since $d-1\ge2k+1$ and a one-element exchange admits a common disjoint $k$-set. All bits agree, yielding a ball again. This finishes the induction and reversal.

Consequently $\alpha(J)=r$ and every support is $N(v)$. Here $S$ consists of labels of weight at least $2k+1$, $\mathcal A$ uses $|v|\le2k$, and $\mathcal B$ uses $|v|\ge2k+1$.

## 3. One finite list for both avoidance conditions

Partition $[n]$ into $b$ cells as equally as possible. For each union of cells of size at most $2k$, complete it to size $2k$ by the first available coordinates. Keep the distinct completions in $\mathcal V$, with $|\mathcal V|\le 2^b=k$.

**Majority lemma.** Given at most $2h$ nonempty labels $j$, one $v\in\mathcal V$ contains strictly more than half of **each** $j$.

Give every cell weight $3/5$. Preserve the total weighted size and the weighted intersection size with each specified label. These are at most $2h+1$ linear equalities. While more than $2h+1$ weights are strictly between zero and one, the corresponding columns are dependent. Move along a nonzero dependence supported there until a weight hits an endpoint of $[0,1]$. This preserves the equalities and terminates. Round all remaining fractional weights **up**. The chosen union has size at most
$$
 \tfrac35(3k+1)+(2h+1)\lceil(3k+1)/b\rceil
 \le \tfrac35(3k+1)+4k/32 < 2k ,
$$
using $k\ge b+1$. Its intersections did not decrease, so its fixed completion works.

For this $v$, each specified $j$ has distance $2k+|j|-2|v\cap j|\le2k-1$ from $v$. Therefore $N(v)$ misses them and also 0. This proves the avoidance in hypothesis 2 with $\mathcal F=\{N(v):v\in\mathcal V\}$. Add any one coordinate outside $v$ to make $s$. Its distance to each nonempty specified label is at most $2k$, so $N(s)\in\mathcal B$ misses all of them. This proves hypothesis 3. The strict majority gives exactly the slack for this extra coordinate.

## 4. Assigning the layers

Write a point of $S$ as $[n]\setminus U$ with $|U|\le k$. It belongs to $N(v)$ exactly when $|U\triangle v|\le k$. For $|v|=2k$ this means precisely $U\subseteq v$, $|U|=k$.

For each selected $v\in\mathcal V$ choose a $k$-subset $U_v\subset v$ contained in no other selected centre. Take one element of $v\setminus w$ for every other $w\in\mathcal V$ and fill to size $k$. Let $T$ consist of the points of $S$ outside all selected neighbourhoods, together with the points $[n]\setminus U_v$. Each selected neighbourhood meets $T$ exactly at its own designated point.

* If $|w|<2k$, choose $U\subseteq w$ of size $\min(|w|,k-1)$. The corresponding point belongs to $N(w)$ and was outside every selected neighbourhood.
* If $|w|=2k$ and $w\notin\mathcal V$, take one element of $w\setminus v$ per selected $v$ and fill to a $k$-subset of $w$. There are at most $k$ requests. Its corresponding point also survived in $T$.

Thus $T$ hits all of $\mathcal A$. Give every $i\in T$ one layer, and give the remaining $r-|T|$ layers to $[n]$, which is in $T$ and outside every selected neighbourhood. All three hypotheses now hold. Section 1 proves the theorem.

**Why the modification matters.** In the ordinary indexing, $S\cap N(v)$ for nonzero $v$ is paired by translation by $v$. For $v=0$ it has size $r$. Thus $\mathcal P$ is empty and even the relaxed loss test fails at $X=S,D=\varnothing$ for every $h\ge0$. This is a failure of the original sufficient test, fully consistent with the theorem. We changed which classes must pay for the private layers. We did not discard any layer or combine multiple host instances.

## 5. Scope and hand-off

For synthesis, use §§1–4 with [Transfer](Transfer.md) for unbounded price, and [Finite](Finite.md) with Transfer §5 for the independent exact-eight audit. The price obstruction at fixed signing therefore persists even under the stronger every-signing and every-execution quantifiers. The explicit parameters favour a short existence proof. No estimate of the optimal growth rate or exact price for the cube is asserted. The fixed star witness pays the whole three-vertex debt here. Identical links even allow signing after deleting one common link point by the removable-clause argument. The theorem concerns the actual adaptive remainder.

The **first remaining bridge implication** is whether an unrestricted triangle-free comparison at the full order and cap always exists in this three-root regime, allowing complete reconstruction. Unbounded distance from these particular sides supplies no obstruction to such a comparison. Whether the original three tests with one layer per index pass for unbounded budgets is also left separate.

The isolated checkout used refreshed branch `research/rr-48-synthesis` at [ef91ca1297a9101534ebece183f110f9645d2282](https://github.com/Drefetr/open-math-agents/commit/ef91ca1297a9101534ebece183f110f9645d2282), identical to the reference. The destination `research/rr-58-audit` was absent at the initial publication. The Lean work continues that branch from [3128f82d](https://github.com/Drefetr/open-math-agents/commit/3128f82d9571637ff46daeb236dbcf63f2dfa157). All additions are in `RamseyRelative/Parallel/58-audit/`. The finite report gives pinned inputs, reproduction commands, transcripts and limits. No imported source, endpoint or existing certificate was edited.
