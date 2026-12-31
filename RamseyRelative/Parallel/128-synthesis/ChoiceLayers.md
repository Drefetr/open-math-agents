# Free and blocked choices on the same selections

[TriangleChoices](TriangleChoices.md) used two different remainders. Here the base can be prescribed first, even a maximum. On each of a family of disjoint collections of original forbidden cliques, any groups can be freed while every other group in that collection stays blocked on the very same trimmed base. Every maximal extension remembers the exact choices. We cover almost the entire graph with $O(C)$ collections for a fixed number of bases. No assumption about a dense link or the existence of a large seed is needed.

There is a price. Freeing a group costs up to order $\log C$ selected points. The theorem controls this cost simultaneously but does not make it equal to the return.

## 1. A partition with private witnesses

Let $G$ be four-clique-free of safe rank at most $C$. Safety excludes original bare edges and triangles throughout, including when points are omitted from a selection. Degrees are at most $C$ by neighbourhood safety. Prescribe $q\ge1$ original safe sets $T_j$ of sizes $C-h_j$, possibly overlapping. On outsiders $x$ a blocker on $T_j$ is the exterior part $F-\{x\}$ of a forbidden clique $F\subseteq T_j\cup\{x\}$ containing $x$. It is a singleton or a pair of neighbours of $x$.

Take disjoint groups $B$ outside all bases, each an original bare edge or triangle. For each $x\in B$ and each $j$ suppose given a nonempty list of blockers, disjoint within that list. Put $D_j(B)=N_G(B)\cap T_j$.

**Partition theorem.** The groups split into at most $6L$ layers, $L=(3+6q)C$. In each layer distinct groups are anticomplete. For every corner $x\in B$ on every base, more than half its listed blockers are private, meaning disjoint from $D_j(B')$ for every other group $B'$ in the layer. The lists can depend on both the corner and the base. There is no assumption that lists of two corners are disjoint.

**Proof.** Form a nonnegative matrix $A$ on groups with diagonal zero. For $B\ne B'$ charge one if they have a cross edge. Add, summed over $x\in B$ and $j$, the fraction of that list meeting $D_j(B')$. Row sums are at most $L$. The first term costs at most $3C$ and each record sees at most $2C$ other groups. Disjointness of the groups suffices here.

Choose positive weights with $A^\top w\le2Lw$, for example
$$
 w=\sum_{r\ge0}(A^\top/(2L))^r{\bf1}.
$$
The series converges by the column sum bound. Among colourings with $6L$ colours minimize the weight of monochromatic ordered arcs, using weight $w_B A_{BB'}$. Recolouring $B$ to a uniform colour has expected incident cost at most $(L+2L)w_B/(6L)=w_B/2$. To obtain a strict bound, note $A^\top w=2L(w-{\bf1})$. Hence in the minimum the outgoing monochromatic row sum is strictly below $1/2$. This excludes all cross edges and proves privacy by the union bound separately on each list. The argument is finite, since the weights also solve an invertible linear system.

## 2. Exact simultaneous choices

Fix any layer and any base $T=T_j$. Choose **any** subfamily $\mathcal F$ to free. Write $D=\bigcup_{B\in\mathcal F}D_j(B)$. Then $T-D$ admits all choices of a proper subset of each freed group simultaneously. No corner of any other group of the layer can be added even individually. The first assertion uses anticompleteness to the retained base and across groups. The second uses the surviving private blockers. Both assertions hold on the same original witnesses.

Now take exactly $|B|-1$ corners $X_B$ of each freed group and write $X=\bigcup X_B$. Replace $D$ by **any inclusion-minimal** $R\subseteq D$ making $(T-R)\cup X$ safe. Equivalently hit the exterior parts in $T$ of every original forbidden clique in $T\cup X$ touching $X$. This includes tips of edges of $X$. In every safe extension $S$ of the resulting set,
$$
 S\cap T=T-R,\qquad
 S\cap\bigcup_{\text{layer}}B=X.                                  \tag{1}
$$
Each removed point has a witness meeting $R$ only there by minimality. An omitted corner in a freed group completes its own forbidden clique. Every untouched group retains its private blockers. Thus the choices persist under arbitrary maximal extension, including different choices of omitted corner. The procedure applies independently on every prescribed base with the **same** layers.

For each freed group take the longest list among its chosen corners, of length $l_B$. More than half of those disjoint blockers are private. Each must be hit, and private records in different groups cannot intersect since each lies inside its own footprint. Consequently
$$
 \sum_{B\in\mathcal F}(\lfloor l_B/2\rfloor+1)
 \le |R|\le\sum_{B\in\mathcal F}|D_j(B)|.                            \tag{2}
$$
The initial deficit is exactly $h_j+|R|-|X|$. For any two patterns the difference on the base alone has size at least the sum of the lower charges in (2) for groups freed in exactly one pattern, using their choices there. Their private records are untouched in the other pattern. No separation on the base is asserted for just switching the omitted corner.

## 3. Coverage at Ramsey order

Write $n=|G|\ge M(C)$ with the [Ramsey growth used previously](RankLoss.md#1-the-price-through-a-vertex). Fix $q$ and $\epsilon>0$. For $h_j=o(C/\log C)$ all but $\epsilon n$ vertices can be covered in the partition theorem, with
$$
                |D_j(B)|\le K_{q,\epsilon}\log C
$$
for every group and base. In particular one may prescribe arbitrary actual maxima.

Indeed for base $T_j$ the outsiders with no blocker have independence number at most $h_j$. Any independent subset can return together. Greedy colouring therefore bounds their number by $(C+1)h_j$. Exclude them and the bases. Total incidence to each base is at most $C^2$, so excluding vertices with more than $K_{q,\epsilon}\log C/3$ contacts to any base costs at most $\epsilon n/2$ for a large enough constant. Pack disjoint original forbidden cliques greedily on what remains. The leftover is originally safe and costs at most $C$ vertices. This proves coverage using just one record per list.

At a least failing cap one may also prescribe disjoint near-maxima after a common veto of $O(C)$ points. Successively delete the veto and previous selections. Choose $h=O_q(\sqrt{C\log C})$ with $M(h+1)$ larger than the entire deletion bill, allowing dependence on the veto constant. Since $n-M(C-h-1)>M(h+1)$ by disjoint union, smaller-cap comparison supplies each intrinsic selection of size $C-h$. They remain originally safe. The partition then uses original conflicts, with no further physical deletion.

**Optional stronger lists.** Under the independence input of [LinkSplitting, (1)](LinkSplitting.md#1-a-finite-sampling-rule), the same coverage holds for $h_j\le\xi C$ with sufficiently small fixed $\xi=\xi(q,\epsilon)>0$, and all lists have length $\Omega_{q,\epsilon}(\log C/\log\log C)$. Apply that bound with exceptional allowance $\epsilon/(4q)$ to each base instead of the greedy bound on unblocked vertices. Take disjoint bare singletons or disjoint pairs from its link matching. Thus (2) gives a growing cost per changed group even when **all** corner choices are available. The elementary version does not use that preprint.

## 4. How much remains near the cap

One can split layers further into pieces of at most $s$ groups, using at most $6L+n/(2s)$ pieces, since each group costs at least two vertices. For $s=\lfloor C/\log C\rfloor$ this is $O_q(C)$ at first failure, where $n=O(C^2/\log C)$ follows by deleting one closed neighbourhood and comparing at $C-1$. Thus for any fixed extra allowance $\epsilon n$, discard pieces smaller than $c C/\log C$ with sufficiently small $c>0$. Almost all vertices are now covered by layers of comparable size. In any such layer a prescribed $f$ groups can be freed at deficit at most
$$
                    h_j+ K_{q,\epsilon} f\log C.
$$
For $f=o(C/\log C)$ this is sublinear when $h_j=o(C)$. Each of the $\binom{s'}f 2^f$ or more patterns in a layer of size $s'$ gives a distinct maximal extension. If triangles are required, the same proof on any given packing of $\Omega(n)$ disjoint triangles retains all but an arbitrarily small fraction of them by taking the exceptional allowance small enough. Otherwise bare groups are allowed.

## 5. Distinct compensating entrants at each changed group

Take a maximum $T$ of size $C$ and any extension $S$ in (1) of deficit $b$. For each freed group pick one omitted point per private blocker from the list used in (2), forming disjoint $P_B\subseteq R$. Put $E=S-(T\cup X)$, necessarily outside the whole layer. For **every** subfamily $\mathcal A$ of freed groups, put $P=\bigcup_{B\in\mathcal A}P_B$. Then
$$
 |N(P)\cap E|\ \ge\ \sum_{B\in\mathcal A}(|P_B|-|X_B|)-b.             \tag{3}
$$
Indeed more generally match $R$ into $S-T$ along original edges with at most $b$ misses. For any $U\subseteq R$ one can return $U$ after removing its neighbours in $S-T$, since the old part lies in $T$. Hall with $b$ dummy points applies. Private points in $P_B$ cannot use $X$ outside $B$. The same matching therefore supplies distinct entrants to all groups simultaneously, with quotas $(|P_B|-|X_B|)_+$ and at most $b$ total misses. Each such entrant has a two-edge path through its assigned private point to the chosen corner. The matching still works if one projects every original forbidden clique in $R\cup S$ to any one pair between $R$ and $S-T$ and keeps only projected edges. Every such clique meets both sides and deleting the projected neighbours of $U$ again suffices.

For example take a minimum hitting set $R$ for the chosen pattern. A completion to the cap needs $|R|-|X|$ entrants. One can test (3) even before finding them by restricting to individually available outsiders of $(T-R)\cup X$. If any union of private point sets has too few such neighbours, that particular exchange cannot reach the cap. The remaining gap is to force a profitable recovery from the obstruction or to exclude the simultaneous supply of compensating entrants. The partition alone does neither.

[Checks](choice_layers.py) test the weighted partition, shared witnesses, joint hitting costs and maximal extensions.
