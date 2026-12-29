# Hitting the tops of several blocks at once

Use [the first-failure and rank conventions](README.md). The combinatorial lemma itself uses only finite sets. It extends the two-way trace count in [39 §§2–3](https://github.com/Drefetr/open-math-agents/blob/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator/README.md). It does not require the blocks or the interface to be signable.

## 1. A simultaneous hitting lemma

In each block $i$ take a nonempty family of tops $\mathcal A_i$. For an index $e$ specify a nonempty set of participating blocks $I_e$ and in each such block a nonempty part $P_{ei}$ of labels. The index occurs on a tuple of tops if **every** one of these parts is contained in the corresponding top. Call the local event on block $i$ the occurrence of its part. A crossing bare pair or triangle supplies just such an index. More generally the local event may be any specified subfamily of tops whose members all contain $P_{ei}$.

Suppose $F$ is an inclusion-minimal finite list of indices such that every tuple has an occurrence. Ignore nonparticipating blocks in the lemma. Write $m=|F|$ and $\ell=|\bigcup_{e\in F}I_e|$. Every index occurs on some tuple by minimality. In particular every participating top family consists of nonempty sets if its tops have fixed size.

**Theorem.** There is a bipartite forest on the indices and participating blocks, using only incidences $i\in I_e$, such that

* every index has at least one edge,
* at every block, the local events on its incident forest edges cover **all** its tops.

Choose one label of $P_{ei}$ per forest edge. The union hits the tops of all $\ell$ blocks and meets every listed constraint, at cost at most $m+\ell-1$. In particular, for minimum unrestricted local top-transversal costs $t_i$,
$$
                     \sum_i t_i\le m+\ell-1.                        \tag{1}
$$
For any nonempty subset $J$ of the participating blocks, one can hit all tops there and still cover the list for at most $m+|J|-1$ labels. Keep the forest edges at $J$ and cover each unserved index once. If it touches $m'$ indices, the retained forest has at most $|J|+m'-1$ edges.

**Proof.** Give each incidence a distinct prime weight $w_{ei}$. For $x_i\ge0$, $\sum_i x_i=1$, allocate $e$ to **all** maximizers over $I_e$ of
$$
                          w_{ei} R^{x_i}.
$$
Choose $R>1$ so $R^{1/\ell^2}$ exceeds the ratio of largest to smallest weight. Let $K_i$ be the set of points at which the indices allocated to $i$ cover its top family by their local events. These sets are closed by finiteness and weak comparisons.

On the whole simplex some block must be covered. Otherwise choose independently at each block a top avoiding all its allocations. Every index has an allocation, so the tuple has no occurrence. More precisely on any face supported on $S$ there is a covered block in $S$. If some coordinates are zero, the sorted coordinates have a consecutive gap at least $1/\ell^2$ since the largest is at least $1/\ell$. Let $S'$ be the nonempty upper group above that gap. It lies in $S$. Every index touching $S'$ is allocated exclusively inside $S'$. The list disjoint from $S'$ is proper, since all blocks participate, and thus admits an avoiding tuple by minimality. Use its choices outside $S'$. If no block inside $S'$ were covered, independently avoid all local allocations there. This would avoid the entire list.

The closed simplex covering lemma now gives a point in $\bigcap_i K_i$. Here is a proof to specify the topological step. Repeatedly barycentrically subdivide the simplex and colour each vertex by a containing $K_i$ with $i$ in its support, using the face property. In each subdivision the number of fully coloured top simplices is odd. Induct on dimension from a point, counting incidences of top simplices with facets coloured by all but the last colour. Interior facets count twice. The boundary contribution is odd by induction on the face opposite the last vertex, as no other outside face can carry all those colours. A top simplex contributes one if fully coloured, two if it has exactly the first $\ell-1$ colours, and zero otherwise. The mesh tends to zero because barycentres of two nested faces of a simplex of dimension $d>0$ are within $d/(d+1)$ times its diameter, by averaging. Take a convergent subsequence of fully coloured simplices and use closedness.

At the common point take all allocation edges. On an alternating cycle, equate the two tied scores at each index and multiply. The powers of $R$ cancel, giving equality of products of disjoint nonempty sets of distinct primes. This is impossible. Thus we have the required forest. The proof of existence of a common point works for **any** positive weights with sufficiently large $R$. The primes are used only to exclude cycles.

## 2. What equality forces

Suppose equality holds in (1). Every forest given above is a spanning tree with block degrees exactly $t_i$. The allocated parts at any one block are pairwise disjoint. Otherwise a shared point saves a label in a top transversal.

In fact **every** incidence spanning tree with these block degrees works. Fix such a tree. Repeat the common-point argument with weight one on the tree and $1/2$ elsewhere. A block of smallest coordinate cannot receive any off-tree allocation, since every index has a tree neighbour of at least that coordinate. It needs at least $t_i$ allocations to cover its tops, so must receive all its tree incidences. Every tree neighbour at these same indices must have the same minimum coordinate. Propagate by connectivity. At equal coordinates the allocations are exactly the tree. This proves both the hitting and the disjointness assertions for the prescribed tree.

For whole-part events there is a useful consequence. Delete a block node $i$ from one such tree, leaving $t_i$ branches. Choose one index incident to $i$ in the original list from each branch, arbitrarily. Reconnecting by those edges still gives a tree of the required degrees. Hence every $i$-top contains **all the $i$-parts in at least one branch** among indices incident to $i$. Otherwise choose a missed part from each branch. Parts in distinct branches are disjoint on $i$.

For an order-sensitive version let $u_i=|V_i|$ and $a_i=\rho(V_i)$. Suppose also $u_i-M(a_i-1)=t_i$. Choose $t_i-1$ indices at $i$ and delete one representative of each of their parts. The residual order exceeds $M(a_i-1)$, forcing an intrinsically safe set of size $a_i$ by smaller-cap comparison. It is an ambient top missing the chosen parts. The **same** set must contain every part completing those indices to a star at $i$ in any permitted tree. In particular an edge among the forced labels must still have some triangle witness in this induced block. This test uses an actual host, before any order replacement.

For two blocks with every index touching both, every $t_i$ indices can be the star at $i$. Use exactly one double allocation and put all indices outside that star on the other block. This recovers the full minimum trace layers in 39. See [52](https://github.com/Drefetr/open-math-agents/blob/3f8d148c3f4202e87a932a8b3094289f618b26af/RamseyRelative/Parallel/52-six/README.md) and [TwoCopies](https://github.com/Drefetr/open-math-agents/blob/3f8d148c3f4202e87a932a8b3094289f618b26af/RamseyRelative/Parallel/52-six/TwoCopies.md) for additional results requiring actual side information. No such side is inferred here.

## 3. Turning the hit into order

Partition outside $s$ discarded vertices. Use current nonempty blocks and ambient ranks. If the rank sum exceeds $C$, every tuple of tops contains some crossing constraint. Take any inclusion-minimal witnessing sublist. It may omit arbitrarily many crossings.

**One excess unit.** Suppose $\sum a_i=C+1$. Denote by $P_0$ the participating blocks of the minimal list. For any nonempty $J\subseteq P_0$, reduce the budgets of its blocks by one and leave the others fixed. Call the new vector $b$. A zero budget means that the whole corresponding block is removed in this test. Assume each positive budget is below $C$. Write $F(b;C)$ for the allowance of [README §2](README.md) on the positive budgets. Then failure requires
$$
 s+\sum_{i\in J} t_i\ \ge\
 1+F(b;C)+\sum_{i\notin J}\big(M(a_i)-u_i\big).                    \tag{2}
$$
Indeed delete local transversals only in $J$. The new block sizes are bounded at the new budgets by (1) of the README. The $|J|-1$ spare units can be spent anywhere. This proof does not require the original list to cover all crossings, or the transversals even to cover the list. Replacing $t_i$ in (2) by $u_i-M(a_i-1)$ is also valid, directly by the scalar order inequality. The latter quantity may be negative.

In particular if all $k$ blocks participate and all $a_i\ge a\ge3$, $k\ge2$, then
$$
  \boxed{\quad s+m\le (a-1)P(k)+4(k-1)+\lfloor(k-1)/3\rfloor
                       \quad\Longrightarrow\quad\text{comparison}.\quad} \tag{3}
$$
Here $P(k)$ is the popcount sum of the README. Drop all $k$ ranks, apply (1), and merge at total rank $C+1-k\ge4$. The $k-1$ internal nodes each pay the extra one, cancelling the $k-1$ in the transversal bound. The remaining $k-1$ free ranks buy the last two terms. At $k=2$ this gives $s+m\le a+3$ as in 39. For a list involving fewer blocks keep the other ranks in (2).

A different sufficient test for the same hypotheses is
$$
 s+\left\lfloor\frac{m+k-1}{k}\right\rfloor
       \le aP(k)+k-1-\operatorname{popcount}(k-1).
$$
Drop just a cheapest rank. For (4) of the README one may lower its weight to $a-1$ and all other weights to $a$ when bounding the bonus, since every node's minimum is monotone in the weights. Place this one last. In particular this version need not pay for a whole list of conflicts.

**Several excess units.** Repeat §1 using actual crossing constraints while the current rank sum is too large. At round $j$ choose a fresh minimal list $F_j$ and any nonempty subset $J_j$ of participating blocks. Use the partial forest construction, retaining one representative per required part and reusing a point wherever possible. Every listed constraint loses a label, so no such constraint is ever charged in a later list. Each chosen block loses at least one rank. New tops must be computed on the current labels, using the original ambient prohibitions. With $r=\sum a_i-C>0$ initially, after at most $r$ rounds the rank sum fits, and
$$
 \begin{aligned}
 t &\le s+\left|\bigcup_j F_j\right|+\sum_j(|J_j|-1),\\
 C-\sum a_i^{\rm final}&\ge\sum_j|J_j|-r .
 \end{aligned}
$$
Here $t$ counts distinct discarded labels, not incidences. The lists are disjoint as sets of actual constraints. For generic events the one-round lemma still holds, but charging future lists this way needs a persistent reason why an index has disappeared. At every stage one can instead stop and use any independently certified budgets. A sole full-rank survivor still needs the exception in the README.

**A direct test at arbitrary excess.** One can instead hit every union of local ambient-safe sets of total size $C+1$. It suffices to hit a list of crossing constraints witnessing all such unions. This needs only top tuples when $r=1$. For a hit $X$, the residual rank sum is at most $C$, since otherwise one could trim residual tops to get an unhit union. In fact the minimum cost of the direct test is exactly
$$
 \min_{\substack{0\le b_i\le a_i\\ \sum b_i=C}}
     \sum_i \tau_i(b_i+1),
$$
where $\tau_i(j)$ hits all local safe $j$-sets and is zero for an empty family. Indeed these hits independently enforce the budget vector. Conversely raise residual ranks back to budgets totalling $C$ within the original ranks and charge each deleted label to its own block. This formula is for a rank-sum test, with no requirement to meet every crossing constraint.

For example, suppose $k\ge2$ and $a_i\ge r+2$ for all $i$. Sort the original ranks decreasingly from index zero. The hit $X$ suffices for comparison if
$$
          s+|X|\ \le\
          k-1+\sum_i a_i\operatorname{popcount}(i)-r\lfloor\log_2 k\rfloor .
$$
Choose raised budgets as above. All are at least two and below $C$. The weighted sum in (4) of the README for the sorted budgets is at least the displayed weighted sum for the original ranks minus $r\lfloor\log_2 k\rfloor$. Indeed each sorted order statistic can only decrease, the decreases total $r$, and the smallest index with $j$ ones is $2^j-1$. This proof does not assume that the actual rank drops total exactly $r$. For stronger bounds evaluate each budget vector at its own cost with the full merge recursion, allowing its sum also to fall below $C$.

**Choosing among concurrent cuts.** Suppose several proposed local families on possibly overlapping sets each need a rank drop. Form one family consisting of their tops together with singleton demands for any labels already required, and include any crossing constraints that must actually be hit. A single transversal of this union meets all demands. In particular a point common to all tops in several families pays all those drops at cost one. For overlapping blocks the resulting order estimates are alternatives, unless a disjoint refinement is certified or one uses fresh copies with a separate order count. In the disjoint refinement an upper rank from each containing block remains an upper bound individually. It cannot be distributed additively among subblocks without another argument. The simultaneous forest bounds this union cost for its own demands.

## 4. Selecting compatible tops instead of clearing an interface

Suppose crossing constraints between blocks are all bare edges. Process blocks in any order. Pick any top of the current block, then discard from later blocks only the bare neighbours of the chosen top. Even when a point is hit by several tops it was discarded on the first hit. The chosen tops unite safely, so the final sum of ranks fits. The same argument works with triangles if, after each choice, one hits the unprocessed parts of every mixed constraint whose entire processed part has been selected and whose unprocessed part still survives. Before the last block of any constraint is reached, it either lost a label or a processed label was not selected. This justifies the union. At the start use only constraints crossing distinct blocks.

For mutually anticomplete pieces $A_i$ with only bare edges to the outside, one can leave the entire outside as the last block. Put $R=\sum_i\rho(A_i)>0$. For **every** choice of tops and their joint outside neighbourhood $X$, failure forces
$$
        |X|\ \ge\ 1+M(C)-M(C-R)-\sum_i|A_i| .                       \tag{4}
$$
Indeed the outside remainder has ambient rank at most $C-R$ by appending the chosen tops. This also holds if the original outside had full rank. In contrast to a crossing cover, edges from unused labels of the $A_i$ need never be met. See [README §4](README.md) for the many-component exclusion.
