# Choosing shores when adding copies

The repeated tips in [ConcentratedCopies](ConcentratedCopies.md) need not stop recovery. We can give each new point fewer contacts while preserving every projection. This repairs the entire example in Section 5 of that note. It also gives an obstruction involving **odd cycles or competing shore choices at both ends** of many edges in one actual selection.

## 1. An exact one-point rule

In a finite simple four-clique-free graph $G$, safe means containing neither a triangle nor an edge with no triangle support (a bare edge). At $u$ add a nonadjacent copy $u'$ joined to a subset $J$ of $N_G(u)$. Projection sends it to $u$ and fixes all old points. The output maps homomorphically to $G$, hence is four-clique-free. Old bare edges stay bare since any new triangle projects to a triangle.

**Lemma.** Every safe selection projects to a safe selection exactly for the following choices in the link $G[N_G(u)]$.

* Keep all isolated vertices.
* On each connected component with edges, keep the whole component or, if bipartite, exactly one of its two shores.

Indeed an omitted isolate gives an unsafe projection of a safe pair with the copy. For each link edge $ab$, either keep both ends or keep an end isolated in the induced link on $J$. Otherwise $\{u',a,b\}$ is safe and projects to a triangle. These tests suffice since they exclude every new projected conflict, including when both representatives of $u$ occur. If a vertex in a nontrivial component is omitted, all its neighbours must be kept isolates and every neighbour of a kept isolate must be omitted. Propagating proves the classification.

## 2. Simultaneous installation

Choose a set $A$ to double once each. Prescribe the rule at every centre using the **original** links of $G$. Install in any order at the old centres. In the current link at $u$ keep all current isolates. For nonisolates follow the prescription at their images under projection to $G$.

This works because every current link edge projects to an original link edge. A connected component with edges maps into one original component and pulls back its bipartition whenever a shore was prescribed. Apply the lemma at each step. In particular if $v$ belongs to the chosen shore at $u$, the contact $u'v$ is bare when installed and stays bare. Original nontrivial link edges persist throughout. The isolate override matters. On a triangle with cyclic choices, connecting two copies only on mutual choice would leave three independent copies projecting to the triangle.

For any output selection projecting to $U$, let $B$ be the labels represented twice. Its size is $|U|+|B|$. Call an edge $uv$ **covered** if either endpoint chooses a shore containing the other. No covered edge has both ends in $B$. In fact if $u\in B$ chooses $v$, the old $v$ cannot occur at all.

There is an exact pairwise converse for edges with a tip. If neither endpoint covers $uv$, both fibres together are safe. To see this, install $u'$ first of the two. If it omits $v$, it cannot meet $v'$ either. Otherwise it kept the whole component, so for any original tip $y$ of $uv$ it meets $y$. In the current link at $v$, the points $u,u'$ then have common neighbour $y$ and are treated alike. Every installed contact between the two fibres retains $y$ as a tip whenever it is present (a copy meeting the opposite original kept its whole component). There are no triangles inside two fibres. This converse does not assert compatibility with a larger selection.

## 3. A recovery theorem with two separate budgets

Use the notation of [the counting test](ConcentratedCopies.md#2-the-counting-test). In brief $R$ remains after $k$ deletions from order $n$, with safe rank at most $C$. Every safe $U$ with $|U|+|U\cap I|>C$ has $C-|U|\ge t-1$. Fix a safe prefix $P\subseteq I$ and an $M$-sample $S\subseteq I-P$ whose members individually accompany $P$ but no $v$ of them do so together, $1\le v\le t$. Under the size recursion of that test and no order gain, such a fixed pair exists by the usable-set counting proof (stop only at a sample with no usable $v$-set).

Put
$$
 w=M-k-|P|-1,\qquad e=t-v+1.
$$
Pay for $D\subseteq V(R)-P$ at cost $|D|+|D\cap S|\le w$. Set $G=R-P-D$ and $A=S-D$. Request every edge within $A$ having a common neighbour in $P$ in $R$ and a surviving common neighbour in $G$.

For each nontrivial bipartite link component at each centre in $A$ use one Boolean shore choice. Each request $ab$ gives one clause
$$
  [a\text{ chooses the shore containing }b]\ \lor\
  [b\text{ chooses the shore containing }a].
$$
An option on a nonbipartite component is false. Empty clauses are possible. Full components in the bipartite case add no coverage and may be replaced by either shore for this test.

**Theorem.** If discarding requests incident to some $Q\subseteq A$, $|Q|<e$, leaves satisfiable clauses, there is a four-clique-free output of order above $n$ at cap $C$. Points in $Q$ are still doubled. More strongly, in the absence of gain, for **each** affordable $D$ and each assignment, there is one safe $U$ in $G$ with a subset $B\subseteq U\cap A$, $|B|\ge t$, on which the missed requests have independence number at most $v-1$.

**Proof.** Double $A$ as in Section 2. The order is $n+1+w-|D|-|D\cap S|$. Any excess projects to a safe $U$ also safe in $R$, since induced deletion can only introduce further bare conflicts on surviving points. Its doubly represented labels satisfy $|B|>C-|U|\ge t-1$. On $B$ every edge with a prefix tip must still have a tip outside $U$ in $G$ by safety. It is a missed request. An independent $v$-set for these requests could accompany $P$, since singleton additions work and $B$ itself is safe. This contradicts the sample hypothesis. Thus every cover of the missed requests on $B$ costs at least $|B|-v+1\ge e$, proving both claims.

At maximum order $n=L(C)$ the gain is impossible. The same $P,S$ therefore resist all the deletions and all the assignments, though $U,B$ may vary. This uses no assertion about the intrinsic rank of an edge-thinned residual graph.

## 4. Which contacts can resist?

Repeatedly choose a variable whose remaining occurrences all ask for the same shore, satisfy them and remove those clauses. Complete the other choices arbitrarily. The theorem forces at least $\lceil e/2\rceil$ disjoint missed edges in one $B$, by the maximal matching bound. Each lies in the unpeeled family. At **each** end either the link component contains an odd cycle, or another surviving request there has its other endpoint on the opposite shore, connected by an odd link path. The competing request need not be in $B$.

A useful sufficient test can be run before deleting $P$. At each sample centre $a$ consider components of $R[N_R(a)]$ containing a requested neighbour. If each is bipartite with all its prefix points on one shore, choose the opposite shore on the surviving pieces with edges. Every request is covered since its prefix tip was adjacent to the requested neighbour in that link. In particular for a singleton prefix it suffices that these original components be bipartite. With any prefix, a cyclic orientation of every triangle in $G$ consistent on shared edges also suffices. Outgoing and incoming neighbours alternate across every link edge, and choosing outgoing shores covers every request.

For a fixed $Q$ one can also price whole obstructions. In $R-P$ take all inclusion-minimal induced vertex sets on which the request formula ignoring $Q$ is insoluble, recomputing the links and surviving tips there while retaining prefix incidences from $R$. Solubility passes to induced subgraphs by restricting shores, with arbitrary choices on pieces formerly given no option. Requests can only disappear. Thus the exact physical price for solubility is the minimum transversal cost of these sets with weights $1+1_S$. It exceeds $w$ for every $|Q|<e$ at maximum order. This includes vertices internal to parity paths, even if they are neither sample points nor surviving tips of requested pairs.

## 5. Recovery and a limit of pointwise projection

Take $s\ge2$ pairs $u_i v_i$ with common tip $x$ and private tips $y_i$ as in [the previous example](ConcentratedCopies.md#5-why-the-obstruction-needs-actual-surviving-tips). Delete $x$ and double the endpoints. At each end choose the opposite endpoint over $y_i$. At most two original labels and one bonus per module can occur. Thus $3s$ suffices, below the old cap $2s+\lfloor3s/2\rfloor$. The order gain is $2s-1$.

Here is a separation even for arbitrarily many empty clauses. In each module glue a wheel with five rim vertices onto $u_i v_i y_i$, centred at $u_i$ with consecutive rim vertices $v_i,y_i$. Glue another centred at $v_i$ with consecutive rim vertices $u_i,y_i$. Use six fresh rim vertices in total per module and give each its own pendant leaf. Include no other contacts. The graph stays four-clique-free by clique gluing. Keep the pool, sample and prefix unchanged and raise the cap by $6s$.

Each fresh rim vertex may be replaced by its leaf whenever selected, so the original rank is $6s+2s+1$ (take all leaves, $x$, all private tips and one endpoint per pair). Thus $t=\lfloor3s/2\rfloor$ works and $v=s+1$ is forbidden with the prefix. After removing $x$, both options at every request are absent. Even after $\lfloor s/12\rfloor$ additional vertex deletions, every untouched module forces full components at both ends for any sequential pointwise rule of Section 1, since the original odd cycles persist. Take both fibres in each untouched module and all surviving leaves. This is safe, of size at least $10s-5\lfloor s/12\rfloor>C$. This is a local test with slack, without the size recursion or maximum-order hypothesis.

Yet the same deletion of $x$ alone and the same number of copies pay if we only require a rank bound. Use the first construction on the triangles $u_i v_i y_i$, giving copies no contacts to the decorations. All leaves still replace their respective rim vertices. Once those vertices are avoided, the original triangles still support all three old edges and the bare copy contacts stay bare. Hence rank is at most $6s+3s$. More generally this argument works with any set of ignored vertices having distinct private pendant leaves outside the construction, provided the relevant bare contacts on the retained graph remain bare in the full output. Such leaves are excluded by the degree conditions at first failure.

[Checks](shore_copies.py) verify the local classification, sequential choices and the two controls. The unresolved issue is whether a maximum-order host supplies the required pool and a solvable sample, or admits a rank-preserving substitute when the link obstructions persist. These are symbolic paper results.
