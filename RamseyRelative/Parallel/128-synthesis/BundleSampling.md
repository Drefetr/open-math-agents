# Sampling groups of deletions and a control with robust triangle packings

**Result.** A linear total size of prearranged deletion sets cannot explain entry of a positive fraction of a Ramsey-order graph using few sets per entrant, even when the sets overlap. The number required grows as $\log C$ for sets with independent users and as $\log\log C$ for sets of bounded polylogarithmic width as specified below. The theorem concerns all choices of the sets at once, with the exceptional entrants allowed to depend on the choice.

This matters because [robust triangle packing](RobustTriangles.md) itself admits a control below Ramsey order. We construct actual erasure records at the square-root scale with a growing matching of triangles forced in **every** witness for each indexed opposite endpoint. Almost all matchings survive any sufficiently small linear common exclusion budget. Yet the omissions that admit an opposite endpoint can be grouped into just two sets after a common deletion of negligible size.

## 1. A finite inequality

Safety excludes original triangles and bare edges in a four-clique-free graph of safe rank $C$. Let $S$ be safe of size $C-a$. Fix an indexed collection of subsets $A_j$ of $S$, of total size $W=\sum_j |A_j|$. For each of $N>0$ outsiders $x$ fix a set $P_x$ of at most $b$ indices, $b\ge1$, such that
$$
                 (S-\bigcup_{j\in P_x}A_j)\cup\{x\}
$$
is safe. Write $E$ for the edges induced by the outsiders. For integer $r\ge2$ and $\rho=r^{1-b}$,
$$
 \boxed{\quad \rho N f\left(\frac{2\rho}{rN}
                \sum_{xy\in E}r^{|P_x\cap P_y|}\right)\le ra+W.\quad} \tag{1}
$$
Here $f(d)=c\log(d+2)/(d+1)$ uses the same [independence preprint, Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5), as [PatternSampling](PatternSampling.md).

Pad each pattern to size $b$ using private empty sets. Colour the **indices** independently uniformly with $r$ colours. For colour $i$, delete the union of all sets of that colour and take the outsiders whose entire pattern has that colour. Any independent subset of this bin can enter simultaneously. Therefore the sum of the bin independence numbers is at most $ra+W$, even for overlapping sets. Expected total bin order is $\rho N$. Two outsiders share a bin with probability $(\rho^2/r)r^{|P_x\cap P_y|}$. Apply the independence estimate to each nonempty bin and Jensen to its decreasing convex function, weighting by outcome probability times bin size. This proves (1).

## 2. The Ramsey-order consequence

Fix $A>0$ and $\eta>0$. Suppose $n\ge M(C)$. There exist $\xi,\lambda>0$ depending only on these constants such that for large $C$, $a\le\xi C$ and $W\le AC$, fewer than $\eta n$ outsiders can simultaneously be assigned successful patterns subject to both limits below.

* At most $\lambda\log C$ indices per pattern.
* At most $\lambda\log\log C$ indices per pattern whose users are not independent. Each such index must have $|A_j|\le(\log C)^{1/3}$.

Apart from the total budget, the second condition imposes **no size limit** on an index with independent users. In particular it applies if every user has a bare contact to the same point of that set. Two adjacent users would give this edge a triangle. If all sets have size at most $(\log C)^{1/3}$, no user restrictions are needed for the $\lambda\log\log C$ bound.

To prove this, suppose $N\ge\eta n$. Set $m=\lfloor\lambda\log\log C\rfloor$, $L=C/\sqrt{\log C}$. Delete in common all sets of non-independent users with more than $L$ users, and erase their indices from the patterns. This increases $a$ by at most
$$
                  mN(\log C)^{1/3}/L=o(C),
$$
using $n=\Theta(C^2/\log C)$ as in [PatternSampling, section 2](PatternSampling.md#2-a-bare-or-triangle-alternative-in-one-prescribed-maximum). Intersect the remaining sets with the reduced base. Each label has at most $mL$ adjacent partners sharing any remaining index, and the overlap on an edge is at most $m$. Since neighbourhoods are safe, degrees are at most $C$. The argument of $f$ in (1) is thus at most
$$
                    (\rho/r)(C+mLr^m).
$$
Choose a sufficiently large fixed $r$ and $\lambda=1/(4\log r)$, $b=\lfloor\lambda\log C\rfloor$. Then $mLr^m=o(C)$ and $\rho/r\ge C^{-1/4}$. The left hand side of (1) is at least $c_0 r N\log C/C$ for an absolute $c_0>0$. By the [Ramsey lower bound](https://arxiv.org/abs/1302.6279), choose $r$ so this exceeds $(A+2)C$, then take $\xi=1/r$. This contradicts (1).

**Application to erasure records.** For the positive fraction of distinct opposite endpoints in [RobustTriangles](RobustTriangles.md#2-robustness-at-ramsey-order), put $S=T-Q$ for any small common deletion. For a record $S_x=W_x-\{x\}$ dropping the opposite endpoint, the other maximum contains $(T\cap S_x)\cup\{x\}$. Thus it suffices that the assigned sets cover the remaining omissions $S-S_x$. More generally it suffices to hit every actual blocker of $x$ in $S$. The theorem applies to either test. Taking $\eta$ sufficiently small compared with the endpoint fraction rules out even a fixed positive fraction of cheap records. This application needs no bound on the extra pool.

### A consequence for covers of actual bare contacts

Take $S=T$ a maximum. Cover the bare contacts from outsiders into $T$ by any complete bipartite subgraphs of the bare-edge graph, with outsider sides $U_j$ and nonempty base sides $A_j\subseteq T$. Allow arbitrary overlaps but require $\sum_j |A_j|\le AC$. There is a constant $\lambda'>0$ such that except for fewer than $\eta n$ outsiders, every $x$ satisfies at least one of
$$
 |\{j:x\in U_j\}|\ge\lambda'\log C,\qquad
 \nu(G[N(x)\cap T])\ge\lambda'\log\log C,
$$
where $\nu$ is ordinary matching number. Indeed each $U_j$ is independent by bareness. For any outsiders failing both bounds, assign their cover memberships and add singleton indices for the endpoints of a maximal matching of their triangle blockers. Use a common copy of the singleton dictionary of total cost $C$. These deletions permit entry. Apply section 2 with budget constant $A+1$, taking $\lambda'$ below one third of the resulting $\lambda$.

In particular if a set of at least $2\eta n$ outsiders has too few triangle blockers, any such cover on that set needs $\Omega(n\log C)$ outsider memberships. This is the order of the entire possible bare incidence bill, since $|T|=C$, $\Delta(G)\le C$ and $C^2=O(n\log C)$. There is also a version that counts only incidences assigned in small groups per user. Assign each bare incidence to one covering subgraph. For each user the number of groups assigned at least $D$ incidences is at most its bare degree divided by $D$. The remaining assigned groups might still have wide base sides, but can be replaced for that user by their fewer than $D$ individual singleton contacts. Use the wide groups only when assigned at least $D$ edges. Use the bound above with budget $A+1$ from the outset, allowing for the singleton contacts, and use its triangle threshold in this version. For a sufficiently large fixed $D$, summing the membership lower bound for this new cover forces $\Omega(n\log C)$ incidences in the singleton part. Thus no assignment can group almost all incidences into batches of unbounded size per user at that budget.

## 3. A panel whose maximum can expose a whole matching

We give the construction in detail to test whether common exclusions alone suffice. Use the [bare selector](RobustTriangles.md#3-a-control-with-an-array-in-actual-erasure-maxima) of width $d\ge2$. Its maximum is $2d-2$, achieved with any specified single port. Without ports its maximum is $2d-3$. All its edges below remain bare.

Fix an integer $s\ge1$, let $h=(2s)^s$, $k=2^s$, and take words of length $s$ over $2s$ symbols. Use a row and a column copy of the $h$ words. Join words across copies if they differ in every coordinate. There are $e=(2s(2s-1))^s\ge h^2/2$ edges by Bernoulli's inequality. A mode chooses an unordered two-element alphabet at each coordinate. The words in that box induce exactly a matching of $k$ edges between the two copies, each word paired with its coordinatewise complement. Every edge belongs to exactly one mode. Write $p=e/k$ for the number of modes.

Take an integer $b\ge2$ (now a clone count), $M=bh$. Build the following graph.

* Each row word has a selector of width $b+1$, with $b$ real ports and one dummy. Each column word has a selector of width $b$, all real. For each word edge join all corresponding real port pairs. Give each such edge its own tip adjacent just to its two ends inside this panel.
* Use $h+1$ additional selectors of width $p+1$, each with one port for every mode and one idle port. Each idle port sees all column ports. A mode port sees all column ports outside its box and all row dummies inside it.

The only triangles are the specified port pairs with their tips. In particular a control port sees no real row port and its neighbours from different selectors have no edges between them. The panel is four-clique-free.

Use maximum row selectors with dummy only among the ports, column selectors filled without ports, maximum control selectors with idle port only, and all tips. The size is
$$
                   C_P=h(4b-3)+2p(h+1)+eb^2. \tag{2}
$$
To prove maximality, relative to this state only column selectors can gain, at most one each. If no control port is taken, the loss $h+1$ strictly exceeds the possible gain. An idle port precludes all gains. Otherwise fix one selected mode port. Each gaining column word is in its box. The matched row word either loses at least one point by taking no port, or takes a real port because its dummy is forbidden. In the latter case at least one tip is absent. Charge a distinct loss per gaining column. This proves (2).

**Equality forces every missing tip to be paid for by a selected port pair** in the chosen mode. Indeed equality exhausts all losses in the preceding injection. In particular different missing tips have disjoint selected pairs, because they come from distinct matched words. This conclusion holds even for maxima using several control ports.

For a mode and two clone indices $i,j$, let a bundle consist of the $k$ tips at clones $i,j$ of its matching. These $pb^2$ bundles partition the tips. Each bundle can be omitted exactly at maximum size. Use the chosen mode in all controls, the indicated real ports in the box, dummies in outside rows, no outside column ports and all other tips. Each of the $k$ missing tips is forced by its selected pair. No other cross edge is selected because the box induces a matching.

## 4. Forcing the bundle in every witness

Use the graph $H$ of [RobustTriangles, section 3](RobustTriangles.md#3-a-control-with-an-array-in-actual-erasure-maxima) with main width $M$, number of residue classes of order $M/\log M$, and number of private panels per type of order $\log\log M$. We use the following proved properties there.

* Its safe rank $C_H\sim M^2$ is attained by a base $T_H$. There are $\Theta(M^2/\log M)$ independent labels, with growing numbers of private blockers. All their incident edges are bare and have erasure witnesses.
* The $M^2$ independent points $x$ outside $T_H$ each see a label $l(x)$. On $T_H$ they have only the individual main tip and auxiliary contacts in a common set of size $o(M^2)$. Edges from the points to these tips are bare.
* The exhibited records, dropping the endpoint opposite a label from each witness, use only $O(M)$ extras outside the base and labels. There are $o(M^2)$ label edges other than the $l(x)x$ edges.

Take $b=\lceil\exp(k^4)\rceil$ and let $s$ grow. This symbolic choice makes $b\ge h^3$ eventually and allows the small-set version of the sampling test as well. Assign the $M^2$ points cyclically to the $pb^2$ bundles. Each bundle has between $k$ and $2k$ users since $h^2/2\le e\le h^2$. Join each $x$ to every tip of its assigned bundle. There are no further cross edges. These contacts are bare because the points are independent and the tips are independent. All old conflicts persist.

The combined safe rank is $C=C_H+C_P=\Theta(M^2)$, with base $T$ the two bases together. The upper bound follows by restriction and the bases coexist. For an exhibited $l(x)x$ witness use the panel maximum omitting the assigned bundle. For every other exhibited label witness use the idle base, since those witnesses contain no $x$. This preserves all incident erasures. The combined exhibited records use $q=\Theta(M)=\Theta(\sqrt C)$ extras. Indeed the only new possible extras are selector vertices, of total order $O(bh+hp)=O(M)$. The old main columns already give the lower bound.

Now take **any** excess witness for erasing $l(x)x$. Its part in $H$ has size at most $C_H+1$, since deleting the endpoint $x$ restores safety there. Its panel part has size at most $C_P$, so equality holds on both sides. It contains $x$ and must omit all $k$ assigned tips. By panel equality all those tips have their prescribed disjoint pairs present in the record. Both real ports of each pair are outside $T$ and outside the labels. Thus each gives exactly a triangle of the type in the [common-exclusion test](RobustTriangles.md#1-the-finite-estimate).

Every excluded tip or opposite pair spoils at most one cell and therefore at most $2k$ record-cell incidences. With $B$ exclusions at most $4B$ indexed records can lose more than half their bundle. As $C=\Theta(M^2)$ and $k/\log\log C\to\infty$, a sufficiently small linear budget leaves the required growing packing on all but any prescribed positive fraction. This also tolerates excluding a sufficiently small multiple of $M$ real ports: each port participates in at most $M$ cells. The earlier common-exclusion conclusion therefore holds on this family even though its order is only $\Theta(C)$.

**Where the new test separates it.** After deleting the old auxiliary contacts in common, $x$ enters the base on deleting its one old main tip and its assigned bundle. The dictionary of main singleton tips and panel bundles has total size at most $C$. Every index has independent users, and every user has a bare contact to each point it requests. Also $k\le(\log C)^{1/3}$ eventually, so even the version without a user condition applies to sets of these sizes. The two-index representation would contradict section 2 for a positive fraction of a Ramsey-order graph. The control has too few vertices for that inference. Its $x$ points are themselves independent, which separately prevents their forming a positive fraction at Ramsey order. In the theorem the users of different sets may have arbitrary edges between them. It establishes a limitation of packing arguments alone, not a counterexample to the comparison.

[Checks](bundle_sampling.py) verify the overlap calculation and the new panels, including the exact triangles after attaching independent users, mode matchings and exhibited activations. [Earlier checks](robust_triangles.py) cover the other graph. The cap and asymptotic arguments are paper proofs. A remaining question is whether the necessary packings in a first failure admit any comparably economical grouping.
