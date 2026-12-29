# 103 · Triangle surplus pays for returns

**At a least failing cap, a minimum-marked host in which every vertex has a marked neighbour must have $C\ge13$.** This part even allows weak edges. For the no-weak-edge case we give uniform tests on the same host, including a lower bound on the size of a matching of expensive edges. We also exclude the four-double source. **The unrestricted comparison remains open.**

## Theorem and setting

Work in a finite simple $K_4$-free graph. Mark every edge in a triangle. The other edges are bare. A safe set contains no bare pair and no triangle. $S(G)$ is its maximum size, and $\rho(X)$ uses the original markings on $X$. Recompute markings after every change. Intrinsic safety in an induced graph implies ambient safety. A signing with both signs in every triangle gives comparison by keeping the bare edges and one sign, since the result is triangle-free and its independent sets are safe.

Write $M(r)=R(3,r+1)-1$, $M(0)=0$, $\Delta_j(C)=M(C)-M(C-j)$ and $\Delta=\Delta_1$. At the least failing cap restrict to $n=M(C)+1$ by intrinsic safety, then minimize marks at that order among all hosts of cap at most $C$. There is **no bare-edge objective**. By [94 §1](../94-synthesis/Bridge.md), $C\ge12$, $M(12)\ge58$. We use smaller-cap induction only for order. In particular, if a nonempty safe $j$-set can be returned to every intrinsically safe selection off a deletion of $L$ labels including those roots, then $n-L\le M(C-j)$, giving $L\ge1+\Delta_j(C)$. Also $d_G(x)\le C$ since neighbourhoods are safe.

**Order at twelve.** For a host minimizing marks at fixed order and cap twelve with every vertex incident to a mark, $n\le58$. In particular, even disconnected marked graphs without isolates are excluded at twelve in a first failure. The proof in [Columns §2](Columns.md) takes an edge-minimal unsignable witness $Q$ but uses **all** marked neighbours in its simultaneous returns. It counts bare contacts available for extensions of those same rows. The two sums force $q=|\operatorname{supp} Q|\ge34$ and $25q\le683$ if $n\ge59$. The proof relies on the inherited witness excess input, with no new graph catalogue.

For the following assertions suppose every marked edge has at least two triangle witnesses. Let $A$ be any nonempty union of triangles connected into components by shared edges, taking **whole components** and identifying $A$ with their edge set. Write $s$ for the number of vertices incident to $A$. A triangle meeting $A$ has all three edges there. Different components may share vertices. Put
$$
 m_e=|N(x)\cap N(y)|\quad(e=xy),\quad D=|\{e\in A:m_e=2\}|,\quad
 P=\sum_{e\in A}(m_e-3)_+,\quad W=\sum_{e\in A}m_e .
$$
Let $k_x=d_G(x)-f_x$ where $f_x$ is the largest independent subset size among its marked neighbours. Let $\nu$ be the maximum size of a vertex-disjoint family of edges $xy\in A$ with $k_x+k_y\ge1+\Delta_2(C)$.

1. **Actual stars.** Put $V=3(P-D)+D+\sum_{e\in A}(m_e-3)_+^2$. Then $V>0$. For every $1\le r\le\min m_e$,
   $$
   \Delta_{r+1}(C)\le (r+1)C-(5r+3)-\left\lceil(2r+1)V/W\right\rceil .
   $$
   In particular $\Delta_3(C)\le3C-14$, and $\Delta_4(C)\le4C-19$ if $D=0$. For each edge return one end with $r$ tips and keep the others available. In the exterior link of each returned tip we can retain every other witness of its edge to the second end. Summing both orientations over the same triangles charges multiplicity squared. [Returns §1](Returns.md) proves the stronger inequality retaining the degree, independence and overlap terms. The range is legal since $m_e\le C-1$.
2. **Joint records and disjoint expensive edges.** Every surviving joint defect after deleting the full return rows charges an expensive spoke to its tip from the costlier root, from both at a tie. This applies also on a four-cycle with two prepaid common tips. [Returns §§2–3](Returns.md) proves the charge, constructs witnesses after successive deletions and bounds the triangle count using a maximal matching. For either parity of the gap,
   $$
   \boxed{(C+2)\nu\ge2s,\qquad (2C+11)\nu+2D\ge6s.}
   $$
   [Matching](Matching.md) proves these inequalities using the Tutte–Berge formula, link nonbipartiteness and cancellation of arrows between vertices of cost exactly $\Delta_2(C)/2$. For the full spanning marked graph take $s=n$, counting vertices once. In the second inequality doubles cost only one unit each on the scale $3s$. One must not sum matchings across components sharing vertices.
3. **Tight sources.** For any nonempty family $U$ of marked edges meeting exactly $|U|$ triangles, each source block for any perfect matching of its incidence matrix has at least **five** ambient doubles. With $a$ sources, $a_0$ without a central decagon and $b$ sinks, $D(U)\ge5a+a_0$ by the six-double refinement of 82. If closed, also $D(U)\ge12b$ by 82. Use the maximum. [Wheel](Wheel.md) excludes four even in the central pentagonal case by lifting cycles with their port distances, before any cost restrictions. [Returns §2](Returns.md) independently forces an expensive edge on any such wheel in a source with at most nine doubles.

## Follow-up · A simultaneous return at zero doubles

**Three disjoint expensive edges can be chosen in one neighbourhood** when $D_A=0$. Thus all six endpoints are safe together. This is an existence statement, separate from the size bound for an arbitrary maximum matching.

For a marked pair $uv$ let $X_{uv}$ delete its two ends, all common tips, all bare contacts and a minimum cover of each remaining endpoint link. Write $\lambda_{uv}=|X_{uv}|$, the loss for returning both roots to every ambient-safe subset off that deletion. This can exceed the minimum intrinsic loss. It is distinct from $k_u+k_v$.

Choose any two or all three of the edges above. A crossing edge joins roots in different pairs. Call it active if some tip survives the union of the chosen rows. Let $E$ be the sum of $m_e-3$ on **active crossings only**, recomputed for this choice. Then either inequality
$$
 \lambda_1+\lambda_2+E\le19,\qquad
 \lambda_1+\lambda_2+\lambda_3+E\le31
$$
gives comparison for the corresponding choice. Each active crossing forces two repeated endpoint deletions. Together with the common neighbour this pays for all its tips up to multiplicity three. [Pairs §§1–3](Pairs.md) proves the tests and gives the correction for individual intrinsic deletions.

* If all three losses are nine, re-pairing with the untouched third edge forces some crossing active in a two-pair test to have **loss at least eleven**. It is expensive or has two cost-four endpoints and at least six tips. See [Pairs §6](Pairs.md).
* In any matching at most **five** pairs have loss nine, and at most **three** in one neighbourhood. Thus a maximum expensive matching has at least $\lceil6s/(2C+11)\rceil-5$ edges of loss at least ten. [Pairs §4](Pairs.md) limits losses at most ten to 24 pairs, or 15 if any nine occurs.
* The local surcharge is sharp. [Pairs §5](Pairs.md) gives two pairs of loss nine with four costs of five and one crossing of multiplicity five. They need nineteen deletions even intrinsically. Every edge has at least three tips, the triangle component spans, and every link is connected and nonbipartite. The example does not impose minimum marks or the order of a first failure.

## Why the incidence hypotheses apply

A partial signing labels marked edges $+, -, 0$ and requires both nonzero signs in each touched triangle. Erasing the positive edges makes every negative edge bare, preserves old bare edges and pays for every lost triangle inside that triple. A nonempty such signing contradicts minimum marks. Thus every triangle-by-edge matrix with positive incidence entries has full column rank, since signs of a nonzero kernel vector would split all touched rows. This also explains link nonbipartiteness and unsignability. No induced remainder is assumed optimal.

Let $\Gamma(U)$ be the triangles incident to a marked family $U$. Rank implies $|\Gamma(U)|\ge|U|$. For closed $A$, $P-D=3(|\Gamma(A)|-|A|)$. The sink theorem of 82 gives $P\ge D+3$ for $D\le11$, so $V>0$ even with no doubles. The weaker fact needed for strictness at $D=0$ follows just from the source result. [Columns §1](Columns.md) retains $4(P-D)$ in 83 (5) with these exact columns and gives the correction for different columns.

For the source argument, equality gives a square matrix. All perfect matchings have the same permutation sign, since weighting a single matching predominantly and interpolating between two opposite signs would contradict rank. Contract one matching and direct other incidences from row to column. Reopen each strongly connected block. Its internal edges lie in perfect matchings by directed cycle switches, and its matchings extend by the fixed matching outside. A source keeps every incidence of its columns, a sink every incidence of its rows. Minimum degree two on the original columns prevents a one-pair source. A degree-one contact inside a larger block would force that edge and rule out other contacts at its mate, impossible by connected matching coverage. This gives the input to [Wheel §1](Wheel.md), which specifies the reduction to simple Pfaffian braces and the precise external input. The order and matching tests use no classification except when invoking strict surplus for the all-triple case.

## First unresolved implication and hand-off to 111

At $C\ge13$ the inequalities allow large $k_x$ and a large expensive matching. We have no proof that some star, joint hit or other deletion then costs at most its actual gap. The four-cycle result charges a surviving defect. It does not assert that the two tips alone hit all records. At twelve a hypothetical minimum-marked failure must have a vertex incident only to bare edges or isolated. The proof of the order bound uses the marked-neighbour hypothesis on all vertices.

For 111, use the three edges in one link from [Pairs](Pairs.md). At two losses of nine a single active crossing must have at least five tips. When exactly five, the two rows meet only in the hub and the two crossing endpoints, and all four other tips must be unpaid. Try to force a saving there from minimum marks, or use the third pair to rule out the price-eleven crossing in §6. For larger rows the first missing step is to bound the actual common deletion below the payment threshold, allowing supports of link edges to disappear after the union. The model in §5 explains why thickness and the two individual prices alone cannot do this.

[Checks and sources](Checks.md) separates paper proofs, finite controls and the Lean result and records the pinned inputs.
