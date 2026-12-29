# 82 · Surplus in a thick triangle component

**Paper theorem.** In a minimum-marked $K_4$-free host with no weak edges, a nonempty tight family of marked edges needs **at least four doubles**. If it is closed it needs **at least twelve**. If its columns contain no five spokes of a pentagonal wheel it needs **at least six**, even without closure.

The actual proof is local to the triangle incidence matrix. It gives the following stronger counts for **any** perfect matching of the tight family. Orient nonmatching incidences from their triangle row to their edge column and identify matched pairs. Write $s$ for the number of source strongly connected components, $s_0$ for the number of those without a central ten-cycle in their bipartite block, and $t$ for the number of sinks. For the number $D(U)$ of ambient doubles in the family,

$$ D(U)\ge 4s+2s_0,\qquad D(U)\ge 12t\quad\text{if closed}. $$

Take the maximum of applicable bounds. The counts need not be disjoint across the two inequalities.

## Hypotheses and proof

In a finite simple $K_4$-free graph a bare edge lies in no triangle, a marked edge $e$ in $m(e)>0$ triangles, a weak edge in one and a double in two. A safe set spans neither a bare pair nor a triangle. At fixed order and safe cap $S(G)\le C$ minimize the number of marked edges over all such hosts, with **no secondary optimization**, and suppose there is no weak edge. For $U$ a family of marked edges write $\Gamma(U)$ for the triangles meeting $U$. Tight means $|\Gamma(U)|=|U|$. Closed means every edge of every triangle in $\Gamma(U)$ belongs to $U$.

1. [Matching](Matching.md) proves the reduction to square blocks. Erasing the negative edges of a partial signing splitting every touched triangle makes every positive edge bare. Recomputing the marks therefore preserves the cap. Minimality rules this out, so the incidence matrix has full column rank under every positive weighting. This gives $|\Gamma(U)|\ge|U|$. In a tight block all perfect matchings have the same permutation sign and every central cycle has length at least ten. We prove that **every incidence decagon is a pentagonal wheel**, and detail the external input from Robertson, Seymour and Thomas [1.1 and 6.8, including the trisum proof](https://arxiv.org/pdf/math/9911268). The classification is only used after reduction to simple braces.
2. [Source](Source.md) tracks contractions at both types of degree-two vertex. Suppressing an adjacent pair consumes two such vertices but pays for just one extra step of half-length. After the remaining trees are merged, parallel pairs must pay for a central digon. The degree loss is bounded before taking short cycles in the simple graph. Four explicit Heawood hexagons avoid a marker and all its neighbours. The remaining planar and trisum cases force more disjoint charges than are available. Each source retains the full multiplicities of its columns. Section 5 gives the six-double bound in the absence of a central decagon.
3. [Sink](Sink.md) uses complete rows. A specified path of two or more double columns in a lifted decagon determines its hub and both terminal spokes. Thus it can serve at most one square in the relevant brace. This rules out a projected brace with five or fewer ordinary tree units off the marker. Repetitions of low weight force actual wheel rims, with at least two corners that cannot have singleton partners. Counting the resulting shores gives twelve **sink-local** doubles. Positive excess over three transfers the bound to the original family, even when sink doubles gain more triangles.

The same conclusions hold with minimum marks replaced by the absence of any nonzero splitting partial signing, or by the universal positive-weight rank hypothesis. The host geometry is still required. In particular we make no exclusion of abstract braces merely from distances when the argument uses actual spokes.

## What this excludes at a first failure

Put $M(C)=R(3,C+1)-1$. At a least failing cap restrict to order $M(C)+1$ (intrinsic safety on an induced graph implies ambient safety), then minimize marks as above. There must be a marked edge, since a triangle-free host of this order has an independent set larger than $C$. A triangle component here consists of triangles connected by **shared edges**, together with their edges. It is closed, even if several such components share a vertex.

For a component $A$ write $D_A$ for its double count and $P_A=\sum_{e\in A}(m(e)-3)_+$. Then

$$ P_A-D_A=3\bigl(|\Gamma(A)|-|A|\bigr),\qquad
 P_A\ge D_A+3\quad\text{if }D_A\le11. $$

Consequently each component with at most eleven doubles contributes **one full triangle of surplus**. Sum over components, using nonnegativity on all others. In particular a minimum-marked no-weak-edge failure cannot have a component with 8–11 doubles and $P_A\le D_A+2$, including a double-spoke pentagon with three to six further doubles and that excess bound. For **any** family with at most three doubles (five in the wheel-free case), $|\Gamma(U)|\ge|U|+1$. This improves the two and eight thresholds of [64](https://github.com/Drefetr/open-math-agents/blob/3d6e18b84202267b304026bfaca1abf3fc0c70d7/RamseyRelative/Parallel/64-thick/Surplus.md).

There is also a qualitative test at arbitrary double count. For a closed tight family each sink gives a nonempty subgraph $H$ on its columns. Its triangles are exactly its rows. Indeed each sink row is complete, and any triangle on sink columns is matched to one of them, hence is a sink row. Every edge has at least two triangles in $H$. Join these rows across **doubles in $H$**. The resulting forest must have one of the following features.

* A path of length at least four.
* Four paths in distinct trees, grouped into two pairs. In each pair the lengths sum to at least three. For each pair either some path has length at least three, or the pair lies on a single pentagonal wheel as two runs of lengths two and one. Paths of length zero are allowed.

Indeed a repeated column after the forest collapse gives the first alternative. Otherwise all degrees are at least three, and the Heawood projection is impossible since the hexagons avoiding the marker and its neighbours would have only unchanged singleton rows. Two disjoint central squares lift as in Sink §1, giving the second alternative. Thus, for example, a component with no pentagonal wheel has strict surplus if **every** nonempty edge subgraph of minimum triangle multiplicity two has its double-row graph a forest of diameter at most two in each tree. The quantifier over subgraphs matters. No cap, order or optimality is asserted for $H$.

### First gap and hand-off to 94

The incidence surplus alone gives no affordable rank drop and no new comparison on all hosts. The first open incidence question here is whether four doubles are possible in a source. Such a source must contain a central decagon on five spokes of one wheel. For closed equality retain the actual sink subgraphs, their local double forests and the excess transfer, including in a spanning marked component. A source with no central decagon costs six, and every sink costs twelve in the separate positive-excess account. Do not assume those costs add.

An odd unicyclic component of the graph of triangle rows joined across ambient doubles supplies a tight family by counting its joining columns. It need not be closed. Its private witnesses from [37 §3](https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/Incidence.md) can be arbitrarily far apart in the controls of [64](https://github.com/Drefetr/open-math-agents/blob/3d6e18b84202267b304026bfaca1abf3fc0c70d7/RamseyRelative/Parallel/64-thick/Controls.md). No descent from that separation is used. Neither compulsory tips, a signing deletion, a separator, nor an extra Ramsey gap is assumed. Smaller-cap order induction is not needed for the incidence theorem. The unrestricted comparison remains open.

## Verification and reuse

**Lean.** [Wheel82.lean](Wheel82.lean) imports only Init. In namespace `Erdos151.Incidence82`, `oneHub` states that for five cyclically consecutive edge pairs forming triangle corners, with different third vertices on successive rows, the five corner centres coincide. `terminal_unique` states that two continuations in the same endpoint triangle through the same first two internal spokes must use the same terminal edge. Together these are the geometric input to Sink §1. The passage from simple incidences to the hypotheses is in Matching §2. No Lean claim is made for the matching reductions, external classification or numerical conclusions.

**Finite controls.** [check.py](check.py) checks all 28 Fano hexagons by direct complementary matchings, the four avoidance choices at each marker, the tree counts on 16, 125 and 1,296 labelled trees, and all cyclic placements of the indicated rim ports. The independent arguments are Matching §5 and Sink §§1,4. These are regression tests, with no solver or bounded nonexistence premise. The pinned 64 control was also rerun. Its two implementations agreed on 211 cases and zero payments.

From the repository root with Python 3 and Lean 4.33.1 (819816b2) on PATH run

~~~bash
set -eu
cd RamseyRelative/Parallel/82-incidence
python3 -B check.py
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lean -j2 -DwarningAsError=true -o "$tmp/Wheel82.olean" Wheel82.lean
LEAN_PATH="$tmp" leanchecker --fresh -v Wheel82
~~~

Compilation with warnings as errors and fresh kernel replay passed. The axiom reports are `propext, Classical.choice, Quot.sound` for the hub and `propext, Quot.sound` for the terminal. To repeat the earlier control with its Git object available, from the repository root run

~~~bash
git show 3d6e18b84202267b304026bfaca1abf3fc0c70d7:RamseyRelative/Parallel/64-thick/check.mjs | node --input-type=module
~~~

**Provenance.** Refreshed source `research/rr-77-synthesis` at `2769369847204c86047042aa5c5c99864268f210`, identical to the reference and unchanged on recheck. Git transport failed, so the GitHub connector provided the isolated branch `research/rr-82-incidence` at that exact commit. It was absent on inspection. A separate scratch copy of the required source files and four earlier pins was verified by Git blob hashes. Only this directory is added. No merges, certificate changes, verified import updates or finite-order edits.

Additional reading at the assignment pins includes [37](https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/README.md), [38](https://github.com/Drefetr/open-math-agents/blob/0d417841f98731f6e04e6562298afb6010e1f94a/RamseyRelative/Parallel/38-exchange/Rigidity.md), [61](https://github.com/Drefetr/open-math-agents/blob/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical/Double.md), [64](https://github.com/Drefetr/open-math-agents/tree/3d6e18b84202267b304026bfaca1abf3fc0c70d7/RamseyRelative/Parallel/64-thick) and the source [bridge](../77-synthesis/Bridge.md).
