# Erdős Problem 151 Research References

Started 30 November 2026

This log records sources for the K₄-free case of Erdős Problem 151. The conjecture asks whether every such graph on n vertices has a set of at least H(n) vertices that contains no maximal clique of size two or more. Here H(n) is the independent-set size guaranteed in every triangle-free graph on n vertices.

## Small Ramsey numbers in Lean

Mayank Kejriwal's 1 December 2026 preprint gives a kernel-checked proof of $R(3,6)=18$ using smaller Ramsey bounds, with an argument adapted from Cariolaro's proof. The upper bound supplies the size-zero ordinary-link cap in the nine-anchor argument. The released code pins Lean and Mathlib 4.36.0. The local port of its upper bound uses our existing proofs of $R(3,4)\le9$ and $R(3,5)\le14$. It checks under Lean 4.33.1 with the three standard axioms. The released repository also records formal triangle-free minimum-edge bounds. [Kejriwal, §4.2–4.3](https://arxiv.org/html/2612.04412v1#S4) · [Pinned Lean upper-bound source](https://github.com/mayankkejriwal/small-ramsey-lean/blob/8b95565298eb8dc503310ae7ba4ee92bc1373f85/SmallRamsey/RamseyR36.lean) · [Cariolaro, *On the Ramsey number R(3,6)*](https://ajc.maths.uq.edu.au/pdf/37/ajc_v37_p301.pdf) · [Local port](Order67RamseyThreeSix.lean)

The published value $R(4,5)=25$ bounds the nine-anchor residue by 24 vertices. Gauthier and Brown verified it in HOL4 through SAT-based graph gluing and a checked covering argument. The Left to Solve Lean target still lists open hypotheses. The HOL4 artifact provides a starting point for checking a comparable finite reduction in Lean. [McKay and Radziszowski](https://onlinelibrary.wiley.com/doi/10.1002/jgt.3190190304) · [Gauthier and Brown, ITP 2024](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2024.16) · [HOL4 artifact](https://github.com/barakeel/ramsey) · [Lean target](https://lefttosolve.com/p/RamseyNumbers.ramsey_number_four_five)

Walker's earlier upper bound of 28 uses subgraph-counting inequalities and rules out the largest residue order that remains after the Lean packing reduction. McKay and Radziszowski used further linear-programming constraints and graph searches to obtain the upper bound of 27. These shorter upper-bound routes can supply intermediate targets for a Lean proof. [Walker, 1971](https://doi.org/10.1016/0097-3165(71)90002-1) · [McKay and Radziszowski, 1994](https://www.cs.rit.edu/~spr/PUBL/paper29.pdf)

The complete order-24 catalogue and the later summary for $(4,5)$ graphs give computational references for the middle density inputs. The nine-anchor proof only needs weaker lower edge bounds and can use subgraph-counting inequalities wherever those reach the required thresholds. [Angeltveit and McKay, complete extremal catalogue](https://arxiv.org/abs/1703.08768) · [Angeltveit and McKay, updated data](https://doi.org/10.1002/jgt.70029) · [McKay's Ramsey graph archive](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

McKay's extremal $(4,5)$ archive contains the low-edge order-17 and order-18 graph lists. The order-17 lists contain five graphs at 41 edges and 226 at 42 edges. His separate order-12 $(3,5)$ list contains twelve graphs, including one at 20 edges and two at 21 edges. Those three candidates supply the finite extension check for a triangle-free twelve-set in a hypothetical effective-51 residue of order 17. [Extremal $(4,5)$ archive](https://users.cecs.anu.edu.au/~bdm/data/r45extreme.tar.gz) · [Order-12 $(3,5)$ graph6 data](https://users.cecs.anu.edu.au/~bdm/data/r35_12.g6)

## Diameter-two and triangle-minimal counterexamples

The upstream reduction merged on 2 December 2026. It separates two numerical Ramsey hypotheses from a graph hypothesis that combines diameter two, separator bounds, and witnesses after deletion of a triangle-supported edge. The accompanying research note gives a simultaneous deletion argument. If some triangle-supported edges receive two signs so that every triangle they touch contains both signs, deleting the first sign makes each touched triangle contain a bare edge of the second sign. Safety in the trimmed graph then transfers to the host. [Merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/171823) · [Triangle-kernel argument and exact checks](https://gist.github.com/econman-aristotle/fc16ce36d51ad51248990b8bb874bb85#file-k4-triangle-kernel-md)

The 18-vertex equality example in the same archive separates single-edge deletion from simultaneous deletion. Every individual supported-edge deletion increases its maximum safe-set size. Deleting a suitable group of four edges preserves that size and gives a triangle-free graph. The example disconfirms an unrestricted single-edge descent. [Equality example and verification](https://gist.github.com/econman-aristotle/fc16ce36d51ad51248990b8bb874bb85#file-witness18-py)

### Triangle-Ramsey subgraphs at order 67

Bikov proves that an edge-minimal $K_4$-free graph Ramsey for the triangle under two edge colors has minimum degree at least eight. Bikov and Nenov give the order lower bound of 21. The order-67 argument uses these with Goedgebeur and Radziszowski's lower bound of 334 edges in a triangle-free 67-vertex graph of independence at most thirteen. This forces a triangle-Ramsey subgraph on lows whenever the ordinary and bare edge budgets exclude the two triangle-free comparison graphs. [Bikov, Theorem 8.2](https://arxiv.org/pdf/1604.03716) · [Bikov–Nenov, Theorem 1.2](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p035.pdf) · [Goedgebeur–Radziszowski, Table 10](https://www.cs.rit.edu/~spr/PUBL/e3k12.pdf) · [Order-67 proof](<Erdos 151 Order 67 Proof.md#a-triangle-ramsey-core-lies-among-the-lows>)

## Order 53 and Ramsey data

### SanskarX10 and contributors · Partial progress on the K₄-free case of Erdős Problem 151 (2026)

The authors report a local Lean check for H(n) ≤ 12 with n ≠ 53 and H(28) ≥ 8 as a premise. The four-vertex extension excludes up to 26 vertices from the second selection, leaving as few as 27 at order 53.

[Pinned repository](<https://github.com/SanskarX10/palomar-erdos151/tree/71e8ad9a24d8239e4a28acc28155cf387be6a9dd>)  ·  [Extension lemma](<https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/Proofs/Twelve.lean#L381-L403>)

### Brendan D. McKay and Zhang Ke Min · The Value of the Ramsey Number R(3,8) (1992)

Journal of Graph Theory 16(1), 99–105. The published computation establishes R(3,8) = 28 and supplies the numerical premise used in the finite-case proof.

[Author’s copy](<https://users.cecs.anu.edu.au/~bdm/papers/McKayRamsey_R38.pdf>)

### Gunnar Brinkmann, Jan Goedgebeur and Jan-Christoph Schlage-Puchta · Ramsey Numbers R(K₃,G) for Graphs of Order 10 (2012)

Electronic Journal of Combinatorics 19(4), P36. Table 3 counts 477,142 triangle-free graphs with 27 vertices and independence number at most seven, up to isomorphism. The smallest have 85 edges. McKay hosts the graph files.

[Paper and Table 3](<https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i4p36/pdf/#page=17>)  ·  [Graph data](<https://users.cecs.anu.edu.au/~bdm/data/ramsey.html>)

### Stanisław P. Radziszowski · Small Ramsey Numbers (2026 revision)

Electronic Journal of Combinatorics, Dynamic Survey DS1, revision 18. Table Ia gives R(3,11) ≤ 50 and R(3,13) ≥ 61, so H(53) is either 11 or 12.

[Survey and Ramsey bounds](<https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf>)

### Zhengyu Li, Conor Duggan, Curtis Bright and Vijay Ganesh · Verified Certificates via SAT and Computer Algebra Systems for the Ramsey R(3,8) and R(3,9) Problems (2025)

IJCAI 2025. The paper provides independently verifiable computational certificates. The exact R(3,8) result has a separate Lean formalization target on Left to Solve.

[Certificate paper](<https://ijcai.org/proceedings/2025/0292.pdf>)  ·  [Lean target](<https://lefttosolve.com/p/RamseyNumbers.ramsey_number_three_eight>)

## Problem statements and proof methods

### Paul Erdős (1988) and Erdős, Gallai and Tuza (1992) · Original problem

The 1988 discussion introduces the clique-transversal comparison. The 1992 paper Covering the Cliques of a Graph with Vertices presents it as Problem 1. Formal Conjectures gives the exact Lean target used by Left to Solve.

[Erdős, p. 82](<https://users.renyi.hu/~p_erdos/1988-27.pdf#page=2>)  ·  [1992 paper](<https://doi.org/10.1016/0012-365X(92)90681-5>)  ·  [Lean statement](<https://lefttosolve.com/p/Erdos151.erdos_151.variants.cliqueFree_four>)

### Joret, Micek, Reed and Smid · Tight Bounds on the Clique Chromatic Number (2021)

Electronic Journal of Combinatorics 28(3), P3.51. The largest class in their clique coloring gives a set of order √(n log n) avoiding nontrivial maximal cliques.

[Paper](<https://arxiv.org/abs/2006.11353>)

### Morris, Sahasrabudhe and Verstraëte · On the Erdős–Rogers Function (2026)

July 2026 preprint. Theorem 1.1 establishes the √(n log n) scale for the largest triangle-free induced set guaranteed in a K₄-free graph. Erdős 151 asks for the exact H(n) threshold and also requires avoiding edges that lie in no triangle.

[Introduction and theorem](<https://arxiv.org/html/2607.16118#S1>)

### Bikov (2016) and Mulrenin and Van Overberghe (2026) · Edge Folkman graphs

Bikov’s Theorem 8.2 constrains low-degree neighborhoods in minimal graphs that force a monochromatic triangle in every two-coloring of the edges. The later preprint gives constructions and a 63-vertex candidate host for studying where the coloring approach breaks down.

[Bikov’s paper](<https://arxiv.org/abs/1604.03716>)  ·  [Folkman preprint, version 4](<https://arxiv.org/abs/2506.14942v4>)

### Thiele (1999), Borowiecki and colleagues (2012), and Kim (1995) · Random-order bounds

Thiele’s hypergraph independence bound and the random-order proof in The Potential of Greed for Independence underlie our local estimate. Kim’s Ramsey bound supplies the upper growth scale for H(n).

[Thiele](<https://onlinelibrary.wiley.com/doi/abs/10.1002/%28SICI%291097-0118%28199903%2930%3A3%3C213%3A%3AAID-JGT6%3E3.0.CO%3B2-Q>)  ·  [Borowiecki et al.](<https://doi.org/10.1002/jgt.20644>)  ·  [Kim](<https://doi.org/10.1002/rsa.3240070302>)

### Hefty, Horn, King and Pfender · Improving R(3,k) in just two bites (2026 revision)

Version 3 proves $R(3,k)\ge(1/2+o(1))k^2/\log k$. Together with Shearer’s upper bound, reproduced in §5 of the short proof by Harris and colleagues, this gives the current leading-constant bracket for $H(n)$. The inversion is useful for keeping the $H$ and Ramsey bounds in the correct direction.

[Ramsey lower bound](https://arxiv.org/abs/2510.19718v3) · [Proof of Shearer’s upper bound](https://arxiv.org/html/2609.01782v1#S5) · [Erdős 165](https://www.erdosproblems.com/165)

### OpenAI · A logarithmic independence bound for clique-free graphs (2026)

Theorem 1.1 gives $\alpha(G)\ge c_r n\log d/d$ for fixed $r\ge4$, $K_r$-free $G$ and average degree $d\ge2$. With the open-neighborhood bound this gives the correct growth rate for the Erdős 151 extremal quantity. The release documents a Lean formalization of the theorem.

[Paper and source](https://github.com/openai/math/tree/main/preprints/A-Logarithmic-Independence-Bound-for-Clique-Free-Graphs-September-25-2026) · [Lean scope](https://github.com/openai/math/blob/main/lean/docs/184.md)

### Paul Seymour · On the two-colouring of hypergraphs (1974)

A minimal non-two-colorable hypergraph has at least as many edges as vertices occurring in edges. On the triangle constraints of an edge-minimal Ramsey core, this forces at least as many triangles as graph edges.

[Paper](https://doi.org/10.1093/qmath/25.1.303)

### Sam Mattheus and Jacques Verstraete · The asymptotics of r(4,t) (2024)

The lower bound on $r(4,t)$ supplies $K_4$-free graphs whose independent sets are asymptotically smaller than $H(n)$. These are controls for any proof that tries to choose an ordinary independent set of size $H(n)$ in the host.

[Annals of Mathematics](https://annals.math.princeton.edu/2024/199-2/p08)

## Related Lean results

### Ramsey values and the 28-vertex upper bound

Left to Solve accepted the exact Lean proof of $R(3,7)=23$ on 27 November 2026. The merged reduction for $R(3,8)=28$ certifies a triangle-free 27-vertex witness with no independent eight-set. The proof of $R(3,7)\le23$ fills one reduction hypothesis. The remaining upper-bound step rules out vertex extensions of the critical 27-vertex graphs. The published SAT+CAS certificates for $R(3,8)$ and $R(3,9)$ offer a separate verification route.

[Exact proof of R(3,7)](https://github.com/lefttosolve2/open-math-agents/pull/6274) · [27-vertex witness and reduction](https://github.com/lefttosolve2/open-math-agents/pull/1730) · [Discharged Ramsey hypothesis](https://github.com/lefttosolve2/open-math-agents/pull/8734) · [SAT+CAS paper](https://ijcai.org/proceedings/2025/0292.pdf)

### Lean proofs of both asymptotic bounds for Erdős 165

Left to Solve has merged the Shearer upper bound and the Hefty–Horn–King–Pfender lower bound. They bound the leading constant for $R(3,k)$ between $1/2$ and $1$. Determining an exact asymptotic remains open.

[Shearer upper bound](https://github.com/lefttosolve2/open-math-agents/pull/647) · [Two-bites lower bound](https://github.com/lefttosolve2/open-math-agents/pull/26860) · [Erdős 165](https://www.erdosproblems.com/165)

### Clique transversals and the order-of-growth bound

The public Lean file for Erdős 610 contains the color-class transfer and the triangle-free correspondence between clique transversals and vertex covers. Its asymptotic theorem uses declarations for Joret–Micek–Reed–Smid and Kim whose proofs are left as `sorry` in that file.

[Erdős 610 note](https://www.ulam.ai/research/erdos610.pdf) · [Lean source](https://www.ulam.ai/research/erdos610.lean)

### Arbitrary anchor deletion and finite cases

The November formalization already contains `free_set_deletion`, a general anchor lemma under explicit deletion and independent-neighborhood hypotheses. The merged proof of a separate Left to Solve reduction contains `good_iff_free` for the bare-edge and triangle characterization, `good_insert_iff` for single-vertex eligibility, and `good_pair` for inserting a compatible pair. These are reusable ingredients for the arbitrary-candidate comparison. The original four-anchor deletion leaves a gap at order 53 in that proof. The incidence-rank proof below covers this order.

[Anchor lemmas in Twelve.lean](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/Proofs/Twelve.lean#L351-L403) · [Characterization and insertion lemmas](https://github.com/lefttosolve2/open-math-agents/pull/45925) · [Finite hypergraph definitions at the pin](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean) · [Left to Solve reductions](https://lefttosolve.com/p/Erdos151.erdos_151.variants.cliqueFree_four#reductions)

### Threshold 12 and the next finite case

Exten298’s archive gives the exact, standalone Lean theorem `Erdos151.cliqueFree_four_of_H_eq_twelve`. I inspected the theorem and its bundled local checker verdict. It uses only the standard axioms and covers every order with $H(n)=12$. The project also merged the 53–55 branch. With the checked lower thresholds, this settles the comparison at order 53 and, using $R(3,13)\ge61$, at all orders through 60. The exact value of $H(53)$ remains either 11 or 12. A written proof throughout $H(n)=13$ is available for review. A merged Lean result covers that threshold at orders 66 and higher, and the smaller-order work includes local proofs and reductions.

[Threshold-12 source and verdicts](https://github.com/lefttosolve2/open-math-agents/pull/46596) · [Thresholds 10 and 11](https://github.com/lefttosolve2/open-math-agents/pull/9753) · [Threshold-13 proof discussion](https://github.com/lefttosolve2/open-math-agents/pull/20460) · [Threshold 13 at orders 66 and higher](https://github.com/lefttosolve2/open-math-agents/pull/66089) · [60-vertex Ramsey witness](https://arxiv.org/abs/2603.09172v5)

### Lean frontier at threshold 13

The 60-vertex triangle-free Ramsey witness has a merged Lean proof, giving `R313.H_le_of_le_60`. The merged continuation at $n\ge65$ uses the degree-eight coloring theorem, whose open pull request reports a checker pass. The order-64 split merged on 1 December. Its PR records local checker passes for both leaves and says upstream resource-limit checks for those leaves are pending. The first remaining branch without an assembled Lean proof is $61\le n<64$ under $H(n)=13$. [Merged Ramsey witness](https://github.com/lefttosolve2/open-math-agents/blob/b22320b44a722a2db67e625984034809c75c11da/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R3.H2.lean) · [Order 65 reduction](https://github.com/lefttosolve2/open-math-agents/pull/67422) · [Degree-eight coloring](https://github.com/lefttosolve2/open-math-agents/pull/96830) · [Order 64 split](https://github.com/lefttosolve2/open-math-agents/pull/96816)

### Ed721 and Exten298 · Written threshold-13 arguments

Ed721 uses star deletion, a census of 32-vertex remainders with two prescribed roots, and core discharging. The two-root computation can use the 191 order-22 triangle-free graphs of independence number at most six from the Radziszowski–Kreher classification. Certifying coverage of those bases is a dependency of a premise-free Lean proof. The separate Exten298 argument handles the small orders by weighted pivots in an extremal diameter-two host and a local computation for one order-61 branch. [Order 61](https://github.com/Ed721/open-math-agents/blob/0781b4deaaf7531df90c2eb75ea61ff24f86e6fa/research/erdos151/Order61.md) · [Orders 62 and 63](https://github.com/Ed721/open-math-agents/blob/0781b4deaaf7531df90c2eb75ea61ff24f86e6fa/research/erdos151/Orders62and63.md) · [Rooted census](https://github.com/Ed721/open-math-agents/blob/0781b4deaaf7531df90c2eb75ea61ff24f86e6fa/research/erdos151/Census32.md) · [Radziszowski–Kreher catalogue paper](https://combinatorialpress.com/jcmcc-articles/volume-004/on-3k-ramsey-graphs-theoretical-and-computational-results/) · [Exten298 proof archive](https://github.com/user-attachments/files/35560928/Erdos151-threshold13-Exten298.zip)

The 30 November Ed721 handoff reports written proofs with external finite replays through order 66 and for the $H(n)=14$ branch from order 72 onward. The first remaining unrestricted case in that written program is order 67. The handoff also records a Lean certificate for a 66-vertex triangle-free graph with independence number 13. The first threshold-13 cases still awaiting end-to-end Lean assembly are orders 61–63. [Pinned research handoff](https://github.com/Ed721/open-math-agents/blob/8c4952e8c7c9491a5db3fcabafb497442c21727d/research/erdos151/handoff/README.md) · [Merged order-64 split](https://github.com/lefttosolve2/open-math-agents/pull/96816)

### Left to Solve R3.H2 neighborhood reduction

The checked R3 reduction leaves a case with maximum degree below $H(n)$, no applicable small clique-preserving deletion, and an induced core in which each vertex has a link component that cannot be made bipartite by deleting at most one edge. The registered R3.H2.R1 split has a proved threshold-$9$-through-$12$ step and an open step for $H(n)\ge13$. This gives a route for using a future order-67 safe-set theorem in an upstream subgoal under explicit core assumptions. A second R3.H2 split has merged as PR 171823. [Registered R3.H2 statement and R1 split](https://lefttosolve.com/p/Erdos151.erdos_151.variants.cliqueFree_four.R3.H2) · [Merged R3.H2.R2 split](https://github.com/lefttosolve2/open-math-agents/pull/171823)

The merged R2.H2.R2.H2.R1.H2.R3.H4.R1 split treats thresholds $H(n)\ge14$ using the ordinary degree plus the number of incident bare edges. Its second step retains the upper bound on ordinary degree and the edge in at least three triangles. It also requires a bare edge and a weighted-degree bound involving edges in each vertex link. The order-67 safe-set target would imply the $n=67$, $H(n)=14$ instance of this registered step. [Merged threshold-14 split](https://github.com/lefttosolve2/open-math-agents/pull/136371) · [Exact second step](https://lefttosolve.com/p/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R3.H4.R1.H2/agent.txt)

### Folkman existence in Lean

The Lean formalization of Erdős 582 supplies a $K_4$-free graph in which every edge two-coloring has a monochromatic triangle. This obstructs the universal spanning triangle-free comparison that preserves every independent set on the same vertices.

[Lean proof of Folkman existence](https://github.com/plby/lean-proofs/blob/1d7b3f00780b85ed0462e79a1cd5650ee9055655/src/v4.29.1/ErdosProblems/Erdos582.lean)

## Workspace notes

### NeighborhoodAugmentation.lean and LocalOrderBound.md

The files alongside this log contain our Lean-checked neighborhood comparison and the written local-order bound. Encoding pairwise triangle conflicts in a comparison graph remains a possible way to reuse the neighborhood argument at higher thresholds.

[Earlier insertion criterion](<https://github.com/lefttosolve2/open-math-agents/pull/45925>)

### Proof roadmap

The roadmap tracks the exact target, the bounds, the order-53 test, the limits of several proof strategies, and the Lean obligations.

[Proof roadmap](<Erdos 151 Proof Roadmap.md>)

### Rooted coloring and the 33- and 34-vertex residuals

The Lean replay checked the prescribed-root coloring lemma for finite $K_4$-free graphs of maximum degree eight and at most 28 edges. The proof peels low-degree nonneighbors, colors the terminal graph by a cut, and restores the deleted spokes using the seven-neighbor certificate from the merged reduction. The original 33- and 34-vertex argument used the density bounds of 118 and 129 for triangle-free graphs with no independent nine-set. [Rooted coloring and replay instructions](<Erdos 151 Research Results.md#rooted-coloring-for-at-most-28-edges>) · [Certified Lean result](RootedColoringCertified.lean) · [Goedgebeur–Radziszowski, Table 4](https://www.cs.rit.edu/~spr/PUBL/e3k12.pdf#page=11)

### Core exclusion using comparison degrees

The new Lean proof removes the Ramsey density premises for residual order $n\ge r+5$, assuming $R(3,8)\le r$. Counting degrees in both comparisons bounds the nonbare degree by six. Rooted coloring then forces at least five ambient bare neighbors in the residual, excluding core vertices of degree at least eight when the ambient degree is at most twelve. The degree-eight coloring proof was replayed from its pinned source. The upper bound $R(3,8)\le28$ has published SAT+CAS verification and remains an explicit input to the Lean theorem. [Certified exclusion](ResidualCoreExclusionCertified.lean) · [Residual core exclusion and replay](<Erdos 151 Research Results.md#residual-core-exclusion>) · [Degree-eight proof](https://github.com/lefttosolve2/open-math-agents/pull/96830) · [SAT+CAS certificates](https://www.ijcai.org/proceedings/2025/0292.pdf)

### Order 67 with two high bare degrees

The reviewed local written proof extends the community's single-exception argument. With the same packing and catalogue inputs, any order-67 counterexample to a safe 14-set has at least three vertices of bare degree six or more. The new verifier checks the two-high reduction using two profile enumerations and McKay's complete extreme rows. [New proof](<Erdos 151 Order 67 Proof.md>) · [Verifier](Order67PackingCheck.py) · [Pinned predecessor](https://github.com/Ed721/open-math-agents/blob/8c4952e8c7c9491a5db3fcabafb497442c21727d/research/erdos151/handoff/ed151-unique-high/README.md)

### Order 67 with three high bare degrees

The refined packing bounds are effective sum at least 57 for every maximum ten-set and at least 47 for a maximum nine-set maximizing its residual. The checked $(4,4)$ catalogue minima are 26 edges at order 12 and 33 at order 13. With exactly three highs these bounds force ordinary independence nine and exclude a triangle among the highs. [Proof](<Erdos 151 Order 67 Proof.md#exactly-three-high-vertices>) · [Verifier](Order67ThreeHighCheck.py) · [McKay catalogue](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

The subsequent saturated-group bound closes all three remaining high graphs. Given the published packing and catalogue inputs, an order-67 counterexample must have at least four vertices of bare degree at least six. The new replay checks effective sum at least 47 for any maximum nine-set and at least 48 for a residual maximizer avoiding a fixed set of at most 13 vertices. [Three-high closure](<Erdos 151 Order 67 Proof.md#closing-the-three-high-case>) · [Replay](Order67SaturatedCheck.py)

### Further order-67 packing bounds

McKay's complete $(4,4)$ catalogues at orders nine through fifteen give minimum edge counts 9, 14, 19, 26, 33, 41 and 50. The ten-anchor verifier checks the pinned files and uses the eight order-twelve graphs with 26 edges to exclude the last effective-budget-62 profile. The separate eleven-anchor replay generates its small residual graphs directly. These checks support effective lower bounds 51, 63 and 74 at nine, ten and eleven anchors. The written order-67 proof now excludes counterexamples with up to eleven highs. The eleven-high independence-nine proof uses the effective floor of 52. [Complete Ramsey catalogues](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html#r44) · [Ten-anchor verifier](Order67TenAnchorCheck.py) · [Eleven-anchor verifier](Order67ElevenAnchorCheck.py) · [Written case proof](<Erdos 151 Order 67 Proof.md>)

The new unconditional effective floor for nine anchors is 52. The verifier uses the complete $(4,4)$ graphs at orders 14 through 16 and nine rows from the extreme $(4,5)$ archive. The proof treats the two edge counts absent from the archive by an induced-component argument and a one-edge augmentation of the complete $(19,58)$ row. [Written bound](<Erdos 151 Order 67 Proof.md#the-effective-nine-anchor-bound-of-52>) · [Verifier](Order67NineAnchor52Check.py) · [Ramsey catalogues](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)
