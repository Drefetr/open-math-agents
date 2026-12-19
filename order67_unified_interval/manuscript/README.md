# The order-67 case of the K₄-free variant of Erdős 151

**A conditional computer-assisted proof and a route to formal verification**

Research snapshot `ccec556ccccc8a97c5959b612277de6b773c6dda` · 20 December 2026

## Abstract

The obstruction studied here is a K₄-free graph on 67 vertices with no safe fourteen-set whose triangle edges cannot be coloured red and blue without a monochromatic triangle. We reduce the graph while preserving all its minimal colouring obstructions. An earlier projection leaves 224,415 integer possibilities, indexed by a record and an excess value. Eight successive filters leave 89,777 possibilities at six high counts. We give the argument eliminating each slice and reconcile all the certificates in one partition. In the last case, 39 highs, every minimal obstruction needs at least 127 edges in a set admitting at most 126 marked edges.

The conclusion depends on the graph lemmas, catalogue completeness and placement bounds identified below. The accompanying checker verifies the projection transitions and terminal accounting. Individual proof drivers verify the local calculations. Neither check establishes all the graph-to-table implications in Lean. Sections 1–7 give the argument, §8 specifies the outstanding formal obligations and §9 gives reproduction instructions.

## 1. Statement and the two colouring cases

Use $H(n)$ for the minimum independence number of a triangle-free graph on $n$ vertices. Use $h$ for a count of vertices in one particular host. These quantities play different roles.

**Theorem, conditional on the inputs in §§3–6.** Let $G$ be K₄-free on 67 vertices. If every safe set has size at most 13, the marked graph of $G$ has a good colouring. Consequently $G$ has a safe set of size at least $\min(14,H(67))$. In particular, if $H(67)=14$ then its clique transversal number is at most $53=67-H(67)$.

An edge is *bare* if no triangle contains it, and *marked* otherwise. A safe set contains neither a bare edge nor a triangle. In a K₄-free graph the inclusion-maximal cliques of size at least two are precisely those edges and triangles. Hence complementation takes safe sets to clique transversals and conversely. See [the Lean equivalence](../../Order67Reduction.lean).

A good colouring assigns one of two colours to each marked edge and splits every triangle. Retain the bare edges and the red marked edges. Any triangle in this comparison would consist entirely of red marked edges. An independent set in the comparison avoids every bare edge and misses at least one vertex of each triangle, since every triangle contains red. Thus the comparison is triangle-free and its independent sets are safe. The same holds for blue. See [the existing comparison construction](../../Order67G11Colour.lean).

If the safe cap fails, we already have fourteen vertices. If it holds, the first assertion supplies the colouring and the comparison supplies $H(67)$ vertices. This proves the consequence. In particular the argument does not determine $H(67)$, prove an unconditional safe fourteen in the colourable case, or settle the conjecture at other orders.

## 2. Reduction of a hypothetical counterexample

Assume the safe cap and failure of good colourability. Every neighbourhood is safe. A triangle there would extend to a K₄, and two adjacent neighbours already have a common neighbour. Hence the maximum degree is at most 13. Write $b(v)$ for bare degree. A vertex is high when $b(v)\ge6$, low otherwise.

Choose an edge-minimal noncolourable marked subgraph $Q$ and disregard its isolates. Every edge belongs to at least two triangles of $Q$, since otherwise a colouring after removing it extends by choosing a colour at that edge. In fact every positive degree in $Q$ is at least eight. Here is the [link argument](../critical_transfer/Sender.md) in full.

Suppose the link at $v$ has at most seven vertices. It is triangle-free by K₄-freeness. It has a bipartition with at most one edge inside the parts. To see this, choose a maximum-degree vertex $z$ of the link. If its degree is at least four, put its independent neighbourhood on one side and the rest on the other. Besides $z$ the latter side has at most two vertices, both nonadjacent to $z$. At maximum degree three there are at most three such vertices. If they span two edges they form a path. Move its middle vertex to the neighbourhood side, where it has at most one neighbour. At maximum degree at most two the components are paths and cycles, with at most one odd cycle since each odd cycle needs at least five vertices. Alternating the parts suffices.

Take a good colouring after deleting $v$. Colour all spokes to one part red and to the other blue. If there is an internal edge, orient the colours so the spokes to its part have the opposite colour from that edge. This restores $v$, a contradiction. Consequently all witness vertices are low, since $8+6>13$.

### Signing

A partial signing assigns signs to a nonempty subset of the marked edges. It is admissible if every triangle touching the subset contains both signs. No signed edge can belong to any minimal witness. Indeed, for a witness meeting the subset, colour the proper subgraph of its unsigned edges by minimality and use the signs on the remaining edges. Every triangle is then split.

Delete all negative edges. At least one exists because a signed edge lies in a triangle. Old bare edges persist. Each destroyed triangle retains a positive edge, and **every** triangle through that edge had a negative edge. The retained edge is now bare. Therefore a set safe afterwards was safe beforehand. Witnesses retain their edges and the triangles certifying that those edges remain marked. The marked graph only shrinks, so any new minimal witness was already a minimal witness in the old marked graph. Iterate by strict edge descent.

### Completion

Add edges between nonadjacent vertices without a common neighbour until no such pair remains. Each addition is bare, creates no triangle and leaves the marked graph and admissible signings unchanged. The safe cap persists. This second process terminates by a strict decrease in missing edges. In the resulting host every pair is at distance at most two. Counting vertices within two steps of $v$ gives $66\le13d(v)$, so $6\le d(v)\le13$.

Write $h_0$ for the original high count and $h$ for the reduced one. Bare degrees never decrease, so $h_0\le h$. No equality is needed. From here onwards degrees and labels refer to the reduced host. When restricting to a subset, **inherit these labels** even if the last triangle through a marked edge disappears. This is different from the deliberate relabelling after signing. See [MiddleAudit](../integration/MiddleAudit.md).

## 3. Entering the finite range without circular reasoning

The following are imported results. Their hypotheses matter before the later, stronger embedded-witness bounds can be used.

| Input | Application |
|---|---|
| [Through 25](../../Order67G11TwentyFive.lean) and [through 29](../../Order67G11LowerFrontier.md) | The original capped graph must have at least 30 highs. The first source has a Lean endpoint. The later extensions use finite comparisons. |
| [Through 32](../../order67_lower33/README.md) | In the noncolourable case the successive lower exclusions at 30, 31 and 32 yield $h_0\ge33$. |
| [46](../../order67_exclude46/Order67Exclude46.md), [45](../../order67_exchange45/Order67Exclude45.md), [44](../../order67_exclude44/Order67Finish44.md) | Apply the upper chain to the **completed** capped noncolourable host to obtain $h\le43$. Applying it just to the original would not suffice. |
| [Embedded order 25](../critical_transfer/RoundTwo.md) | Now $33\le h\le43$. Every witness uses at least 25 lows, so $h\le42$. |
| [Omission](../integration/Omission.md) and [repaired restoration](../by_high/H34/README.md) | The reduced 33 and 34 cases fail. The proof needs no backwards transfer of a lower bound on pure excess. |

For reduced 33 the width and transport tests leave six states with support 34, no marked crossing and equal excesses 18. The spanning witness exhausts the available marked edges. The simultaneous omission test uses this equality. For 34 the corrected proof retains the 140 post-Trial cells and removes both disputed collision rows. [Fourteen integer certificates](../by_high/H34/CollisionFree.md) on twelve groups force a nonnegative bare count below zero. A bare first step cannot fund a second loss already absent from the supply. Use the repaired sources even though the terminal masks did not change.

The stronger order-27 theorem below is stated on the interval 33–43. It cannot itself establish entry into that interval. The [alternative original-33 proof](../integration/round5/update/A1.md) is useful for provenance but the reduced-33 argument suffices for this step.

## 4. What the finite projection represents

Let $R$ be the edge union of **all** minimal witnesses, $A$ its support and $a=|A|$. Vertices in $A$ are active. There are $67-h-a$ inactive lows. Among highs, call those of marked degree zero pure and the others mixed. Write

$$
M=|E(Q)|,\qquad U=|E(R)|=4a+E/2,\qquad
I=|E(G_{\rm marked}[A])|=4a+e/2.
$$

For every individual witness $M\le U\le I$. The degree constraints of $Q$ do not automatically hold for the two larger graphs. Let $c$ count marked edges leaving $A$ and $u=\sum_{v\in A}(13-d(v))$. Then

$$
D=\sum_{v\in A}(5-b(v))=e+c+u.
$$

Indeed the degree sum on $A$ is $5a-D+2I+c=13a-u$. In particular $0\le E\le e\le D$. The pure excess is $X=\sum_{v\text{ pure}}\max(b(v)-9,0)$.

### Three necessary tests

**Omission.** If a witness omits $s$ vertices of $A$, each omitted vertex has union degree at least eight. Summing counts edges within the omitted set twice, and those edges number at most $\lfloor s^2/3\rfloor$ by Turán. Thus

$$
U\ge M+8s-\lfloor s^2/3\rfloor.
$$

**Deletion.** Delete a maximum-weight active vertex, with weight $d+b$ in the current labelled remainder, and recompute the critical union. Stop at the first colourable remainder. Let $j$ be the run length. Just before the last deletion a witness still exists and avoids at least $j-1$ original active vertices. A witness order floor $q$ implies $j\le a-q+1$. In particular if all witnesses span $A$, deleting any one active vertex is terminal. The [cut identity](../integration/Cut.lean) allows union edges among surviving vertices to disappear as well.

**Comparison.** On the terminal remainder both colour comparisons of §1 have independence at most 13. In a comparison with $n$ vertices and $m$ edges, deleting the closed neighbourhood of a vertex of degree $i$ leaves independence at most 12. Its neighbours are independent, so the sum of their degrees counts the removed edges exactly. If $T_{12}(t)$ is an imported edge floor for triangle-free graphs of independence at most 12, summing over centres gives

$$
\sum_v \big[2d_v^2+2T_{12}(n-1-d_v)-nd_v\big]\le0.
$$

Here $d_v$ is comparison degree. This inequality and its integer linear combinations bound the width available after a deletion run. See [comparison floors](../../order67_lower/Order67LowerFloors.md), [the incidence argument](../integration/Proof.md) and [joint constraints](../integration/JointProof.md). The published finite Ramsey tables behind these floors remain separate dependencies.

### Coverage principle

A key is $(h,a,E,D,e,j)$. Bit $X$ of its integer mask represents **one possible value** of $X$. Extremal columns do not fill gaps. For each real host, choose its witnesses, one legal greedy history and its actual common placement of exterior incidences. Every necessary condition must hold for those same choices. If the enumeration relaxes the choices, it must contain the actual one. Removing a bit requires eliminating **all** its refinements. Combining separately feasible margins does not establish a joint placement.

The [Round 5 input ledger](../integration/round5/Dependencies.md) and [five-stream join](../integration/round5/update/Dependencies.md) specify the earlier link, Hall, pure-contact, deletion and common-placement tests. Their graph coverage and historical catalogues are explicit inputs to this manuscript. The [updated projection](../integration/round5/update/README.md) is the first table of the mechanical reconciliation below.

## 5. The projection from Round 5 to Round 17

The source for this section is the historical tree at `1a9cb153674c52b2dcffd1f548fa3be8e15a7915`. The live branch includes only parts of that development. [Round17.bundle](Round17.bundle) preserves the missing history incrementally. Each named transition is implemented by the corresponding archived directory's `Impact.py`. Each row below gives the surviving counts **after** the indicated step.

| Stage | New necessary condition used by the filter | Keys | Pairs | Pairs removed |
|---|---|---:|---:|---:|
| Round 5 update | Reduced host with 35–42 highs | 19,671 | 224,415 | — |
| hall/edge109/closure | No support of size 25 | 19,500 | 220,328 | 4,087 |
| Round 9 | At order 26, $M\ge115$ | 18,728 | 207,059 | 13,269 |
| Round 10 | At order 26, $M\ge116$ | 18,141 | 197,626 | 9,433 |
| Round 12 | At order 26, $M\ge117$ | 17,622 | 188,834 | 8,792 |
| Round 13 | Witness order at least 27 and $j\le a-26$ | 15,549 | 161,365 | 27,469 |
| Round 14 | At order 27, $M\ge124$ and omission constraints | 10,001 | 92,057 | 69,308 |
| Round 15 | At order 27, $M\ge125$ and omission constraints | 9,797 | 89,903 | 2,154 |
| Round 17 | At 40 highs, exclude $e=38$ and $(e,D)=(36,39)$ | 9,792 | 89,777 | 126 |

**Support versus order.** The 109-edge calculation proves that a witness of order 25 needs at least 110 edges. The [inactive-low ceiling](../integration/round5/update/A3.md) and [42 endpoint](../integration/round5/Endpoint.md) allow at most 109 on support 25. This excludes that support and hence 42 highs. It does not exclude an order-25 witness on larger support. Round 13 supplies the stronger embedded theorem, using closed-neighbourhood prescriptions and reciprocal requirements on which neighbours must survive different deletions. With at least 27 low vertices needed, 41 highs are then impossible.

**Intermediate rounds.** Rounds 6–8 analyse the 114-edge degree populations before Round 9 eliminates them. Rounds 11–12 handle the prescription and survival tests for 116 edges. Round 14 uses simultaneous deficits, and Round 15 separates equality of the triangle count with the edge count from strict excess. Round 16 records a feasible fractional relaxation. It supplies no exclusion. Round 17 adds private-contact and coverage bounds at 40 highs. In particular when $e=36,D=39$, a positive marked cut would cost at least five, so $c=0,u=3$ contrary to the slack bound. Neither a fractional assignment nor a surviving mask is evidence for a graph.

For each filter the implication needed is that a real host represented before the step is represented afterwards. The archived calculations implement the resulting restrictions. [Verify.py](Verify.py) runs the eight filters, checks the intermediate tables against their outputs and verifies that each retained key has its entire previous mask. The two copies of the final projection and of the population table in H39 and H40 must agree with the archive.

## 6. Eliminating the six slices

All arguments in this section start from the same Round 17 domain. The endpoints are alternatives, not hypotheses of each other. Shared **individual lemmas** may cross directory boundaries when their local hypotheses are proved anew.

| Reduced highs | Keys | Record–$X$ pairs | Final pairs | Decisive argument |
|---:|---:|---:|---:|---|
| 35 | 579 | 3,140 | 0 | Order-32 floor and common exterior placements |
| 36 | 1,687 | 9,422 | 0 | Successive deletions and corrected bare-edge bounds |
| 37 | 2,768 | 20,804 | 0 | Spanning order 30, mixed and pure cases |
| 38 | 2,993 | 31,072 | 0 | $130\le M\le I\le129$ |
| 39 | 1,707 | 24,439 | 0 | $127\le M\le I\le126$ |
| 40 | 58 | 900 | 0 | Strict triangle counts at 125 and 126 edges |
| **Total** | **9,792** | **89,777** | **0** | |

### A shared certificate argument

A minimal witness admits a good colouring after any proper edge deletion. Failure to restore a centre restricts the possible colours on its link. For a prescribed failure choose a smallest induced failure retaining the prescribed vertices, then minimise its free edges. A vertex outside the prescription must resist restoration. Its link therefore satisfies the corresponding cut and degree tests. Charges for missing vertices must use the ambient witness degrees, while prescribed degrees are measured in the minimised failure. See [the prescribed-path calculation](../by_high/H36/Small.md). For multiple starts one must fix a common exterior colouring before testing simultaneous extension. Separate colourings cannot be combined arbitrarily.

Two frequently used arithmetic conclusions admit small verification interfaces.

1. **Local scores.** Given the degree and triangle totals, each witness forces a lower bound on a sum of scores. For every possible root the catalogue bounds its score from above. If every upper bound is negative and the required sum is positive, summing gives a contradiction. All actual root types must occur in the enumeration.
2. **Host bounds.** For a fixed placement, let $B$ be a nonnegative integer count, commonly an internal bare-edge count. Suppose a verified weighted sum implies $2sB\le N$ whenever $B\le b$, with integer $s>0$. Then $B\le\lfloor N/(2s)\rfloor$. Start from a proved cap and repeat until the upper bound becomes negative. The floor is mathematical floor, including for negative numerators. Inequality multipliers need the appropriate sign, equality multipliers may be signed, and replacing a local score by an extremum requires complete column coverage. A successful price on one placement excludes only that placement.

### 35 highs

The [H35 projection](../by_high/H35/README.md) permits $a=30,31,32$. [Path32](../by_high/H35/Path.md) proves an individual order-32 floor of 139 edges. Together with the support and omission conditions it rules out the $a=32,E\le20$ placements, removing 165 keys and 1,369 pairs. At support 30 the two inactive lows must coexist with the same marked positions, shared contacts and possible mutual edge. At 31 there is one inactive low. The remaining cases use [triple restoration](../by_high/H35/Eleven.md) and [18 integer prices](../by_high/H35/Proof.md) starting from the universal bare cap 84. They eliminate all 414 remaining keys and 1,771 pairs. Credits here distinguish continuations through a positive middle.

### 36 highs

Use the [repaired H36 argument](../by_high/H36/README.md). Individual floors at orders 27 through 31 are respectively 125, 125, 128, 131 and 136 under the stated host conditions. At support 27 the exceptional record has $E=e=34,D=46,X=88$ and a 125-edge graph. Its exterior fails the strengthened comparison. At 28 a witness omitting one active already costs at least 133 union edges against 129 available. Joint placement tests handle 28 and 29. The larger supports require the same host to meet comparisons from successive deletions. The successive surviving pair counts are

$$
9422\to9421\to8717\to4383\to2267\to2078\to282\to20\to0.
$$

The original collision estimate could assign the same credit to two different continuations. The replacement removes the disputed row altogether. It uses 67 new prices and includes a [direct check of eight sensitive cases](../by_high/H36/Eight.md). Use no intermediate ceiling from the superseded calculation.

### 37 highs

The [transfer argument](../by_high/H37/README.md) removes smaller supports and proper witnesses. At its last checkpoint every witness spans all 30 lows, $131\le M\le U\le I\le133$, and 23 keys carry 162 pairs. The [131-edge exclusion](../by_high/H37/Floor30.md) removes 112 pairs. [One mixed high](../by_high/H37/Mixed.md) accounts for two more. The [pure case](../by_high/H37/Pure.md) removes 37 pairs with $D>24$ and the last eleven at $D=e=E=24$. In the latter case the new floor forces equality of the witness, union and induced marked graph. Two marked positions must dominate the link in the saturated comparison, and the permitted multiplicity of such pairs is too small. The [adjacent-light bounds](../critical_transfer/adjacent_light/README.md) provide additional checks on individual witnesses and are unnecessary for this partition.

### 38 highs

Read [H38](../by_high/H38/README.md), [active28](../by_high/H38/active28/README.md), [overlap](../by_high/H38/overlap/README.md) and [spanning](../by_high/H38/spanning/README.md) in that order. The pairs decrease from 31,072 to 6,100, then 5,319 and 619. At this point all witnesses span 29 lows and $128\le M\le U\le I\le131$. A single active deletion hits every witness. Prescribed paths and root scores exclude both 128 and 129. This removes 359 and 177 pairs respectively by union size. The remaining 83 pairs have $U\ge130$. Five integer host bounds exclude the corresponding induced sizes 130 and 131, accounting for 47 and 36 pairs. Thus $130\le M\le U\le I\le129$ is required.

### 39 highs

The [27-set test](../by_high/H39/I27.md) limits induced marked edges to 124 when the internal marked minimum degree is eight and the exterior is colourable. For a 27-vertex witness the exterior has only one low, so it contains no obstruction. This contradicts the order-27 floor of 125. All witnesses therefore span 28 lows. The [successive link and host tests](../by_high/H39/README.md) through 125 edges leave 1,394 pairs.

Two arguments now apply to that **same** checkpoint.

- The [individual bound](../by_high/H39/Lower/README.md) imports the [order-28 link test](../by_high/H38/overlap/Step126.md) after checking its exterior hypotheses. At 126 edges the total degree excess is 28. Strict triangle excess forces a score sum of at least 32,934, whereas the root maxima are negative. Hence $M\ge127$.
- The [host bound](../by_high/H39/Exterior/README.md) uses six integer certificates to exclude 978 placements with $I\ge127$. It needs the earlier 125-edge exclusion and terminality after an active deletion. It does not use the 126-edge exclusion.

Consequently $127\le M\le U\le I\le126$. For disjoint accounting the witness bound removes all 692 pairs at $U=126$. The host bound covers 1,116 pairs of which 414 have already disappeared. Only the remaining 702 are charged to it, in groups of 202, 272 and 228 by induced size. This overlap is why adding independent exclusion counts would give the wrong total.

### 40 highs

All witnesses span 27 lows. The three $(U,I)$ classes $(125,125),(125,126),(126,126)$ contain 380, 261 and 259 pairs. [Cycle reversals](../by_high/H40/Cycles.md) force strictly more triangles than edges under the indicated maximum degree bound. The eight 125-edge populations meet that degree bound and fail the resulting scores. At 126 edges the inequalities force $M=U=I=126$. There are 49 populations. [Crossing](../by_high/H40/Crossing.md) excludes mixed highs and [Pure](../by_high/H40/Pure.md) excludes internal bare edges and bounds slack by one. Only now can the full graph on the lows be identified with the witness. The [local tests](../by_high/H40/Local.md) and integer scores exclude every population with at least 127 triangles, completing [H40](../by_high/H40/README.md).

## 7. Assembly

A capped noncolourable host would reduce to a capped noncolourable host in the scope of §3. Its actual joint placement would survive to the Round 5 table by §4. Applying the filters of §5 would leave a Round 17 key and bit. The six cases of §6 exhaust the possible high counts, and each excludes every refinement of its assigned bits. This contradicts survival of the host. The comparison and complementation arguments in §1 give the threshold conclusion.

There are two distinct coverage assertions. One says that every relevant graph has a representative in the initial domain and that no valid representative is lost. This is mathematical and uses the cited proofs. The other says that the finite records partition exactly and that the final residual is empty. The latter is what the short checker establishes.

## 8. Dependency chain for formalisation

[Dependencies.tsv](Dependencies.tsv) is a topologically ordered **integration** graph. Each node represents a block of reasoning. Its source is the entry point into the block, not a claim that the cited file contains every supporting proof. Ordinary paths are repository-relative at the research snapshot, manuscript files are local, and archived paths are relative to `order67_unified_interval/` at Round 17. Consult the linked component ledgers for the finer dependencies. The checker verifies unique IDs, preceding prerequisites, source availability and reachability from the threshold conclusion. It cannot infer whether a written theorem uses an additional premise.

| Evidence field | What the next proof must supply |
|---|---|
| Lean-source | Confirm the exact declaration and transitive axioms in the pinned build. No broad build was attempted here. |
| written | Translate the invariant or assembly argument with the indicated hypotheses. |
| import | Discharge the older graph, Ramsey, enumeration or catalogue result. |
| archived | Reconstruct the indicated historical theorem and prove the soundness of the projection filter separately. |
| external | Port the local finite certificate and prove its application to actual graphs. |
| accounting | Prove the finite coverage statement and its connection to the mathematical domain. |
| adapter | Connect project definitions to the exact upstream definitions and quantifiers. |

### Suggested proof interfaces

These are mathematical contracts, not declarations already checked by Lean.

1. **Host reduction.** For each capped K₄-free noncolourable $G$ on Fin 67 construct a reduced $G'$ on the same vertices, with the cap, degree bounds, diameter, signing condition, witness preservation and $h_0\le h$. Use [the definition of the original labels](../../Order67Generalisation12OriginalLabels.lean). Do not use a small-high-count theorem out of scope.
2. **Graph coverage.** Prove that any such reduced graph in range admits a record, a set bit and a common refinement satisfying all Round 5 invariants. Prove that the restriction of a witness to its own support and the host restricted to that support are different objects with the correct inclusion. Supply the comparison floors and catalogue completeness proofs here.
3. **Local verifier.** For each class of integer certificates prove that successful checking entails the semantic inequality for every admissible assignment. Separate signed identities from one-sided inequalities. Use exact integer division and prove the local maxima cover the actual rooted types. A useful first test is one step of [H38's host bound](../by_high/H38/spanning/README.md#exact-arithmetic-and-residual).
4. **Preservation and elimination.** For each earlier projection transition prove that the representative of a real host survives. For each final removal prove that no real host has the removed bit. Keep the shared order-28 results through 125 and 126 separate from the H38 and H39 terminal theorems. This avoids a spurious dependency cycle between those directories.
5. **Finite partition.** A family of submasks whose disjoint union is the input mask covers every set bit. Instantiate this for each key, compose with steps 2–4 and derive a contradiction. A small first integration test is the [23-key H37 checkpoint](../by_high/H37/Transfer.csv).
6. **Final adapter.** Derive the comparison independent set from the upstream definition of $H$ and apply `exists_safe_iff_transversal_le` at $k=14$. The final statement for this phase has only K₄-freeness, order 67 and $H(67)=14$ as hypotheses. Every imported graph and catalogue obligation must disappear from that statement.

These interfaces can be developed independently. The audit team's declaration-level ledger should refine this block graph. A source hash, a successful run or a generated data file alone cannot supply a graph lemma.

## 9. Reproduction

Use a full Git clone containing the research snapshot and its ancestors, LF files, Python 3.11 or newer with assertions enabled, and Bash. The long checks also require GNU coreutils, gzip and g++ with C++17. Some use native compiler optimisation. Run from the repository root.

### Short reconciliation

```bash
bash order67_unified_interval/manuscript/Replay.sh
```

The default uses a temporary Git object store, reads the archive at its pinned commit and runs only the transition scripts and the Round 17 frontier tabulation. It checks the ledger, the compressed inputs, every mask and its extrema, each saved residual including the intermediate H38 tables, and the exact labelled partition. It rejects empty masks, duplicates, a hole inside a mask and a wrong key in negative tests. It compares stdout with [Results.txt](Results.txt). The decision digest is SHA-256 of lexicographically sorted tuples of the six numeric fields, numeric $X$, H38 substage (empty elsewhere) and certificate ID, written as UTF-8 CSV without header with LF line endings.

### Component calculations

```bash
bash order67_unified_interval/manuscript/Replay.sh all
```

This runs the nested lower checks for 30–32, the repaired H34 replay including the Round 5 update and H35, all remaining endpoint drivers, then the short check. Run just one component by replacing `all` with `lower` or a number from 34 through 40. These checks can be lengthy. Optional absolute directory variables `LINKS` (seeds and catalogue) and `MATCHED` (r125 and r126) select the component drivers' digest-checked caches. Omit both to regenerate those inputs. H35 can also be checked separately.

The run covers the named components. It does not rebuild the original ≤29 proof, the historical upper chain, every earlier catalogue, or all archived numerical searches. The [Round 5 ledger](../integration/round5/update/Dependencies.md) and its earlier ledgers list the historical dependencies. In particular the [46-high source](../../order67_exclude46/Order67Exclude46.md) identifies an isomorphism-generation dependency. The broad Lean build is separate.

### Inspecting historical calculations

The bundle requires history through `96ac27ea986b23e75eeb0a1afb66978af37bc26c` and `5e293561975f2316af44f4aab2c2822dc96a08ac`. Its SHA-256 is `40f4d4383b309541c848a2dc6fa685e81a624d9d88e6b16fd5b5a3ccf8b0ff6b`. To inspect the missing sources in an isolated worktree, choose an unused destination.

```bash
bundle=order67_unified_interval/manuscript/Round17.bundle
git bundle verify "$bundle"
git fetch "$bundle" HEAD
test "$(git rev-parse FETCH_HEAD)" = 1a9cb153674c52b2dcffd1f548fa3be8e15a7915
git worktree add --detach ../order67-history FETCH_HEAD
```

Within that historical worktree read `order67_unified_interval/hall/edge109/closure/README.md` and the README files in `order67_unified_interval/critical_transfer/round6` through `round17`. Follow each component's replay instructions. The archived branch predates the collision repairs. Use its filters on the **byte-identical corrected Round 5 table** after verifying the current H34 and Round 5 proofs. Do not revert the live proofs to the historical versions.

### Checks performed for this edition

At the research snapshot we ran the four lower scripts and their checksum test, H34 including the corrected Round 5 update, H35 separately, H36, H37, all three H38 stages, H39 and H40. All exited successfully. We ran the component commands individually, using hash-checked seed and catalogue caches where supported and the two matched text tables for H40. We also ran the short wrapper and checked the historical bundle against the common Git history. The [expected transcript](Results.txt) is for the short run. No broad Lean compilation or upstream submission was made.
