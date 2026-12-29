# Three free vertices after old pair changes

**Lean 4.33.1 proves an exact comparison test for every finite simple side and every edit budget.** In particular one can gain three with at most two old changes exactly when a single final old graph at distance at most two has three rows passing the test below. There is a joint characterization of the unedited pair premise and failure on both sides of a fixed signing. An executable Boolean search has proofs for both return values.

The first open implication is whether the genuine three-deletion and full-link hypotheses force a passing choice on some sign whenever the pair premise holds. The results here decide specified finite inputs. They supply no uniform existence proof.

## 1. Interface for synthesis

Use `Erdos151.RamseyRelative.Triple`. Take the type `α` to consist of the terminal labels $F$ themselves, with a complete duplicate-free list `d : Direct.Enumeration α`. Here $d$ denotes an enumeration. The old graph $H$ is one whole side. `DegreeThree.Host` means symmetric and irreflexive. `Good d C K` adds triangle freedom and the independence cap $C$ on all labels. Every set is a predicate counted by the enumeration. The statements allow all natural caps, including the intended $C\ge4$.

[Edits.lean](Edits.lean) defines `Gain d H C budget` by quantifying over **arbitrary output relations** $A$ on $F\sqcup\{a,b,c\}$. Require `Good` there and charge only the unordered symmetric difference between $H$ and $A[F]$. All three rows and every new edge may be reselected independently of an earlier pair or any actual spokes.

| Entry point | Conclusion |
|---|---|
| [Assembly](Assembly.lean) · `graph_host_iff`, `decompose`, `triangle_iff`, `cap_iff` | Construction, converse for any simple output and exact tests on arbitrary old and new finite types |
| [Ranks](Ranks.lean) · `region_card`, `cap_rank_iff`, `triple_works_iff` | Order $N+3$ and the full criterion for a fixed graph |
| [Internal](Internal.lean) · `exists_internal_iff` | Eliminate all internal edges for a fixed old graph and three rows |
| [Edits](Edits.lean) · `exists_edits_iff`, `exists_two_edits_iff`, `no_two_edits_iff` | Any budget, specialization at two and its universal negation |
| [Signing](Signing.lean) · `pair_gain_iff`, `obstruction_iff` | One unedited pair on some sign together with exhaustive failure on both signs |
| [Erasure](Erasure.lean) · `one_row_erasure_iff` and [Edits](Edits.lean) · `one_row_budget_iff` | Exact forced erasures on a fixed pair graph, including an unordered count bound |
| [Decision](Decision.lean) · `search_iff`, `search_false_iff` | Executable comparison on any simple Boolean input with decidable label equality |

The main conclusions with implicit types omitted are below. [Native.txt](Native.txt) gives every full signature and axiom report.

```lean
Good (d.sum ports) C (graph K L R) ↔
  Host K ∧ Host L ∧ TriangleFreeOn K allV ∧ TriangleFreeOn L allV ∧
  (∀ i, Independent K (R i)) ∧ (∀ i j, L i j → Apart (R i) (R j)) ∧
  Ranks d K C R L

(∃ L, Good (d.sum ports) C (graph K L R)) ↔ Test d K C R

Gain d H C 2 ↔ ∃ K, distance d H K ≤ 2 ∧ ∃ R, Test d K C R

((∃ s, PairGain d (sides s) C) ∧ ¬ ∃ s, Gain d (sides s) C 2) ↔
  ((∃ s R, PairTest d (sides s) C R) ∧
    ∀ s K, distance d (sides s) K ≤ 2 → ∀ R, ¬ Test d K C R)
```

## 2. Proof

**Fix a whole graph.** The injections into the disjoint sum keep the two internal relations. Both orders of a cross incidence evaluate to $R_i(x)$. Symmetry gives the converse decomposition by taking the rows at the new labels. Enumeration of the sum adds the two predicate sizes. A triangle lies in one part, uses two old endpoints in one row, or uses a common old neighbour of a new edge. This proves both directions of the simplicity and triangle tests.

**All ranks.** An independent set splits uniquely into an independent site set $S$ in $L$ and an independent old set $I$ in $K$ missing its rows. Conversely every such pair combines. Thus one must have $|I|+|S|\le C$ for every such pair. By 23's `hits_iff`, hitting every independent set of exact size $k$ is equivalent to bounding every avoiding independent set strictly below $k$. Extracting a subset of size $k$ proves the nontrivial direction. Take $k=\max(0,C+1-|S|)$. A site set larger than $C$ would have to hit the empty old set.

| Independent site set | Required condition on $K$ |
|---|---|
| Empty | $\alpha(K)\le C$ |
| Singleton $i$ | $R_i$ hits every independent $C$-set |
| Distinct nonadjacent $i,j$ | $R_i\cup R_j$ hits every independent $(C-1)$-set |
| All three, when $L$ is edgeless | The three rows together hit every independent $(C-2)$-set |

Every trace is computed on $K$, including those that cannot extend to a maximum. At small caps Lean's saturated subtraction gives the correct rank-zero failures.

**Eliminate $L$.** In `Test`, first require `Good` on $K$ and three independent rows each hitting all $C$-sets. Rows are indexed by the sites and may coincide. Force an edge on a distinct pair if some independent $(C-1)$-set misses both rows. The theorem `forced_iff` supplies the actual missed set. A pair is legal if its rows are disjoint. Reject an illegal forced edge or a triangle among forced edges. Finally require some legal pair or the lower hit on the union of all three rows.

Every successful graph contains every forced edge. If it has any edge then that pair is legal. If it has none it owes the lower hit. Conversely, when any edge is forced install just the forced graph by `use_forced`. Its nonedges have the pair hits by definition and the triple is unavailable. With no forced edges install any one legal edge by `use_any_legal`. If no edge is legal use the empty graph and the lower hit. This proves the rule of [32 §1](https://github.com/Drefetr/open-math-agents/blob/8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088/RamseyRelative/Parallel/32-triple/README.md). The two-site proof installs every legal pair. With two sites this cannot form a triangle.

**Count edits once.** Pair each head of the old list with the entire tail, then recurse on the tail. `pairs_nodup`, `pairs_asymm` and `pairs_cover` prove uniqueness, exclusion of reverses and loops, and coverage of all distinct pairs. Count the indicator of $\neg(H(x,y)\leftrightarrow K(x,y))$ on this list. Both old relations are simple in the intended use, so orientation is immaterial. The logical equivalence also holds for arbitrary input relations with this oriented count. The output is always checked for simplicity. Budget two includes zero, one, two insertions, two erasures and mixed choices. No intermediate graph is tested. Neither side nor $K$ can depend on a trace.

**A fixed pair and a proposed last row.** Take a simple triangle-free graph $B$ already containing the chosen pair. Let $F$ mark exactly the old labels of $B$. Let $T$ be the entire proposed third neighbourhood in $B$, possibly meeting the pair. Erasing precisely $E(B[T])$ gives `prune B T`. Every feasible deletion-only graph must erase these edges to avoid triangles with the new vertex. Reject if even one leaves $F$ or if the forced set exceeds the budget. All other feasible subgraphs lie inside the pruned graph. Restoring their extra erasures cannot increase independence or create a triangle in $B$. Check the cap on the pruned graph and require $T$ to hit every original independent $C$-set of $B$. Every independent set of the pruned graph avoiding $T$ was already independent in $B$, which proves `prune_hits_iff`. A missed original $C$-set would extend by the last vertex. The general theorem allows any payment predicate closed under taking subsets. For this corollary alone the pair is fixed and old insertions are excluded.

## 3. Executable decision and finite evidence

[FiniteSearch](FiniteSearch.lean) proves coverage of arbitrary predicates and relations by Boolean tables. In [Decision](Decision.lean), `choices` generates subsets of the unordered pair list of size at most the budget. `toggle_changes` recovers any simple target by toggling its symmetric difference, and `changes_length` identifies the filtered length with the logical distance. The search tries all three-row tables and all eight simple internal layouts, including the triangle which fails the graph test. It rechecks the actual cost. [CheckGraph](CheckGraph.lean) checks the whole graph directly for loops, symmetry, triangles and an internal edge in every subset larger than the cap. This check does not call the forced-edge test.

Soundness follows by using the successful relation itself. For completeness, decompose a successful graph, recover its old part among the variants, and take the guaranteed cross and internal tables. Thus `search d H C budget = false` is equivalent to failure for **every** output at that budget. A negative certificate can be a proof of the Boolean equality by kernel reduction, with `search_false_iff` transferring it. No solver or search log enters the proof. This is a reference decision procedure for small inputs. With $m=\binom N2$ and budget $b$ it can try $8\cdot 2^{3N}\sum_{t=0}^{\min(m,b)}\binom mt$ candidates, each with up to $2^{N+3}$ subsets. A timeout gives no verdict.

### Kernel controls

[Controls.lean](Controls.lean) contains abstract graphs, with no corresponding claim of live hosts.

* **Rank change at cap four.** Start with two stars on centres 4 and 5, with leaf pairs 01 and 23 respectively, and add 45. Three identical rows of all four leaves with no internal edges succeed. Erase 45 at cost one. The old cap, row independence and every single and pair hit still hold. The two centres now form a maximal independent set of size two, so they cannot extend to a near or a maximum. Every pair of rows overlaps. With no legal edge, the missed lower defeats every $L$ for these rows. This is `before`, `edit_cost`, `centres_maximal` and `after`.
* **Empty projection.** After that erasure two nonadjacent sites carrying the leaf row still work. If the third site is joined only to the first, its domain contains 4 but misses the entire independent four-set of leaves. `projected` excludes every third row with this layout, via `empty_projection_blocks`.
* **Mixed changes.** On three old labels replace the star at $a$ by the star at $b$. Inserting $bc$ before erasing $ac$ would form a triangle. `mixed` checks distance two and a successful graph at cap four with empty cross rows and a new three-vertex star.
* **Forced triangle.** With three independent old labels at cap four and three empty rows, all pairs are legal and all three are forced by the same near. `forced_triangle` rejects every internal layout.
* **Exhaustive controls.** For a two-label side consisting of one edge, `search_yes` checks success at cap four. `search_no` checks failure at cap **one**, outside the intended cap range. Budget two permits both old graphs. The latter proof covers all $2\cdot64\cdot8=1024$ possibilities by `decide +kernel`. The cap-four failures above concern fixed rows or layouts. No finite result here refutes the two-edit conjecture.

## 4. Hand-off and open implication

For each fixed good signing on $F$, instantiate `sides` by the two graphs retaining every ambient bare edge and the appropriate sign of each surviving marked edge. Use the original marking throughout the walk. The terminal triangle split gives triangle freedom, and independent sets are safe, hence capped. The comparison graph need only meet `Good`. No safety after rewiring is inferred.

For a proposed negative example first certify the K₄-free host, safe cap, absence of a full good signing, and actual adaptive three-deletion route with its stopping test. A failed first trial spends no deletion. See [Trace19.lean](../../../Cap19Research/AdaptiveClosure/lean/Trace19.lean) for `adaptive_walk_route` and its own additional hypotheses. These facts are external to the comparison proof.

Verify that the three deleted roots are mutually nonadjacent. At each root use its **full** link on marked neighbours in $F$. An edge of sign $i$ rules out assigning sign $i$ to both spokes. Require ten clauses, five per sign, inconsistency and satisfiability upon each single deletion. Isolated variables are harmless. No disjointness across roots or reduction to a chosen minimal subformula is assumed. Record separately whether the link has the narrower 31 form of two 5-cycles sharing one vertex with cyclic signs 01010 and 10101 from that vertex, up to inversion.

Apply `obstruction_iff` to the same two supplied sides. Exhibit one passing pair and refute `Test` for **every** sign, admissible $K$ and three rows. Alternatively use the verified negative Boolean test once on each side. A positive result needs one joint choice only. A negative instance on one specified signing would settle the stated version negatively. Statements about all signings need separate proofs.

[Walk](../36-synthesis/Walk.md) gives the paper lower bound of two at debt three and unedited gain two. This construction is not formalized here. The remaining question is whether the external hypotheses preclude the right side of `obstruction_iff`. The unrestricted Ramsey-relative bridge can also abandon the side entirely. No numerical endpoint changes.

## 5. Pinned native replay

The refreshed `research/rr-36-synthesis` HEAD was `382a8ce89e9e4bf649b2d4606ebbce60a40b5b1b`, exactly the supplied reference. There was no delta. The target `research/rr-47-lean` was absent. After an initial Git TLS failure the GitHub connector supplied the source and report files, checked by Git blob ID. Git with the environment CA bundle confirmed the branch head. A rate-limited fetch was replaced by an isolated sparse checkout from cached Git objects at the same pins. The inputs matched the connector copies byte for byte. All additions are confined to `RamseyRelative/Parallel/47-lean/`.

| Source | Commit | Use |
|---|---|---|
| Base | `382a8ce89e9e4bf649b2d4606ebbce60a40b5b1b` | `DegreeThree/Candidates.lean` imports `Std`. `Components/Capacity.lean` imports `Candidates` |
| 11 | `ec9b64e9a31d416ab6b52807d5f125047a6f5e44` | `Capacity.patch` and the chain `Capacity → FiniteCount → SevenSites → Obstruction` |
| 23 | `d088ac2f4782c3dd9467429fe48c237daf92fa74` | `Rank` imports `Obstruction`. `Join` and `Masks` are background |
| 32 | `8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088` | Paper rule and variable debt discussion, no build dependency |
| 35 | `c7457136036f0e7ce98003d7df4e321bd1f1d187` | Projection and replay reference, no build dependency |

The local import chains are `Rank → Assembly → Ranks → Internal`, `Assembly → Erasure`, `{Internal, Erasure} → Edits → Signing`, `Rank → FiniteSearch`, `{Assembly, FiniteSearch} → CheckGraph`, `{Edits, CheckGraph} → Decision` and `{Decision, Signing} → Controls → Audit47`. No Mathlib or other project modules are needed.

Use Git, Bash, GNU patch, sha256sum, Python 3 and native Lean 4.33.1 with its bundled `leanchecker`. On Linux x86-64 the release commit was `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The cached release archive had SHA-256 `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`, matching 23. From the repository root on this branch fetch any missing pinned objects and run the following.

```bash
set -euo pipefail
git fetch --no-tags origin 382a8ce89e9e4bf649b2d4606ebbce60a40b5b1b \
  ec9b64e9a31d416ab6b52807d5f125047a6f5e44 d088ac2f4782c3dd9467429fe48c237daf92fa74
here=RamseyRelative/Parallel/47-lean
out=$(mktemp -d)
bash "$here/replay.sh" > "$out/native"
diff -u "$here/Native.txt" "$out/native"
```

[replay.sh](replay.sh) stages the sources in a fresh temporary directory with a private `LEAN_PATH` and verifies [Inputs.sha256](Inputs.sha256). It reproduces the two unpatched `odd_colours` failures at lines 31 and 39 of `Capacity`. Only the temporary copy receives 11's two-line patch removing redundant fixed binders in `edge` and `step`. The positive build retains `import Std` and prints all staged hashes.

**Verified output.** All 17 modules compiled without warnings. [Audit47.lean](Audit47.lean) checked all 64 new public theorems. Seven reports have no axioms, one has `Quot.sound` alone, nine have `propext` and `Quot.sound`, and 47 also use `Classical.choice`. The bundled checker replayed the modules serially and then replayed `Audit47` with `--fresh` including all transitive imports from an empty environment. Both runs use Lean's own kernel.

The clean run used `lean -j2`, Python 3.12.16 and no script-imposed wall-clock or memory cutoff. The negative search control has a local limit of 2,000,000 heartbeats. The whole script took 243 seconds with maximum child RSS 2,725,968 KiB on the test system. There were no unresolved controls.
