# Order 67 proof audit

**Conditional.** The proposed 33–40 route can be made acyclic. Invoking the published Round 13 theorem to obtain its own prerequisite `h ≤ 43` would be circular. The shortest route supported here keeps the original ≤25 endpoint, replaces the upper bootstrap with a 41-vertex comparison, and uses the individual order-27 floor against an induced ceiling. This removes the separate H40 search and most later projection work. The two transfers still need graph proofs. The H39 replay now closes its supplied table. **H39 remains an open Lean obligation**, alongside the coverage, census and arithmetic obligations below.

## First three independent assignments

1. **Lean 03, comparison and reduction.** Expose the retained-colour argument, prove attainment of H and adapt the existing reduction to project graphs. Start with the six-source reduction closure and the elementary colouring definition.
2. **Lean 04, certificate soundness.** Use the new row checker for the 14 repaired H34 prices and prove the disjoint mask and placement joins. The H38 graph adapter can proceed against the existing table theorem.
3. **Core module, individual witnesses.** Establish inherited restriction, low support and the 41-set transfer with the local Round 13 certificate and private bounds as explicit hypotheses. Test the order-27 and order-28 interfaces before porting a projection.

These are proposed work units, with no dependency on resuming a broad build. The analysis starts at `ccec556ccccc8a97c5959b612277de6b773c6dda` on `research/order67-ten-high`. Relative to `d9995555a61d1c5cf8ebc093d3e559b0aa1556c7`, the new inputs were Lean 01's [report](../build/verification-report.md) at `f8fba8eb797d39ce1c1cea4726fae7c23b070d92` and five H39 commits through the starting tip. No applicable tracked AGENTS.md was found. During the audit the [manuscript](../../order67_unified_interval/manuscript/README.md) landed at `bd9c7a0ac9577257973b29418b2b5f2ba8caedf6`, [Lean 03](../reduction/README.md) at `ffdf9d65a5fc162fb5ead5e88f34303a2ec76d5c` and [Lean 04](../certificates/README.md) at `e7c4798da4f158a6c5b6b55aa72b9a7f86573c89`. These additions are pinned separately. The original research inputs did not change. For the certificate commit, all 18 local source blobs were matched by object ID to the fetched Git tree after a partial-clone download stalled.

## Dependency diagram

Arrows run from premises to consequences. Each case conclusion requires both actual graph coverage and a sound certificate for that same case. [The ledger](ledger.json) expands the diagram. [Route details](Routes.md) give the proof of each proposed omission, the longer route and fallbacks.

```mermaid
flowchart TD
  A["Capped K₄-free G, H 67 = 14"] --> B["Comparison excludes good colouring"]
  A --> C["Signing and completion retain highs"]
  B --> D["Original floors through 32"]
  B --> E["Reduced F is noncolourable"]
  C --> E
  D --> K["33 ≤ h₀ ≤ h"]
  C --> K
  F["Minimal witnesses, low support, 41-set transfer"] --> D
  F --> L["Every Q has order ≥27"]
  E --> M["A witness exists in F"]
  L --> N["h ≤ 40"]
  M --> N
  N --> O["Order 27 impossible by 125 > 124"]
  K --> O
  O --> P["H33 omission and H34 repair"]
  O --> Q["Restricted masks for H35–39"]
  R["Graph coverage and sound checks"] --> Q
  R --> P
  Q --> S["H35–38 and H39 obligations"]
  P --> T["Contradiction"]
  S --> T
  T --> U["Safe fourteen, transversal ≤53"]
```

## Three different goals

* **Threshold, T67.** For every `G : SimpleGraph (Fin 67)` with `G.CliqueFree 4`, assuming `Erdos151.H 67 = 14`, obtain `∃ S, 14 ≤ S.card ∧ Safe G S`, hence `G.cliqueTransversalNumber ≤ 53` where `53 = 67 - Erdos151.H 67`. Only the lower inequality on H is consumed by the safe-set argument. Open in Lean.
* **Absolute, ABS.** Drop the threshold premise but still demand fourteen. On triangle-free inputs all edges are bare, so this implies `14 ≤ H 67`. Conversely, that lower bound would suffice with the same proof. No such Ramsey lower bound is established here. The earlier unrestricted cutoff through 29 is separate.
* **Registered step and all orders, STEP and ALL.** The [current registered reduction](https://github.com/lefttosolve2/open-math-agents/blob/689759c36d868b5480108d7dc4ff445b7875745e/reductions/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R3.H4.R1.lean) defines `OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1.H2`. It quantifies over **all** n with H n ≥ 14 and K₄-free graphs having every degree below H n, an edge with at least three common neighbours, at least one bare edge, and, at every v,

  $$
  2n + 2|E(G[N(v)])| \le (\max_x(d(x)+b(x))+2)(H(n)-1).
  $$

  The conclusion is `cliqueTransversalNumber G ≤ n - H n`. T67 covers its (67,14) instance without the extra graph hypotheses. Other orders and higher thresholds remain. Applying the reduction's `main` also requires its no-bare sibling H1. Earlier branches still have to be assembled for [the registered K₄-free parent](https://lefttosolve.com/p/Erdos151.erdos_151.variants.cliqueFree_four), which quantifies over all n and all K₄-free G with no other hypotheses. The live work queue was not used to establish which siblings remain open.

The [pinned definition](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/151.lean) is a natural-number supremum of the k for which **every** triangle-free graph on `Fin n` has an `IsNIndepSet k` witness. The file at the inspected upstream HEAD `c79a8c9c651782160094d5a3aaafdec42710f00e` had the identical blob `e0214b7beb175306b23c97552c2579c44ba9a834`. The open conjecture declaration supplies a target type only. See the [roadmap](<../../Erdos 151 Proof Roadmap.md>) and [G11 checkpoint](../../Order67G11TwentyFive.md).

## Lean 03 interface

The following are **proposed types**, not compiled declarations. Work in `Erdos151.Order67` with `Finset`, `SimpleGraph`, `Erdos151.RootedColoring`, `Generalisation12.Luna`, `G14` and `G11Core` available. Qualify `Erdos151.Order67.Safe` to avoid the labelled homonym. In the types below `V := Fin 67`, `Graph := SimpleGraph V`, `Marks G := markedGraph (labelOriginal G)`, `Good G := ∃ c, GoodEdgeColoring (Marks G) c`, `Cap G := ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13`. Let `Reduced G` mean the conjunction of K₄-freeness, Cap, degree ≤13, the diameter condition from `exists_bare_maximal_counterexample` and absence of a nonempty symmetric partial signing supported on marked edges giving both signs on every touched triangle. Keep noncolourability separate.

```lean
attainH : ∀ n (J : SimpleGraph (Fin n)), J.CliqueFree 3 →
  ∃ S, J.IsNIndepSet (Erdos151.H n) S

compare : ∀ G : Graph, Good G →
  ∃ J : Graph, J.CliqueFree 3 ∧
    ∀ S, J.IsIndepSet S → Erdos151.Order67.Safe G S

reduce67 : 14 ≤ Erdos151.H 67 → ∀ G : Graph, G.CliqueFree 4 → Cap G →
  ∃ F : Graph, Reduced F ∧ (∀ x y, Bare G x y → Bare F x y) ∧
    highCount G ≤ highCount F ∧ ¬ Good F

lowSupport : ∀ G Q : Graph, G.CliqueFree 4 → Cap G → Critical G Q →
  ∀ x ∈ active Q, bareDegree G x ≤ 5

min27 : ∀ G Q : Graph, G.CliqueFree 4 → Cap G → 26 ≤ highCount G →
  Critical G Q → 27 ≤ (active Q).card

lower33 : ∀ G : Graph, G.CliqueFree 4 → Cap G → ¬ Good G → 33 ≤ highCount G
reducedH39 : ∀ F : Graph, Reduced F → highCount F = 39 → Good F

threshold67 : Erdos151.H 67 = 14 → ∀ G : Graph, G.CliqueFree 4 →
  G.cliqueTransversalNumber ≤ 53
```

The same reduced endpoint signature works for each h. Universal lemmas like `min27` are **goals**. Parameterize intermediate proofs by the local lemmas they still need. A separate evidence consumer should check final types and axioms once builds are authorized.

**Colourable branch.** Zero belongs to the defining set of H via the empty set. Testing on the empty graph bounds every k by n. Hence the finite nonempty set contains its supremum. For either Boolean colour keep ambient adjacency when the pair is forbidden or has that colour. Every ambient triangle uses only marked edges. A triangle retained intact would be monochromatic. An independent set avoids every bare pair, and any ambient triangle in it would have all three edges of the opposite colour. This works also on a restriction with **inherited** labels. Use attainment only on the full 67 vertices, then `IsNIndepSet.card_eq` and `.isIndepSet`.

[Order67G11Colour.lean](../../Order67G11Colour.lean) makes `kept`, `marked_in_triangle`, `kept_triangle_free`, `kept_safe` and `kept_count` private. The public `G11.marked_original_eq_nonbare` and [`label_original_safe`](../../Order67Generalisation12OriginalLabels.lean) identify the labels. The public `colourable_bound` needs a cap at s ≤ 13 and gives a numerical triangle-row inequality. `colourable_weighted` adds K₄-freeness and a forbidden-edge budget. `colourable_excluded` needs the additional strict row exclusion. None is the proposed comparison interface. The bare definition is [ambient](../../Order67BareEdges.lean). The exact public complement lemmas are [`safe_iff_transversal_compl` and `exists_safe_iff_transversal_le`](../../Order67Reduction.lean). Apply the latter's forward direction with k=14 and 14≤67. The high-count case combinators still take both branches as hypotheses.

**Preferred reduction.** Import `order67_lean.reduction.Host`. The sibling theorem `Erdos151.Order67.Reduction.reduce67` takes `(G : Graph (Fin 67)) (h4 : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))`. It returns a completed graph with K₄-freeness, cap, noncolourability, bare inclusion and degree monotonicity for bare neighbours, high-set inclusion, h₀ ≤ h, marked inclusion, pullback of safety, equivalence of every labelled witness, NoSigning, Complete, degrees 6–13 and the two stages. It does not need H. Instantiate [Presentation](../reduction/Presentation.lean) and [NormalForm](../reduction/NormalForm.lean) with adjacency extensionality, Finset cardinalities via nodup lists, K₄, Bare, Safe, inherited restriction, GoodEdgeColoring and no signing. Match proper subgraph minimality by strict edge-set inclusion. This project conversion is `ADAPT03`. The stronger invariant `transfer_counts` is optional.

**Threshold-only fallback.** In [Order67LinkTrimming.lean](../../Order67LinkTrimming.lean) take the bare-maximal representative and use the second part of its last conjunct for triangle optimality. A signed marked edge touches a triangle, hence both signs occur, yielding a negative edge after permuting the vertices. This is the witness forbidden by `no_partial_edge_coloring_of_bare_maximal`. Supply symmetry and no negative bare edge by restricting the signing's support. Apply `highCount_le_of_bare_inclusion` in the forward direction. This existential optimization does **not** promise the same critical union. At the threshold reapply `compare` to F to rule out a good colouring. Thus no preservation theorem for that union is required. The preferred route follows [MiddleAudit](../../order67_unified_interval/integration/MiddleAudit.md) and also preserves witnesses. For lower33 itself the original h₀ counts in G. Applying the lower theorem afresh to F is another valid option.

## Lean 04 interface

In `Erdos151.Order67.Certificates`, import `order67_lean.certificates.Core` and `order67_lean.certificates.Coverage`. The actual [checker](../certificates/Core.lean) uses ≤ rows, nonnegative multipliers and explicit sign rows. Encode equality by both orientations. In [Full](../certificates/Full.lean) the H38 client uses signed sparse prices with the opposite inequality convention for lower bounds. Preserve this distinction. The immediate project adapter is the following premise of `H38.exclude_with_tables`, after the earlier removals and the 128 and 129 witness arguments.

```lean
bridge38 : ∀ g, eligible g → ∃ p ∈ H38.points, ∃ b, H38.Supports H38.enumerated p b
```

Here eligible means a real reduced noncolourable h = 38 spanning-29 host in the residual H38 domain. Prove the start cap, same placement and bare count, positive denominator q, listed incidences, mass ≤ 20000q and objective −2bq. Begin with Y(13,4) at row 557. The table checks 65 placements and 84,971 column occurrences. Lean 03's T = a + E differs from the mixed-degree `Point.t`. The card's `u` denotes a width cap.

For further certificates use explicit parameter types `K` (key including X), `R` (row), `P` (certificate) and `D` (finite domain with its own decoding theorem). Let `Occurs F k` mean that **this actual graph**, including one common trajectory and placement, has key k. Let `Feasible k r` include the mathematical row constraints and budgets. A suggested boundary, independent of serialization, is

```lean
project : ∀ F : Graph, Reduced F → ¬ Good F →
  34 ≤ highCount F → highCount F ≤ 39 →
  ∃ k : K, member D k = true ∧ Occurs F k

cover : ∀ (F : Graph) (k : K), Reduced F → ¬ Good F →
  member D k = true → Occurs F k → ∃ r : R, Feasible k r

sound : ∀ (D : Domain K) (p : P), check D p = true →
  ∀ (k : K), member D k = true → ∀ r : R, Feasible k r → False

accepted : check chosenDomain chosenCertificate = true
```

Here `D = chosenDomain` for project and cover. For the restricted **post-H34** table start at 35 and separately prove H34 from its prefilter domain. Equivalently combine that prefilter and the restricted H35–39 table in D for the displayed signatures. Keep `project` and `cover` with the graph owners. Soundness and acceptance belong to Lean 04. A minimal arithmetic rule uses integer columns A, mass vector x≥0, equalities Ax=b and lower bounds Cx≥d. Signed y, nonnegative z and coordinatewise `yA+zC ≤ 0` imply `yb+zd ≤ 0`. Strict positivity gives contradiction. A positive residual needs an explicit mass bound and repair term. Make incidence signs, denominators, parity, finite case enumeration, mask membership and same-assignment intersections explicit. No optimizer outcome is a premise.

## Reproduction and assurance

Use a full history containing the build pin and the two bundle prerequisites, including `96ac27ea986b23e75eeb0a1afb66978af37bc26c`. The recovered line of history at `1a9cb153674c52b2dcffd1f548fa3be8e15a7915` has common ancestor `5e293561975f2316af44f4aab2c2822dc96a08ac`. The project's local Order67-40High bundle and [the manuscript bundle](../../order67_unified_interval/manuscript/Round17.bundle) resolve to the same Git tree. Only the latter is needed. To load its objects in a fresh clone without merging or checking out that line, run from the repository root

```sh
a=order67_lean/audit
b=order67_unified_interval/manuscript/Round17.bundle
git bundle verify "$b"
git fetch --no-tags "$b" HEAD:refs/audit/order67-round17
python3 -B "$a/check.py"
```

Only the preparation fetch writes Git data. The checker itself reads frozen Git blobs, does not fetch or invoke Lean, and uses Python 3.11+ and a recent Git. It rejects absent references, duplicate or missing IDs, cycles, unreachable claims, dropped premises even where both endpoints still occur, changes to reported theorem statements and unreviewed closure. The mutation tests use disposable in-memory copies. It validates the declared graph against an explicit edge contract, not the truth or completeness of arbitrary mathematical statements. Exit 0 is structural success, 1 signals bad input, and `--strict` deliberately exits 2 on the current open T67. [Recorded output](check-output.txt) includes optional checks via `--formal PATH --upstream PATH` for Git repositories containing the exact external revisions above. The default reports those two external reads as skipped.

Ledger source revisions expand via `revisions`. The special value `audit` refers to files beside the ledger. The evidence classes are `source_only` (Lean text), `written_argument`, `conditional_lemma`, `external_replay` (published program or certificate, with this run's subset recorded separately), `open_obligation`, and `checked_lean` (only scope-limited sibling declarations with published separate consumers). All dependencies are conjunctive. The roots distinguish the shorter threshold route, historical fallback, absolute goal and all orders. Every unverified node retains its own outstanding work even if its prerequisites are discharged. Static checks never promote a node to checked Lean.

**Consumer provenance.** The following entries record the sibling reports. This audit read the pinned sources and reports and did not launch either command. The scripts, flags, private import paths, per-process times and consumer details are in the linked packages.

| Ledger ID | Pinned consumer and command | Reported scope |
|---|---|---|
| HOST03 | [Reduction consumer](../reduction/Consumer.lean), `python3 order67_lean/reduction/check.py` | 6.448 s total, 0.364 s consumer. `Reduction.reduce67` and `transfer_counts` use propext, Classical.choice and Quot.sound. |
| CERT04 | [Certificate signatures](../certificates/Consumer.md), `python3 -B order67_lean/certificates/Verify.py --full` | `check_sound` and `exclude_checked` use propext and Quot.sound. |
| HOST04 | Same [full run](../certificates/README.md), importing `order67_lean.certificates.Full` after generated columns | 278.002 s for generated modules, 1.116 s Full, 0.432 s consumer. `H38.table_exclusion` and `H38.exclude_with_tables` use propext, Classical.choice and Quot.sound. |

The pinned [build manifest](../build/dependency_manifest.json) matches the inspected Lean 4.33.1 toolchain file and the nine package revisions at Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, including Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. No compatible Lean executable or endpoint objects were available in this checkout. No build, axiom check or consumer was run. The earlier narrow attempt stopped at 81 completed modules. The broad attempt stopped after 582 with the separate `Order67G11FrontierReduction` failure. Historical smoke results and the ≤24 archive do not verify this endpoint.

At **only** `5e293561975f2316af44f4aab2c2822dc96a08ac`, the original `Order67G11Rebuild.snapshot` routine and the independent import traversal agreed on **724** and **966**, each including four hash-checked archived reductions. All 724 are shared. The failed module is broad-only. For planning, the frozen closures of Order67Reduction, Order67LinkTrimming, Order67G11Colour and Order67G11CoreFacts contain 6, 7, 45 and 69 sources respectively. These are import counts. Actual proof dependencies require elaborated declarations.
