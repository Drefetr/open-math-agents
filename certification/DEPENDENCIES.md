# Bounded order-67 certification: dependencies and current scope

## Fixed mathematical target

Source snapshot: `Drefetr/open-math-agents`, commit
`bd98292575188b4356e04fbd81075f715d67d508` on `research/erdos-151`.

For a `K₄`-free graph `G` on `Fin 67`, let a vertex be high when its **ambient bare
degree** is at least six. The milestone is

> If `highCount G ≤ 13`, there is an ambient-safe set of at least fourteen vertices;
> consequently `G.cliqueTransversalNumber ≤ 53`.

An ambient-safe set contains neither a triangle nor an edge that has no common-neighbor
witness anywhere in the host graph. The claim is independent of the value of `H(67)`.
It does not require a result about hosts with fourteen or more highs, and does not settle
the full order-67 problem, all orders of the `K₄`-free variant, or the unrestricted conjecture.

The manuscript states the bounded result conditionally on packing and catalogue inputs.
The complete bounded result has **not** been certified by this package. Successful Lean
checking of a conditional wrapper verifies its stated implication, not its case parameters.
Consult the build/audit output for the current compilation status of individual modules.

## New bounded assembly

`Order67BoundedReduction.lean` imports the existing `Order67Reduction.lean` and adds:

| Declaration | Exact obligation or consequence |
|---|---|
| `safe_fourteen_of_exact_thirteen_independence_cases` | Assembles the explicit cases `α ≤ 9`, `10 ≤ α ≤ 12`, and `α = 13`, assuming exactly thirteen highs and ambient maximum degree at most thirteen. The case proofs are parameters. |
| `safe_fourteen_of_highCount_le_thirteen_of_cases` | Takes a safe-set theorem for at most twelve highs and a safe-set theorem for exactly thirteen highs under the degree cap; proves the bounded safe-set implication. |
| `transversal_le_53_of_highCount_le_thirteen_of_cases` | Applies the existing safe-set/transversal equivalence to the bounded safe-set result. |
| `highCount_ge_fourteen_of_no_safe_fourteen_of_cases` | Expresses the same conditional result as a restriction on counterexamples. |

There is no `many` parameter covering high counts at least fourteen. The original
`transversal_le_53_of_thirteen_high_cases` does have that parameter because its conclusion
covers all order-67 hosts; it is not the bounded milestone theorem.

The new wrapper derives the large-degree shortcut from the safe open neighborhood. It
derives `α ≤ 13` under the no-safe-fourteen assumption using the existing theorem
`indepNum_le_thirteen_of_no_safe_fourteen`. Neither fact is an unproved external input.
The `α ≤ 9` parameter includes smaller independence numbers intentionally: the assembly
does not silently use the predecessor's nontrivial lower bound `α ≥ 9`.

## Eleven-anchor numerical profiles

`Order67ElevenAnchorProfiles.lean` isolates the finite arithmetic obligation. Its theorem
`eleven_anchor_budget_le_73_profiles` takes explicit residual-order, edge-floor,
private-group, effective-sum and degree-budget inequalities and concludes membership
in the displayed list of 52 profiles. This covers every natural-number assignment to
those inequalities, rather than assuming that a hand-picked list is exhaustive.

The mathematical graph-to-inequality derivation remains separate. The theorem also does
not perform the adjacency enumeration for a profile or establish that a Python solver
correctly rejects a graph. Its arithmetic assumptions are intentionally visible in its
type. The source comment and the build report must be read with that scope.

## Eleven-anchor terminal: a graph implication

The manuscript's eleven-anchor refinement leaves one numerical/ordinary-link pattern at
effective sum 73: eleven independent anchors, a disjoint five-vertex residual, and two
distinct anchors adjacent to all five residual vertices; the other nine anchors have no
ordinary residual neighbors.

`Order67ElevenTerminal.lean` imports `Order67PrivateGroups.lean` and reuses its existing
`safe_fourteen_of_erase_two_and_link`. Its principal new theorem is
`safe_fourteen_of_eleven_two_full_links`. Its premises are exactly:

1. `G` is `K₄`-free;
2. `I` is ordinarily independent and `I.card = 11`;
3. `R.card = 5` and `I` and `R` are disjoint;
4. `u` and `v` are distinct members of `I`;
5. For every `a ∈ I` and `r ∈ R`, `G.Adj a r ↔ a = u ∨ a = v`.

Its conclusion is `∃ S, S.card = 14 ∧ Safe G S`. A stronger underlying theorem only
requires `u` to meet the entire residual and all anchor-residual edges to be supported on
`{u,v}`. `K₄`-freeness supplies triangle-freeness of the residual inside the neighborhood
of `u`; the same anchor witnesses that its edges are nonbare. The retained nine anchors
have no edges to the residual. Deleting `u,v` and adjoining `R` gives the required set.

This implication uses no packing floor, catalogue coverage, high-count restriction, or
assumption about `H`. It also does not assume the residual has exactly five edges: that
extra reported property is unnecessary for the terminal contradiction.

**Still missing for a graph-level eleven-anchor floor of 74:** prove that every eligible
graph induces one of the numerical profiles, that the finite adjacency encoding covers
every such graph configuration, and that every rejected encoded configuration is
incompatible with that graph or supplies a safe fourteen-set. The terminal theorem
disposes of the exceptional pattern once those bridges reach it; it does not establish
the bridges. A fully Lean-checked floor also requires a certified finite adjacency
exclusion result, including the anchor and private-group enumeration, either proved
directly or checked by a verified certificate checker. The Python replay and independent
residual-orbit audit are computational evidence, not that Lean theorem.

## Core upstream inputs to resolve

The initial manuscript inputs are in `Erdos 151 Order 67 Proof.md`, under
“Inputs from the written frontier”. The predecessor snapshot is
`Ed721/open-math-agents@8c4952e8c7c9491a5db3fcabafb497442c21727d`.

| Input family | Exact mathematical content needed | Status at the source snapshot |
|---|---|---|
| Ordinary independence lower bound | Under the order-67 no-safe-fourteen setup, `α(G) ≥ 9`. | Imported written predecessor argument; needs its proved declaration or an explicit conditional premise. |
| Initial packing | Bare-degree sums at least `54,69,82,95` on maximum ordinary independent sets of sizes `10,11,12,13`, plus the initial nine-anchor bound. | Written predecessor inputs. A dependency audit may eliminate weaker bounds superseded below. |
| Effective packing | Stronger floors `52,63,74,84,95` at sizes `9,10,11,12,13` for the exact locality class used by enlargement arguments. | Written arguments and finite checks, with partial Lean graph/counting/arithmetic support. The complete floor chain is not proved by the wrappers. |
| Concentration | Every vertex has at most eight low bare neighbors under the no-safe-fourteen setup. | Pinned predecessor concentration check and graph argument. |
| Earliest high counts | Exclusion of zero highs, one high, and the adjacent two-high case at `α = 10`. | Pinned predecessor; needed if the existing case chain is retained. |
| Residual density/shape | Ramsey bounds, edge floors and special residual-graph exclusions used in each retained branch. | Some analytic bounds are formalized in `Order67ResidualDensity.lean`; others depend on published catalogues and replay. |
| Catalogue coverage | Every eligible residual graph occurs in the exact catalogue rows used, up to the stated equivalence. | Published external completeness premise unless separately certified. File hashes do not prove completeness. |

For effective packing, **ordinary locality is not ordinary independence alone**.
`OrdinaryLocal G I` in `Order67OrdinaryEnlargement.lean` means that `I` dominates every
outside vertex and that each ordinary-private fiber is a clique. Keep the independent-set
premise separate. Every application to an enlarged set must establish these hypotheses
or continue enlarging it. A theorem only about maximum independent sets cannot silently
replace the stronger local theorem used in the manuscript.

The replay's `P_i` are **bare-private groups**, defined by an outsider's unique bare
contact into the anchor set. The locality hypothesis above concerns **ordinary-private
fibers**, defined using ordinary contacts. Keep both definitions explicit in the encoding.
One necessary-condition check follows immediately: if `p ∈ P_i`, then `p-i` is ambient
bare. A vertex `r` adjacent to both `p` and `i` would witness that this edge is nonbare.
Thus the residual neighborhood of `p` is disjoint from the ordinary anchor link
`A_i = R ∩ N_G(i)`. This justifies the `m & anchor_mask` rejection in
`Order67ElevenAnchorCheck.py`. This is a reviewed definition-level argument; the complete
encoding and finite exclusion remain to be certified.

## Case coverage to assemble

The bounded manuscript ends at “Conclusion for thirteen highs”, immediately before
“Initial bounds at fourteen highs”. At the pinned snapshot these are lines 9136 and 9140.

| Case block | Source sections | Remaining assembly task |
|---|---|---|
| High counts zero and one | Pinned predecessor, cited in the input section | Import or formalize the precise exclusions. |
| Exactly two | “The low induced graph has independence number eight” through “Replay and evidence” | Link graph premises, catalogue facts and both independence cases. |
| Exactly three through eleven | Named high-count sections through “Conclusion for eleven highs” | Prove the retained cases and their exhaustive splits. |
| Exactly twelve | “Initial bounds at twelve highs” through “Conclusion for twelve highs” | Supply the `≤12` case theorem, also using all earlier counts. |
| Exactly thirteen | “Initial bounds at thirteen highs” through “Conclusion for thirteen highs” | Close ordinary independence `9,10,11,12,13`; the independence-twelve argument has separate eight-spoke/no-eight-spoke branches. |

The conditional bounded wrapper can be checked before those case theorems are finished.
It is useful infrastructure and must continue to be described as conditional.

## Build and acceptance boundary

The existing research pins are Lean `v4.33.1`, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, and Formal Conjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The principal imported OMA reduction is
`lefttosolve2/open-math-agents@6bef7974d2009fbeb8930fb7a6b84153e09656aa`, path
`reductions/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R3.lean`,
SHA-256 `1199c8a1a89c9e39869a5d501088f5d1fa4adf80b08a9ee1ac6cf9238fe70fc1`.
Its remaining imported source closure must also be pinned by the build runner;
a mutable branch is insufficient.

Audit each delivered theorem's actual dependency closure with `#print axioms` in a
separate audit file. The desired output contains only the ordinary foundations
`propext`, `Classical.choice`, and `Quot.sound` as applicable, and no `sorryAx` or added
axioms. This audit does not discharge explicit theorem parameters. Record the theorem
type alongside its axioms so those parameters remain visible.

The next graph-level milestone for the eleven-anchor slice is a theorem of effective
bare sum at least 74 with all graph-to-profile and profile-to-adjacency obligations
discharged. The larger bounded milestone additionally needs all case theorems above.
