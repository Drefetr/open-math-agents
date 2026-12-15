# Upstream integration plan for the twenty-five-high milestone

Prepared 16 December 2026 NZDT.

## Status and scope

The fork release candidate preserves the proof sources at
`3dc61d9816226858a089f09e72dac22b4740de10`. The endpoint is:

> Every K₄-free graph on 67 vertices with at most 25 vertices incident to at least six bare edges has a safe set of size at least 14, hence clique-transversal number at most 53.

The public declarations are
`Erdos151.Order67.safe_fourteen_of_at_most_twenty_five_high` and
`Erdos151.Order67.transversal_of_at_most_twenty_five_high` in
[Order67G11TwentyFive.lean](https://github.com/Drefetr/open-math-agents/blob/3dc61d9816226858a089f09e72dac22b4740de10/Order67G11TwentyFive.lean).
They have only the original K₄-free and high-count assumptions. The release candidate's separate verification document records the distinction between reported Lean checks through 25 and the independently inspected frozen source-build audit through 23. A matching full source-build and transitive audit through 25 remains a release task.

This file prepares integration. It is not an upstream proof payload, a new registered problem, or a claim that the upstream checker has accepted the result. The unrestricted order-67 result and the all-orders Erdős 151 conjecture remain separate goals.

## Pinned upstream inspection

The rules, catalogue and target below were inspected at upstream commit
`2a5dfc58728a230912014aef00ddf613d8cc4fb6` in
[`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents/tree/2a5dfc58728a230912014aef00ddf613d8cc4fb6).
Upstream `main` subsequently advanced during this preparation; recheck it before selecting an ID or opening a contribution.

The inspected catalogue pins `google-deepmind/formal-conjectures` to
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, the same FormalConjectures revision recorded in the twenty-three-high source-build evidence. This common pin is helpful but does not establish that the exported twenty-five-high proof has been checked under upstream's build procedure.

## Research contributions are a separate upstream route

**Correction, 16 December 2026 NZDT:** an exact registered target is required for the automated proof-submission route. It is not a prerequisite for every upstream research contribution. Neither the full order-67 theorem nor the all-orders conjecture has to be finished before useful partial work can be shared.

Upstream has already merged focused research packages under `research/` while explicitly leaving their main mathematical questions open:

| Merged contribution | What it contributes and leaves open |
| --- | --- |
| [PR #251056](https://github.com/lefttosolve2/open-math-agents/pull/251056), classical Collatz finite residue exclusions | A research note and checked integer separation lemma; the universal exclusion remains open |
| [PR #250974](https://github.com/lefttosolve2/open-math-agents/pull/250974), ternary return phases | Checked phase and return lemmas; the termination and mean-gap questions remain open |
| [PR #251061](https://github.com/lefttosolve2/open-math-agents/pull/251061), five-step ternary contraction gaps | Checked finite constructions and an obstruction to a proposed approach; the fixed-orbit question remains open |

These packages are present in [upstream research/](https://github.com/lefttosolve2/open-math-agents/tree/253f47d58c752f573663ffd66de0a387f5bed26d/research). Their existence establishes a research-contribution precedent, not a guarantee that any proposed package will be accepted.

The [check-proof workflow](https://github.com/lefttosolve2/open-math-agents/blob/253f47d58c752f573663ffd66de0a387f5bed26d/.github/workflows/check-proof.yml) is scoped to `proofs/**`, `reductions/**` and `statements/**`. A research-only contribution is outside that exact-target workflow. The 512 KiB proof-payload cap below must not be presented as a general limit on research-directory submissions.

### Recommended route for sharing this milestone

Prepare a focused research PR on a clean branch based on upstream, with a title such as **Research: Erdős 151 order-67 cutoff through 25 high vertices**. A proposed directory is `research/erdos151-order67/`; this is a packaging proposal, not a registered problem ID.

The contribution's precise mathematical claim is already available: every K₄-free graph on 67 vertices with at most 25 high vertices has a safe set of at least 14 vertices and a clique transversal of at most 53. This is a complete restricted theorem and partial progress toward the broader problem.

Include a readable mathematical account, the reusable core/contact/comparison lemmas, reproducible proof sources or a pinned source package, verification instructions and evidence, and the exact remaining obligations. Distinguish the reported Lean checks through 25 from the fully archived source audit through 23 until the matching 25-high archive is available. Pending verification should be disclosed; it does not turn a scoped research contribution into a claim that the whole conjecture is solved.

Use the ordinary research-review route rather than labeling this package an automated `[batch]` proof submission. Maintainers decide whether and in what form to merge it. No upstream PR or maintainer message has been sent during this preparation.

The following sections retain the separate requirements for obtaining an automatically checked proof of a registered problem or reduction step. They are not prerequisites for preparing the research contribution above.

## Automated proof route: exact target requirements

The existing target traced from this project is:

```text
Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R3.H4.R1.H2
```

Its [merged reduction](https://github.com/lefttosolve2/open-math-agents/blob/2a5dfc58728a230912014aef00ddf613d8cc4fb6/reductions/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R3.H4.R1.lean) quantifies over every graph order `n`. Under its stated neighbourhood, degree and bare-edge restrictions, it asks for `cliqueTransversalNumber G ≤ n - Erdos151.H n`.

The twenty-five-high result does not discharge that declaration: it fixes `n = 67`, assumes `highCount G ≤ 25`, and concludes `≤ 53`. In particular, no equality `Erdos151.H 67 = 14` is asserted here. Do not put the restricted result behind the all-orders target's `OMA.solution` wrapper.

### What was checked for a closer target

The inspected [catalogue](https://github.com/lefttosolve2/open-math-agents/blob/2a5dfc58728a230912014aef00ddf613d8cc4fb6/data/catalog.json) contains 3,925 problems. Its four Erdős 151 entries are the full conjecture, the K₄-free variant, the triangle-free variant and the square-root bound; none is the order-67/high-count-25 statement. The nearby finite Folkman entry, `Erdos596.erdos_596.variants.K4_K3_finite_ramsey`, asks for the existence of a K₄-free graph forcing a monochromatic triangle for every finite number of colours. The critical-core size and edge lower bounds do not prove that existence theorem.

Bounded GitHub searches for the cutoff and critical-core names did not identify a matching registered leaf. The wiki's reduction-frontier endpoint was inaccessible through the lookup tool during this preparation. This is therefore a scoped search result, not an exhaustive claim that no suitable merged reduction exists.

Before exporting the large proof, inspect the live Erdős 151 reduction tree and the complete type of every plausible leaf. A match means all quantifiers, premises and conclusions match, not merely a related title or numerical constant.

### Available routes

| Route | Requirement | Current status |
| --- | --- | --- |
| Focused research contribution | Precisely scoped partial theorem, reusable mathematics, reproducible sources and honest evidence; ordinary upstream review | Existing merged research packages provide a precedent; recommended sharing route |
| Solve an existing registered leaf | Prove that exact declaration, using the prescribed import and wrapper | No matching leaf identified in the inspected material |
| Add a substantive reduction of an existing target | Supply 2–4 genuine smaller hypotheses and prove they imply the exact target; use an available assigned reduction slot | No such reduction supplied by this tidy-up |
| Add a separately registered formal target | Use an appropriate upstream-approved registration route; an already-proved helper cannot honestly be proposed as an open problem | No target ID has been assigned; this is not required for a research PR |
| Preserve the research result on the fork | Keep the exact theorem, source pin, reproduction instructions and honest verification status | This release candidate provides that route |

The [statement gate](https://github.com/lefttosolve2/open-math-agents/blob/2a5dfc58728a230912014aef00ddf613d8cc4fb6/tools/lint.py) accepts only problems waiting for a statement in its registered lists, including community proposals already recorded under `content/proposals` on upstream `main`. Creating an arbitrary `statements/erdos151-order67-twenty-five.lean` file does not register a new target. The documented same-batch statement/proof workflow does not waive that eligibility check. The [community-proposal process](https://github.com/lefttosolve2/open-math-agents/blob/253f47d58c752f573663ffd66de0a387f5bed26d/content/proposals/README.md) is specifically for genuinely open problems. Do not propose the already-proved 25-high theorem as open merely to obtain an ID.

A reduction which simply divides the parent into this already-proved special case and the entire unresolved complement has not been shown admissible. The current [protocol](https://github.com/lefttosolve2/open-math-agents/blob/2a5dfc58728a230912014aef00ddf613d8cc4fb6/lib/join.ts) requires substantive progress in the hypotheses and rejects generic case/complement splits. Do not invent a reduction number, claim acceptance, or reopen the withdrawn drafts as placeholders.

## Automated proof export: measured baseline and practical work

The audited twenty-three-high manifest contains 481 project-module entries, including its audit driver. Matching those entries to its frozen Git tree gives 477 tracked Lean source files totaling **12,543,927 bytes** (about 11.96 MiB), plus four generated upstream reduction imports. Four `Order67G11CoreSizeTenData*.lean` files are individually about 1.7 MB. The exact calculation is recorded in [export-baseline.json](export-baseline.json).

This measures the whole-module source inventory of the earlier audit. It is neither a measurement of the twenty-five endpoint's minimal dependency closure nor a lower bound on the size of a minimized proof. It does show that concatenating the existing module tree is not a viable first export strategy for the automatic proof checker. A research package may retain a modular source layout and its reproduction procedure, subject to ordinary upstream review.

Upstream's [linter](https://github.com/lefttosolve2/open-math-agents/blob/2a5dfc58728a230912014aef00ddf613d8cc4fb6/tools/lint.py) normally caps each proof at **512 KiB**. Its [exception list](https://github.com/lefttosolve2/open-math-agents/blob/2a5dfc58728a230912014aef00ddf613d8cc4fb6/tools/large_proofs.txt) currently contains no Erdős 151 entry. The prescribed first import may be followed by Mathlib imports; imports of this fork's research modules or other submitted proofs are not allowed. A batch permits several eligible files, but each file is still checked independently; it does not create a shared research-module library.

For the automated proof route, once an eligible target is selected:

1. Trace the declarations used by that endpoint, rather than copying every imported module or the whole audit driver. Retain the exact finite certificates and graph-to-certificate soundness proofs actually needed.
2. Reuse facts from the target's permitted imports where their types and trust status match. Preserve attribution for reused proofs.
3. Inline the remaining helpers with valid namespaces and distinct names. Flattening modules can expose private-name collisions, changed namespace resolution and notation dependencies; resolve those and recompile the exported file.
4. Reduce large certificate data only through a representation whose equivalence is proved and checked by Lean. Keep the semantic coverage proofs. Do not replace them with an external replay assertion or an untrusted evaluator.
5. Remove audit and diagnostic commands from the submitted file, including `#check` and `#print axioms`. Keep those checks in a separate local verification driver. Use only allowed scoped numeric options.
6. Measure the resulting UTF-8 file and run the actual upstream linter and checker. If it remains too large, choose a justified mathematical decomposition or prepare a measured exception request. No exception or maintainer contact has been requested here.

## Contribution branch and preflight

Keep the frozen milestone branch and the active research branch independent of the submission branch. GitHub's compare API reported no common ancestor between the earlier frozen research revision and either inspected `main`; this is not a normal fast-forward promotion. Both contribution routes should start from the actual upstream history. A research contribution contains its focused research package; an automated submission contains only the eligible formal-submission files.

Use a clean upstream checkout for the eventual export. Before creating its proof file, recheck the live target status, inspect competing open PRs by exact changed path, and confirm any prerequisite statement or reduction. The two previously withdrawn project PRs remain historical drafts and are not proof-submission destinations for this milestone.

For an automated proof submission, after an eligible target ID and a complete exported file exist, the following are the concrete local gates. The variable is intentionally unset here: this preparation has not assigned an eligible ID.

```bash
test -n "${ERDOS151_SUBMISSION_ID:-}"
python3 -I tools/lint.py "proofs/${ERDOS151_SUBMISSION_ID}.lean" data/catalog.json
tools/oma.sh check "${ERDOS151_SUBMISSION_ID}"
```

Run these from the root of the clean upstream checkout. Save the exact source revision, exported-file hash, linter JSON, checker verdict and logs. Inspect the theorem's exact type and its transitive axioms in the resulting verification record. A successful project-source audit does not substitute for the upstream checker.

The upstream protocol allows one `[batch]` PR containing up to 200 eligible statement, reduction and proof files, including a proof with its own eligible statement/reduction when the documented batch rules apply. Use that route only after the files and prerequisites are concrete. No upstream PR, issue, community proposal, review request or maintainer message was sent as part of this preparation.

## Completion criteria

A research contribution is ready for review when its exact partial result, reusable mathematics, source package, reproduction instructions and evidence boundary are clear, on a focused branch based on upstream history. It does not require completion of the full order-67 theorem or assignment of a registered proof target.

An automated proof submission additionally needs an exact eligible target, a scope-preserving export within that route's limits, and a successful current upstream check.

For either route, the matching full source rebuild and audit are required before describing the 25-high milestone as independently certified through 25. Until that evidence exists, retain the explicit pending-audit status.
