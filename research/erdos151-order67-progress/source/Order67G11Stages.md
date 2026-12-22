# The order-60 and order-67 reductions at thirteen highs

The [direct proof](Order67G11Proof.md) has a second implementation which explicitly uses both physical G12 stages. For an original K₄-free graph on 67 vertices with at most thirteen highs the conclusions are a safe set of size at least fourteen and a clique transversal of size at most 53. All the graph inputs in the following reduction have proofs.

## Three lower-order statements

The [conditional declarations](Order67Generalisation12Conditional.lean) take the following arguments before the original graph hypotheses. Open `Erdos151.Order67` for these names.

```lean
safe_fourteen_thirteen_high_two_stage
    (ceiling : Generalisation12.Luna.Ceiling 11 52)
    (rows11 : Generalisation12.Luna.WeightedRows G12.rawStage60 48 52)
    (rows12 : Generalisation12.Luna.WeightedRows G12.rawStage67 55 59)
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    ∃ T, 14 ≤ T.card ∧ Safe G T
```

The companion is `transversal_thirteen_high_two_stage`. [Substituting the proofs](Order67G11TwoStage.lean) gives `safe_fourteen_thirteen_high_via_two_stage` and `transversal_thirteen_high_via_two_stage` with just the last two hypotheses.

A [child](Order67Generalisation12RawPhysical.lean) is a finite labelled K₄-free graph of the stated safe cap, with forbidden degree at most ten and at most thirteen vertices of forbidden degree at least six. At the first order of each weighted row one may require at most twelve such vertices. The weights apply before or after pruning. Write B for the number of edges with inherited forbidden labels, M for the marked edges and e = B+M.

| Input | Exact statement on children | Proof |
|---|---|---|
| Ceiling | At safe cap 11 every order is at most 52 | [G11.ceiling52](Order67G11Ceilings.lean) |
| First row | At cap 11 and orders 48–52, P₃₁ ≥ 16,726, 17,018, 19,339, 20,757, 21,751 respectively | [G11.raw_rows60](Order67G11StageRows.lean) |
| Second row | At cap 12 and orders 55–59, P₃₁ ≥ 20,461, 22,748, 24,081, 25,519, 26,704 respectively | [G11.raw_rows67](Order67G11StageRows.lean) |

Here P₃₁ = 69e + 31B. The first row follows from P₃₉ and 2B ≤ 5q + 65 at order q. The second follows from the [weight-31 induction](Order67G11Bounds.lean). The ceiling uses exclusion at 53 and restriction to 53 vertices. The proofs of these inductive bounds use labelled edge transport, the two-colour comparison, critical graphs and local link estimates described in [the direct proof](Order67G11Proof.md#proving-the-lower-order-bounds). This removes dependence on exhaustive isomorphism catalogues and external numerical assumptions.

## Why these rows suffice

* At each root choose a single [SharedRoot](Order67Generalisation12SharedRoot.lean), with saturated link F, maximum independent set A, image I, residual edge bound w and compact profile (m,w*). The actual child is induced on the vertices outside the closed neighbourhood together with I. At marked degree zero take the empty set. Degree one is excluded by a triangle witness. The child has safe cap one lower, order q = n−1−d+|I| and high budget at most H minus the root's high indicator and the number of its high bare neighbours.
* The [physical calculation](Order67Generalisation12RawPhysical.lean) uses exactly those choices in the fixed-family deletion sum and the [contact estimate at general order and cap](Order67Generalisation12ChargeGeneral.lean). In particular the two inequalities m ≤ e(F) and w+m ≤ e(F)+w* imply the joint upper bound on 138a·w−200c·e(F) because 0 ≤ 138a ≤ 200c. A separate assertion w ≤ w* is unnecessary.
* With bare degree at most ten, the [profile scan](Order67Generalisation12RawScan.lean) proves both lower limits 48 and 55 and that the deleting root is high at each lower limit. The first upper limit is the cap-eleven ceiling. At order 60 the resulting contradiction supplies the [second ceiling](Order67Generalisation12Stages.lean). For larger labelled graphs, restrict to 60 vertices and prune unwitnessed marked edges before using the original-graph argument. The [pruning lemma](Order67Generalisation12Inherited.lean) preserves forbidden degrees and safe sets. Each edge removed lowers P₃₁ by exactly 69, so the lower bound transfers back.
* For an original graph with a bare degree above ten, the rank-free wrapper invokes the separate weight-37 estimate through fourteen highs. The [alternative rank-based wrapper](Order67G11RankTwoStage.lean) uses the existing two-rank reduction instead. At rank ten the ordinary independence number bounds the bare degree. At rank eleven the bound is ten and includes grade ten. Neither proof assumes a rank-eleven grade-nine ceiling.

The [arithmetic replay](Order67G11Stages.py) computes the following maxima. The population column maximizes over 0 through 13 highs. Each negative upper bound contradicts the sum of nonnegative aggregate contributions. The two wide variants extend the price at the final priced order by restriction.

| Order, cap | Child orders | Rows | Low | High | Population |
|---|---:|---:|---:|---:|---:|
| 60, 12 | 48–52 | 61 | −23,760 | 85,892 | −124 |
| 67, 13 | 55–59 | 94 | −15,904 | 66,054 | −114 |
| 60, 12 wide | 48–59 | 207 | −23,760 | 85,892 | −124 |
| 67, 13 wide | 55–66 | 261 | −78,884 | 325,339 | −30,329 |

The [wide endpoint](Order67G11WideClosed.lean) uses `G11.wide_weighted`. The four scans replace the older price targets. In these two narrow stages the first cap-eleven child has order 48, and the first cap-twelve child has order 55. The direct induction still prices orders 53 and 54, and the wide first stage also prices order 53 at cap eleven. The old order-55 inputs are also [proved separately](Order67G11Q55Historical.lean). With H ≤ 12 and forbidden degree at most ten, B ≤ 167. Since P₃₃ ≥ 21,920 and P₃₇ ≥ 20,955 for that same child, M ≥ 78 and hence P₃₀ ≥ 22,154, P₃₅ ≥ 21,438 and P₃₁ ≥ 22,076. No claim about the unused historical targets at 56–59 is required.

## Frozen verification of the two stages

The [archive](Order67G11StagesVerification.tar.gz) records proof revision `32d55c7008328d008651f45adb7cc8a115186fe9`. Lean 4.33.1 compiled the 149 imported project modules and the [driver](Order67Generalisation12ConditionalAudit.lean) in a new output directory. The transitive axiom check covered 4,545 declarations. All 12 endpoint types matched the expected signatures, including the lower-order parameters in the conditional declarations. The only reported axioms for the endpoints were `propext`, `Classical.choice` and `Quot.sound`. Four separate Python replays checked the numerical data.

| File | SHA-256 |
|---|---|
| Archive | `432f2bbca3071c287a1adfead082c11fc2db195efbcbf338c64753e242760356` |
| manifest.json | `b4b5056875cd4cba9f09833e8444825c53a2e2fcd3d2a8c04c3aeddc0c7c6482` |
| logs/Order67Generalisation12ConditionalAudit.log | `1da066fcafb09ab9f1bb416657495509b1277201aa8afbb93b7b0499f8af0b3f` |

The first command verifies the archived inputs, logs, signatures and replays. The other commands rebuild the pinned project sources using the [library prerequisites](Order67G11Proof.md#reproduction) and the archived upstream reductions.

```powershell
python -B Order67G11Evidence.py --archive Order67G11StagesVerification.tar.gz --sha256 432f2bbca3071c287a1adfead082c11fc2db195efbcbf338c64753e242760356 --replay
New-Item -ItemType Directory -Force .local/g11-record-stages
tar -xzf Order67G11StagesVerification.tar.gz -C .local/g11-record-stages
python -B Order67G11Rebuild.py --revision 32d55c7008328d008651f45adb7cc8a115186fe9 --target Order67Generalisation12ConditionalAudit --out .local/g11-recheck-stages --reductions .local/g11-record-stages
python -B Order67G11Evidence.py --build .local/g11-recheck-stages --archive .local/g11-recheck-stages.tar.gz --replay
```

## Supplementary rank check

The [rank audit](Order67G11RankAudit.lean) prints the original two-rank requirements, the rank-eleven degree theorem, the new conditional signature and the two unconditional endpoints via ranks. The [supplementary archive](Order67G11RankVerification.tar.gz) records source revision `7d0c58a56ffb2d97945de3c0c24e9b7b7bb10559` and the exact commands, compiler wrapper, five recompiled sources' hashes and five logs. It used cached older imports. The audit's module-name filter covered 5,262 imported modules and 117,516 declarations. Only `propext`, `Classical.choice` and `Quot.sound` were allowed. These counts describe the loaded environment and do not establish a revision-matched source rebuild of the historical rank tree.

| File | SHA-256 |
|---|---|
| Supplementary archive | `6e363ae0213b7b4f1c7ac9270e5e3b50c46e8cb0e3a464dcc01cc75f7edacc1f` |
| Order67G11RankAudit.log | `02dc3a65138f4fb051e6f155e52d7879c5e3a7de8395233e69e887456c4fdcda` |

### Reconstructing the rank inputs

Run `python -B Order67G11RankSources.py` to verify the [reconstructed inventory](Order67G11RankSources.py). An optional `--out <new-directory>` writes the inventory and the Lean sources. This requires both the proof revision and Git commit `ab885d105579e67f297e95169add61f58f2ac509` containing the archived rank logs. The reconstruction uses the four upstream reductions archived in the direct thirteen-high proof as candidate inputs. It regenerates 80 replay modules using blocks of 64, checks the generated assembly against Git, and follows the imports from the driver.

The resulting inventory contains 5,342 project sources including the driver. Its SHA-256 is `7db8f8e9972f59b2c0ca66f8970a5cc0502929ed466d05c33b02839975c7adc7`. Two details matter for interpreting the archived check.

* The old prefix filter left out 32 `AtlasCoverageStep` modules and 47 `AtlasRawStep` modules.
* The archived listing puts `Order67ThirteenHighElevenUniqueThreeSpokeHubTenFinish` before its import `Order67ThirteenHighElevenUniqueThreeSpokeHubTenSelected`. That order differs from the pinned source dependencies.

Consequently the supplementary check reports what Lean found in the loaded environment. Establishing the historical rank route from those exact sources would require a separate rebuild. The rank-free proof and the two physical stages have their own independent source builds.
