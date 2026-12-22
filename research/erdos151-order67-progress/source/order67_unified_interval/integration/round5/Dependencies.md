# Dependency ledger and transfer rules

## Reproducibility boundary

The immutable comparison is `96ac27ea986b23e75eeb0a1afb66978af37bc26c` on `research/order67-ten-high`. All sources below are read from that tree. The revision column records where the relevant result entered the branch. [Inputs.sha256](Inputs.sha256) pins the data and direct replay dependencies including the packed larger-support cache. [Outputs.sha256](Outputs.sha256) pins the numerical baseline. A digest proves identity only. The older [round-four ledger](../round4/Dependencies.md) applies except where supplanted below.

| Revision | Input and scope |
|---|---|
| `86a6171c60eae83f2e6129f045c76c40ff8315eb` | [No14](../../simultaneous_selection/transition/No14.md), [mixed price inputs](../../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/TenPrice.md), [original transport](../Transport.md) and [joint search](../JointProof.md). |
| `dd46d39cb86b97752d6ef05207765e69e42551b4` | [Conditional v1 points](../round3/v1/Points.csv.gz) at fixed slack, defect, bare count and mixed count. |
| `cd64c057e23318c2c8f2a463bd1a910a46d6cfbb` | [Embedded order, degree and neighbour bounds](../../critical_transfer/round3/README.md), seeds and prior path bound. |
| `d2c5dd79d6b0a9bdca5d6a9dbf6e5c104fb8fd96` | [Simultaneous selection](../../simultaneous_selection/round3/README.md), route and common support data. |
| `d0dce79e582e94ed1aec8652db5defb6e1566886` | [v3 joint projection](../round3/v3/README.md) after the order-31 star test, original route inputs and baseline signed results. |
| `124095dc99a4bf61074b1d602e31d0ffe993d799` | [110 restricted fibre](../../hall/edge110/README.md) after the 111 exclusion. |
| `c3e065518a4cc107907596756c83ef8a1992e30f` | [Four bare](../../hall/edge110/round4/four_bare/README.md), including corrected restoration pruning. |
| `14de817512bec80fc67953600e0d25a2ed8711eb` | [Small-bare pure](../../hall/edge110/round4/pure/README.md) at the completed endpoint. |
| `da75556890b7bf1933168f7baf8892a980356746` | [Three bare](../../hall/edge110/round4/three_bare/README.md) at induced e = 20 with all-high exterior. |
| `55c63dcaeb89688e319f2692d19b733654cc3387` | [Simultaneous path test](../../path_boundary/Joint108.md) at 108 edges. |
| `2fd34a70901242305b4b705a00f63db243b2f218` | [Endpoint42](../../path_boundary/Endpoint42.md) closes induced 110 by the 588-row intersection. |
| `bc89de401890c77589afc99631922513427e2ba7` | [Existing 109 filter](../../hall/edge109/README.md). Only the published tests and their arithmetic replay are used. |
| `87a47405bad9fb82dd1c1c2ce66d7753643574f1` | [Individual witness floor](../../critical_transfer/round4/README.md) and path boundary argument. Its earlier open 110 description is superseded. Its exploratory SAT timeouts are unresolved and supply no deletions. |
| `5d0a7d712b599d5ebbe2b0042518dadeb418a346` | [Round-four replay](../round4/Replay.sh) and join code. |
| `848f9800a1fa1c27220cb5d95247f2fd06714628` | [Round-four masks](../round4/Masks42.csv.gz), [support data](../round4/Support25.csv.gz), signed and reduced tables. |
| `96ac27ea986b23e75eeb0a1afb66978af37bc26c` | [Round-four audit](../round4/README.md) and manifests. |

## What each certificate establishes

The [middle reduction](../MiddleAudit.md) and the [historical transport](../Transport.md) are imported. Colourability of an exterior, minimum critical order, critical degree, completion, ambient labels and old restoration bounds enter exactly as in the linked proofs. No stronger reduced assumption is imposed on an original host. For original 33 one must pass through the actual common transport, then apply reduced tests separately to each completed host. Colourable cases get no new restrictions from this calculation.

1. [Floor.sh](Floor.sh) regenerates the seeds with a fixed digest, runs the existing links and both 108 certificates and independently checks the [all-population argument](Floor.md). The unchanged historical links executable emits several sizes. Only its 108 output enters the witness floor. No choice of a degree population at 109 is made here.
2. [Endpoint.sh](Endpoint.sh) replays the published weights, 110 masks, 109 paths and exterior charges and checks all 2,782 gaps a second way. It uses exact fractions or integers. See [Endpoint.md](Endpoint.md). The historical option reruns the full published three-bare driver, including the corrected restoration audit. The round-four quick driver separately checks earlier costs and masks. The older one-bare and specialist censuses remain imported in these modes. Their complete legacy command is in [round four](../round4/README.md).
3. [Wide.py](Wide.py) reconstructs X values one at a time. The cache was checked against the historical layer build. The [fixed-X proof](Wide.md) justifies keeping the order ≥26 keys unchanged before any later specialist tests. At a = 25 and H < 42 [Baseline.py](Baseline.py) reprojects each of the three historical support columns at fixed (H,E,e,D,aa,u,m) and compares each OR with Records25. At H = 42 it checks every original key against v3. The 109 allowance is intersected before any OR. [Verify.py](Verify.py) uses explicit sets of X values to check the result. For example, adding X = 138 to (42,25,18,18,18,1) passes the extrema and near tests but fails this check.
4. [Signed.py](Signed.py) reconstitutes the original route index, the oriented debts, inactive positions, support defect and original bare count. It verifies every marginal and sum mask and the signed bounds. As explained in [Signed.md](Signed.md), original prices are upper envelopes. There is no claim that the witnesses to different component optima coincide.
5. [Transfer.lean](Transfer.lean) checks the five numerical deductions given their hypotheses with Lean 4.33.1 and reports the axioms. The graph theory, all searches, data parsing, joins and the reductions themselves remain mathematical and computer-assisted dependencies outside Lean.

## Round-five intake

At the comparison fetch all five paths in [Intake.csv](Intake.csv) were absent. [Impact.csv](Impact.csv) measures applied removals. Signed removals for each pending stream, cumulatively and in overlap, are all zero. No timeout, absent key or unpublished statement is a negative certificate.

[The importer](Intake.py) runs after the baseline. To check a later checkout, fetch into a separate worktree, run the same replay and inspect the reported path revisions. Unreviewed paths are quarantined. Register a stream only after exact replay and proof review. The registry binds its last path commit, domain, relative table path and SHA-256. Accepted tables must include all key fields, input_Xmask, retained_Xmask and certificate. Supply a verified adapter for a different source schema. An absent row is unchanged. A duplicate, wrong input mask, added bit, absent certificate or wrong pinned revision rejects the entire stream.

The record domain is (H,a,E,D,e,j). A record bit may fall only by a universal implication or by rejecting every finer choice. The support domain is (H,E,e,D,aa,u,m) at a = 25 and H < 42. The histogram domain is (E,e,D,aa,u,m5,m6,m7) at H = 42. Intersect at the finest shared domain before OR. Tests conditional on an additional variable must retain that variable or supply only a proved outer approximation. In particular a proposed restriction on one minimal witness, one distribution of mixed degrees, one extremizer or one completed sign cannot be registered as a universal record test.

For each reviewed reduced stream the importer computes standalone, incremental and cumulative effects from the same baseline. Record and pair overlap is measured by set intersection. Two complementary cuts on refinements can remove a bit neither would remove alone. A regression test exercises this case. Approved universal mask changes are passed to both signed orientations before the common join. A new sign-specific condition requires an explicit adapter before any affected compression in Signed.py. It must use transport ID, original ID and shared support fields, never a reduced key alone. Unregistered signed cuts have no effect.

For direct inspection run `python3 -B Intake.py OUT` after copying Records.csv.gz and Masks42.csv.gz to a scratch directory OUT. It emits Intake.csv, Impact.csv, Changes.csv and Live.csv.gz there, plus LivePaired.csv.gz if a reduced rule is registered. These files are separate from the frozen comparison. An updated integration needs the reviewed evidence and new output digests before publication.
