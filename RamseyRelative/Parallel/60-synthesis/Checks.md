# Verification scope and replay

## Git provenance

The source was [research/rr-48-synthesis](https://github.com/Drefetr/open-math-agents/blob/ef91ca1297a9101534ebece183f110f9645d2282/RamseyRelative/Parallel/48-synthesis/README.md) at `ef91ca1297a9101534ebece183f110f9645d2282`, unchanged from the reference. The round-five sources live on separate branches. [Sources.json](Sources.json) pins their exact heads, ordered histories and blob IDs. The reconciliation checked the Git parent chain, merge base, ahead/behind and file status for each head. Every difference from the source is an addition inside the corresponding assigned directory. All listed texts were retrieved at their pins and their Git blob IDs recomputed over UTF-8 bytes including the Git header. No agent branch is merged. Staging copies their directories only into a new disposable overlay.

## Lean

The relevant namespace is `Erdos151.RamseyRelative.Gap`. The order function `M` is constructed over enumerated finite simple graphs. [Threshold.lean](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Threshold.lean) proves the threshold characterisation, so these are unconditional graph-order statements. The comparison can forget every original label. The selected interfaces are as follows.

| Module | Declarations | Scope |
|---|---|---|
| [Gap](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Gap.lean) | `four_point`, `ramsey_gap`, `iterated_gap` | Arbitrary input at cap $q\ge3$, four more vertices with a reusable square |
| [Balanced](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Balanced.lean) | `two_block_witness`, `two_block_iterated` | Exact-order witness and lower bound on maximum order |
| [Budget](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Budget.lean) | `merge_credit`, `budget_gap`, `closed_budget` | Uniform deletion and neighbourhood estimates |
| [Circulants](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Circulants.lean) | `thirteen_good`, `thirtyFive_good` | Explicit triangle-free orders 13 and 35 at caps 4 and 8 |
| [Strengthened](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Strengthened.lean) | `strong_gap`, `gap_four`, `gap_eight`, `strong_repair` | Stronger budgets and realizations at any covered target order |
| [FourDegrees](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/FourDegrees.lean) | `degree_sum_four`, `degree_sum_eight` | Independent tuples, including equality consequences |

The published [first](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Replay.txt), [merge](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/MergeReplay.txt) and [credit](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/CreditReplay.txt) transcripts record Lean 4.33.1 (819816b2), with 20, 31 and 37 modules respectively. The last transcript includes the individual kernel replays and `leanchecker -v --fresh AuditCredit` with imports. The three lists have 55, 29 and 31 public theorem reports, respectively. The first transcript additionally prints dependencies for earlier modules.

**What was rechecked here.** The execution environment failed before opening a shell. The source and transcripts were read via GitHub. I retrieved the eight imported Lean sources, checked the seven input checksums of 47, applied the two exact Capacity substitutions in memory and matched all staged SHA-256 values in all three transcripts. I checked the reported axiom names against `propext`, `Classical.choice` and `Quot.sound`, the presence of audit names in the reports, and the sources for placeholder declarations and `native_decide`. This is an integrity and scope check of the published Lean run. No fresh Lean invocation is claimed in 60. In particular the 35-vertex graph check proves a graph order lower bound. It does not formalise the projection lemma, the fifteen-site replacement or the price construction.

## Independent finite checks executed here

[profiles.js](profiles.js) and [projection.js](projection.js) were run as plain JavaScript in V8 using a log sink. The recorded results are [Profiles.txt](Profiles.txt) and [Projection.txt](Projection.txt). There are no packages, downloaded solver decisions, or randomized assumptions. For the mask scan a deterministic permutation only changes the order of checking whether a support was missed.

* For 52 the 15-vertex graph has 856 independent sets. The 1,024 availability pairs have slack multiplicities $194,482,297,49,2$ at slack zero through four, agreeing with the [published profile](https://github.com/Drefetr/open-math-agents/blob/3f8d148c3f4202e87a932a8b3094289f618b26af/RamseyRelative/Parallel/52-six/Replay.txt). The rank argument converting a signed side into those profiles remains a paper step.
* For 54 the 33 edges and all 16 external incidence patterns give the stated bounds on the 15 sites. [Ports](Ports.md) describes a separate exhaustive limitation on the proof rule. The review also independently reproduced the four small site counts of 50 and checked the conditional 16-site graph and both orientations of the four link tables of 54.
* For 57 the two strict entropy estimates in [Centres §5](https://github.com/Drefetr/open-math-agents/blob/ec96887dc651a428d7398f4a6a75483e5f1ecac2/RamseyRelative/Parallel/57-amplify/Centres.md) were rechecked as integer cross-products. This verifies the arithmetic, leaving the probability and geometry arguments as paper proofs.
* For 58 the independent program builds the circulants by distance, checks structural hypotheses and enumerates all independent supports. It visits every mask of affordable induced edge count exactly once by increasing vertex order. Adding vertices cannot decrease this count. For a pair of hits it prices the union using the edge count of their intersection and includes repetitions. For every damage set $D$ it counts the lost single-layer indices directly. If loss is at most $|D|$, the already checked outside inequality suffices. Otherwise every eligible $X$ with $X\setminus S\subseteq D$ receives the full insertion-charge test from [Eight §2](../48-synthesis/Eight.md). No precomputed eligible list is used. At order 35 and budget seven the scan visits 66,884,038 affordable masks, finds 4,568 hits and 176,525 compatible pairs, and handles 553,122 nonautomatic refinements. It also covers order 13 at budget three and order 35 at budget four. The counts agree with the relevant parts of [58's controls](https://github.com/Drefetr/open-math-agents/blob/3128f82d9571637ff46daeb236dbcf63f2dfa157/RamseyRelative/Parallel/58-audit/Replay.txt). The negative and corruption tests in that transcript are agent-reported.

## Reproduce

From a clone of the fork with the synthesis checked out, make sure the pinned objects are available. The example fetch uses a local namespace for the research refs and no force option. The JS checks alone need a modern Node runtime. The full scripts need Bash, Python 3.12 with assertions enabled, Git, GNU timeout and coreutils, patch, g++ with C++17 and the pinned Lean toolchain for the optional final step.

~~~bash
git fetch --no-tags origin 'refs/heads/research/rr-*:refs/remotes/origin/research/rr-*'
d=RamseyRelative/Parallel/60-synthesis
node "$d/profiles.js" | diff -u "$d/Profiles.txt" -
node "$d/projection.js" | diff -u "$d/Projection.txt" -
bash "$d/replay.sh" --lean
~~~

The wrapper stages through 59, runs both independent scripts with wall limits 180 and 600 seconds, invokes the pinned checks of 50, 52, 54, 56 and 58 and optionally rebuilds 59. Omit `--lean` to skip that last step. It leaves the checkout unchanged and removes the disposable tree. The shell and Python wrapper has not run in this reconciliation environment. A missing pin, failure or timeout is unknown. For full Lean details see [59's replay instructions](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Credit.md).
