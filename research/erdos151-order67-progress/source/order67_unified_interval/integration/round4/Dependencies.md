# Dependency ledger · Round four

## Version boundary

All paths below start at `order67_unified_interval/`. The [input digests](Inputs.sha256) and [output digests](Outputs.sha256) cover the imported replay files, the packed structural search and the frozen machine results. The proofs depend on prior graph results as listed here. The hashes certify data identity alone.

| Revision | What is used |
|---|---|
| `96fccb65b0118e95225eca70b66634459e887db0` | [Overlapping neighbourhoods](../../hall/Order67OverlapHall.md). In a saturated link, deleting the exterior neighbours of a compatible set of insertions costs at least the number inserted. The singleton capacity is one at a pure vertex, two in general. This statement alone cannot charge deficient centres. |
| `b7795e339263eb9d9644ea8a15e49a49161441f3` | [Private comparisons](../round3/Private.md), using 40 at order 16 with eight anchors. [Earlier dependencies](../round3/Dependencies.md) include critical order, original signing, Hall and pure-family inputs. |
| `cd64c057e23318c2c8f2a463bd1a910a46d6cfbb` | [Critical ceiling](../../critical_transfer/round3/README.md), local degree and neighbour-excess bounds, [bare endpoint payments](../../critical_transfer/round3/Bare.md) and the [two-bare seven](../../critical_transfer/round3/TwoBare.md). |
| `c226e68f8d9a16475ff3fdffeb88b78c87e17cc3` | [Inactive recurrence](../../inactive_recurrence/round3/README.md) and fixed-X enumeration. The historical later-pair prune in RestoreExtra is replaced as described below. |
| `e7c4f8cc9d76066632cd8d687450b575134d5fa7` | [Exterior comparison and weighted floors](../../active_contacts/round3/Weighted.md), independent-set costs, [safe-six cap](../../active_contacts/round3/TwoBare.md) and upper envelopes. |
| `d0dce79e582e94ed1aec8652db5defb6e1566886` | [v3](../round3/v3/README.md) including Hist42, Joint3, both signed inputs, Paired3 and the active-order prefixes. The earlier Star and support proofs are retained. |
| `d2c5dd79d6b0a9bdca5d6a9dbf6e5c104fb8fd96` | [Simultaneous selection](../../simultaneous_selection/round3/README.md) for the original endpoints. The joint comparison uses the frozen support and route inputs in v3. |
| `85df063c53290feeb7e3665348f5343fbe1a4a84` | [Saturated 111-edge argument](../../hall/edge111/Order67Hall111.md), rational prices, verifier and impact. |
| `fd4733e0f980457ed08f4e99477b0ca6b196b74b` | [Restoration and prices](../../hall/edge111/Saturation/README.md), reducing the 111-edge case to saturation. |
| `124095dc99a4bf61074b1d602e31d0ffe993d799` | Comparison tip. [110-edge restriction](../../hall/edge110/README.md) and the 588 input rows to which each e = 20 specialist applies. |

## Specialist intake

Last research tip at intake was `14de817512bec80fc67953600e0d25a2ed8711eb`. The two intake paths are `hall/edge110/round4/` and `critical_transfer/round4/`. Only published results with checked graph hypotheses and replayed certificates are applied. All results are conditional on the [reduced-host assumptions](../MiddleAudit.md), including diameter two when used.

| Stream | Source | Verified scope |
|---|---|---|
| 1 · Four bare edges | [four_bare](../../hall/edge110/round4/four_bare/README.md) at `c3e065518a4cc107907596756c83ef8a1992e30f` | Induced e = 20, B = 4 at H = 42. Also the safe-eight restoration at B ≤ 4 and the score improvement with exactly one positive exterior vertex. |
| 2 · Three bare edges | Pending | No branch closure assumed. |
| 3 · Small-bare pure | [pure](../../hall/edge110/round4/pure/README.md) at `14de817512bec80fc67953600e0d25a2ed8711eb` | Induced e = 20, B ≤ 2 with pure exterior at the completed 42-high endpoint. The 15 full-key cuts already include its priority and price passes. |
| 4 · Critical transfer | Pending | No deletion from a condition on an individual Q alone. |
| 5 · General Hall | Pending | No unpublished near-saturation bound assumed. |

[Specialists.sh](Specialists.sh) runs the four-bare driver from the specialist directory, redirecting only its temporary build folder. The full mode also checks the auxiliary six calculation and the corrected restore search. It runs the pure specialist census, six, small and seven extensions, exchange and transfer. Quick mode imports the expensive graph search outcomes and reruns the price and mask tests. The submitted rational or scaled integer inequalities are verified independently of any numerical optimiser.

### Restoration reliability

The old later-pair rule in `inactive_recurrence/round3/RestoreExtra.cpp` can overcharge a later candidate. At the first sorted cost a with k pairs left, a later cost c needs room for (k−1)a+c, whereas a+(k−1)c can be larger. With three costs 1,1,2 and budget 4 the latter test rejects a list that fits. This refutes a numerical implication only. We discard the old pruning justification.

The four-bare audit repeats all 12 affected cases with the corrected inequality. [Pruning.py](Pruning.py) additionally removes that test altogether from a temporary copy, checks the minimal positive integer example, and verifies unchanged class counts, no smaller visit counts and zero completions. Thus the restored conclusions have independent support. The old files are unchanged. [Guard.py](Guard.py) isolates the different four-triple branch in the 111-edge search. None of 5,998 descendant calls reaches the suspect empty pair-list access. [OneBare](OneBare.md) regenerates all 1,348 one-bare classes by a second implementation with a full degree table, with zero surviving leaves. [Saturation](Saturation.md) supplies an independent direct certificate for the 3,090 zero-bare leaves.

### Four-bare audit

The new weight-17 floor for eight labels uses the 25-set marked degree minimum, with inherited labels. Dropping one or two labels and restoring private positions is valid because a retained private position misses all other labels. A common neighbour of a forced cross-edge pair must respect K₄-freeness. The degree and repeat tests are on partial neighbourhoods, so extensions cannot repair their failures. This argument also works when labels are inactive lows. It gives N ≥ 15 via the comparison graph and R(3,8) = 28.

At u = 1 the shortfall reduces the pure score budget by at least 15 even if the deficient vertex has no exterior incidence. Its charge denominator remains the upper capacity 13−d. The minimum 33 exceeds 28. For one positive exterior vertex the independent marked link contacts at each of at least five odd-cycle roots supply 300 extra loss, as proved in [Reprice](Reprice.md). At u = 0 the mixed cases fail already by 1170+102c−168m+300[m=1] > 1698. The two deficient mixed cases have lower bounds 1422 and 1494 against 1248. We check these implications on the actual rows in [Streams.py](Streams.py).

Two bare spokes av and ax force the links of v and x to miss the link of a. Hence their intersection has size at least 9+9+10−25 = 3. This rules out double blocks at smaller codegree, also for the 111-edge certificate. At codegree two some direction has at most one bare spoke to the common positions. Both directions are allowed in the finite relaxation. The pure proof checks 146 exterior tests and 3,273 centre tests, with 50 two-contact incidences. Its 115/36 exceeds 7/4. The same proof works for the saturated 111-edge case since there are again 114 internal edges and B ≤ 4. That gives a separate check on [Graph111](Graph111.md).

### Small-bare audit

Purity and the 42-high support are used throughout. At B = 1, a tight exterior eight with a repeated contact would leave 16 private positions. Discarding at most 1−b leaves 15+b, exactly the earlier forbidden target, with an even smaller marked budget. This justifies the strict eight test. At a one-contact root, diameter two supplies the additional lower bound on its neighbours' contacts. At B = 0 the final independent nine is checked by simultaneous restoration of three triples. At B = 2 the cheap seven exists by the weight profiles. The replay covers 357,102 two-bare bases and no seven-pair completion, including the separate repeated-contact checks. The [labelled exchange](../../hall/edge110/round4/pure/Exchange.md) is structural. No further deletion follows without the required incidence pattern.

## Transfer rules and verification boundary

[Projection.py](Projection.py) starts at the exact v3 histogram mask and verifies its OR against every old record. [Streams.py](Streams.py) requires every specialist table to give the same input mask on every assigned key. It intersects all retained masks. A missing key is never treated as a deletion. It then applies the local prices wherever their hypotheses hold, as detailed in [Joint.md](Joint.md). [Join.py](Join.py) rebuilds endpoints and near masks, checks the smaller-H structural comparison and tests both sign orientations. The last call to [Pairs.py](../round3/v3/Pairs.py) reconstructs every route using a common initial bare count and support defect, retaining the sign-specific masks and sum constraints. Its output must agree byte for byte with the v3 table after decompression. Neither marginal mask is treated as freely pairable with the other.

[Arithmetic.lean](Arithmetic.lean) checks eight conditional consequences covering restoration, the sole positive position, the unique-large-vertex contradiction, the four-bare cap, the two-bare purity step, the odd-cycle shortcut and the last two record eliminations. Its axiom reports contain only propext, Classical.choice and Quot.sound. The four-bare and pure specialists' Lean arithmetic files are also checked with Lean 4.33.1. The graph arguments, imported Ramsey and restoration inputs, private caps, integer searches, certificate enumeration, signing transport and final joint catalogue are outside these Lean proofs.
