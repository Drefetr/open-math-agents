# Order 67 · integrating 33–43 highs

**Open at every high count.** The reported interval is for the **noncolourable** marked graph under the project's historical computer-assisted inputs. A good colouring instead gives the Erdős comparison immediately. Neither the comparison nor the arithmetic below proves a safe fourteen-set in every host.

The [graph audit](integration/MiddleAudit.md), [proof and variable definitions](integration/Proof.md), [final catalogue](integration/frontier.csv) and [replay totals](integration/Terminal.txt) are maintained in integration. The catalogue groups 175,622 projected records into 18,788 distinct (H,a,E,D) states and 729 (H,a,E) groups. They are necessary-condition tests. No actual 67-vertex counterexample is known from them.

## Conclusions and hypotheses

* **Baseline.** In the reduced noncolourable host with the inherited critical order 22, degree, cut and excess results and published triangle-free floors, the [independent projection](integration/Base.txt) gives X≥17, E≤58 and D≤89 uniformly. This strengthens the Middle lower bound X≥6. No transfer of the lower bound on X back to the original host is made.
* **Combined computer-assisted inputs.** With all five sets of inputs below, the reduced host requires X≥65, at least 18 pure vertices of degree ≥10 and at least 11 of degree ≥11. Moreover there are **five independent pure vertices of degree at least ten with degree sum at least 55**. The proof uses only the weaker selection projection and the elementary Ramsey bounds. The final projection yields E≤52 throughout the interval. This last ceiling transfers to the original noncolourable host.
* **Original 33 highs.** The triple selection replay excludes induced excess 30 and 32 after Collapse excluded 40. Together with the earlier gaps this gives E≤e≤28 and original X≥37 under the specified selection inputs. The intersection with the ambient order-24 bound and the original inactive table leaves 851 triples (a,e,D). Only 6,997 reduced (H,a,E,D) states in the final table can still have a predecessor at 33 by the tested monotonicities. All eleven reduced H values still occur in that projection.
* **Colourable.** Use the bare edges with either colour. These two triangle-free graphs have independent sets safe in the host. The comparison bounds in original.py are W≥1336 with published floors and W≥1352 with overlap. Agent 5's optional repainting gives 694X≥1269(67−H)−492H on the original host. The separate fixed-H signing gives 91Y≥231(67−H)−160H for pure excess in that other host. At 33 these are X≥39 and Y≥29. Neither implies the absence of a host. No noncolourable cut is used on this branch.

Reduction may increase H. It preserves the critical union R, a, E and T=a+E. It can decrease e, the excess of all induced marked edges on A, and D. The upper exclusion at 44 and above must be applicable to the reduced host for an interval-wide conclusion about an original host. During deletion only original witness bounds transfer to remainders. Full rank and the 67-vertex contact floor are used on the initial reduced host.

## Final reduced projection

P counts pure vertices of degree at least ten, B those of degree at least eleven. The X bounds are enclosing intervals. Extrema in a row may be attained in different records of the relaxation.

| H | States | Records | X range | P min | B min | E max | D max |
|---:|---:|---:|---:|---:|---:|---:|---:|
|33|1,121|4,296|67–123|19|15|28|38|
|34|2,719|26,498|66–126|19|15|52|55|
|35|2,730|27,924|66–129|19|14|52|57|
|36|2,720|29,144|65–133|19|14|52|58|
|37|2,561|27,566|65–135|18|13|52|60|
|38|2,263|23,716|65–137|18|13|50|61|
|39|1,830|17,193|66–139|18|13|46|62|
|40|1,374|10,886|67–140|18|12|40|63|
|41|898|5,817|69–142|18|12|34|63|
|42|468|2,386|73–144|19|11|30|62|
|43|104|196|75–143|21|12|24|59|

**A concrete next test.** At 43, a=24 and r=0. For E=20,22,24 the corresponding X floors are 75,76,78 and there are 104,64,28 records respectively. Proving X≤74,75,77 on these respective groups would suffice. A single sufficient target is 2X≤128+E, slightly stronger at E=24. Such an upper bound is missing. An embedded order floor of 25 would also suffice at 43. The [example population](integration/profile43.json) has 8,12,4 active vertices of critical degrees 8,9,10, with E=e=D=20 and no marked crossings. Its exterior has 42 elevens and one twelve, W=1360 and X=87. It passes the sparse arithmetic checker and its parameters survive the join. It has no supplied graph realisation. The five-root lemma suggests testing simultaneous extensions against this exterior.

## Dependency ledger

| Source | What was checked | Boundary of the claim |
|---|---|---|
| Root Order67G11 files including Order67G11TwentyFive.lean and Order67G11CoreCut.lean | Located the graph theorem safe_fourteen_of_at_most_twenty_five_high and critical cut inputs. Reviewed the charge and comparison arguments. | Existing Lean source. The historical Mathlib project was not rebuilt here. |
| Lower checkpoints through [Order67Lower33](../order67_lower33/Order67Lower33.md), commit c85eba5ab14ef3495db7355965fdf8947c936b08 | Replayed the lower 30, excess-16, 32 and 33 checks including 65 certificates and 5,052 rows at H=32, plus overlap and TenPrice. | Lower chain through 29 in the earlier general work. The final lower exclusion through 32 requires noncolourability and the cited historical inputs. |
| [46](../order67_exclude46/Order67Exclude46.md), [45](../order67_exchange45/README.md), [44](../order67_exclude44/Order67Exclude44.md) | Critical order ≥22 via the intrinsic order-21 exclusion, then upper bound 44 and finally 43. Replayed the 45 exchange with the eleven catalogue, 67,067 cases and zero unresolved, and the 44 private and finish scripts. Nine standalone upper Lean files checked, including closing arithmetic. | Noncolourable. The large historical nauty censuses, catalogue completeness and full SAT searches remain inherited computational inputs. |
| Publication snapshot 8ea680c24ca94fc14d726661d9153667cd0f58bc | Order67Middle.md, .py and .lean in order67_three and Order67Continue43_28Contacts.md in order67_exclude43. Middle replayed independently. Checkpoint 28 log matched, two populations removed. | Separate snapshot, not required to run this integration. Checkpoint 28 alone does not supply its last sparse argument or close 43. The continuation through 44ThreeHeavy and the later maximum-nine test leave 31 before the eight newer exclusions. |
| Agent 1 [critical transfer](critical_transfer/README.md) and [frontier](critical_transfer/Frontier.md), f1650b9b13b78865dddfbf8db2b5320e19f3e30f | Replayed transfer, maximum-nine and ten-link checks. Order ≥24 for embedded witnesses. At order 24, 106–108 edges, 23 populations and 852 ten-link rows. Transfer.lean checked separately. | Computer-assisted transfer using the historical graph inputs. Does not imply order ≥25. Population restrictions on a witness do not automatically apply to R. |
| Agent 2 [inactive recurrence](inactive_recurrence/README.md), 7b2ef36c095a48c7fe348d63633d5d3fc8afe5ee | Boundary24, projected rank, verified inactive projection and its two separate scopes. At a=24 at most 108 **ambient** edges, maximum internal degree ten. | The inactive table indexes e. The final join keeps E separate and retains the defect and slack masks. |
| Agent 3 [pure neighbourhoods](pure_neighbourhoods/AnchorDemand.md), b4bab2df43993997036ed567a42b0d58b2c48426 | Replayed anchor demand. A pure thirteen sees at most four lows. | The three-contact floor cannot replace a two-contact floor. The pairing programme remains separate. |
| Agent 4 [contact interface](active_contacts/Interface.md), 510e6e57e1aee8c4f91c473cec17078efd4e569f plus pinned working inputs | Reimplemented pure clipping with actual q charges. Replayed verify.py, 548 integer prices for 1,848 objective bounds. The contacts switch uses a subset of those objectives. | Full objective proofs depend on additional deletion and rank arguments. This optional table is kept separate from the direct certificate. |
| Agent 5 selection snapshot, local revisions 95c2963dd2d5c4acb0299550594df403be648876 and b5ee0f33998b1946a7c1f66459e6977cae6e7ef2 | Replayed original selections, Collapse, Triple, both colour arguments and signed selection tables. The two new corrected upper numerators at 32 and 30 are −6,390,574,553 and −132,724,990,345. | Agent working revisions are identified separately from remote commits. Inputs may arrive on the research branch at different hashes. The compressed integer tables used here are included. |
| Integration bd67cf3dabf279721ed7a8036eaa43e2ee011458 and 007051b6992e780e69689480cf5ddba3916a375e plus the present files | [Cut.lean](integration/Cut.lean) proves the Boolean graph incidence cut, Turán bound and one-step deletion. [Five.lean](integration/Five.lean) checks the numerical independent-five implications. Lean 4.33.1, only propext, Classical.choice and Quot.sound in the reported dependencies. | The graph-to-list bridge, matching, Ramsey steps, imported enumerations, Python cuts and final theorem assembly remain outside Lean. No end-to-end Lean exclusion is claimed. |

## Replay

From integration use Python 3.11 with assertions enabled. The baseline is standard library only. The joint options require g++ with C++17 and the branch's order67_lower33 directory. No optimiser is used. Use a fresh output directory for the large JSON lines.

```bash
set -eu
d=$(mktemp -d)
lean Cut.lean
lean Five.lean
python3 -B replay_middle.py
python3 -B original.py
python3 -B scan.py > "$d/Base.txt"
python3 -B scan.py --joint > "$d/Joint.txt"
python3 -B scan.py --selection --envelope "$d/envelope.csv" > "$d/Selected.txt"
python3 -B scan.py --selection --from33 > "$d/Transfer.txt"
python3 -B scan.py --contacts --envelope "$d/combined.csv" --output "$d/all.jsonl" > "$d/Combined.txt"
python3 -B scan.py --contacts --check profile43.json
python3 -B test_replay.py "$d/all.jsonl"
python3 -B join.py "$d/all.jsonl" "$d/frontier.csv" "$d/final.jsonl" > "$d/Terminal.txt"
for f in Base.txt Joint.txt Selected.txt Transfer.txt Combined.txt Terminal.txt envelope.csv combined.csv frontier.csv
do
  diff -u "$f" "$d/$f"
done
```

The stand-alone switches are `--core 24`, `--overlap`, and with core 24 also `--dense` and `--boundary`. Joint enables these plus the additional local cuts, fixed-33 test and deletion losses. Selection adds Tree. Contacts adds Agent 4's extra objectives. Transfer.txt uses the selection layer and original 33 restriction before the final inactive intersection. The last join gives the most restrictive tested combination. It writes one record per (H,a,E,D,e,j), including bounds on the pure histogram, possible witness orders and the additional inactive masks. See Proof.md for exact semantics.

For source-level audits use [Inputs.sha256](integration/Inputs.sha256) from the parent directory against the named snapshots. Some working inputs may have been revised or may still await publication by their owners. The prices, extracted tables and hashed inactive input suffice for the commands above. At the indicated snapshots the main separate replays from each agent's directory are as follows.

* Critical transfer uses `bash replay.sh` and `bash replayTen.sh`.
* Inactive recurrence uses `bash replay.sh`, including the independent table audit.
* Pure neighbourhoods use `python3 -B AnchorDemand.py`.
* Active contacts use `python3 -B PureClipping.py`, `python3 -B deletion_rows.py` and `python3 -B verify.py`.
* Simultaneous selection uses Upper33.py, Upper40.py, Collapse.py and Triple.py from upper, then SmallSelection.py, Reinsertion.py, and `python3 -B Select.py --all "$d/tree.csv"`. The colour subset uses ColourSelection.py and PureReduction.py in colour. To compare the imports from integration run `python3 -B original.py ../simultaneous_selection` and `python3 -B selection.py "$d/tree.csv" ../active_contacts/profiles.csv`.

The independent Middle replay hard-codes the proposed multipliers, regenerates the local profiles, and checks the two original order tables and three restart entries. The critical order and comparison floors are stated inputs. Successful replays do not supply missing graph proofs.
