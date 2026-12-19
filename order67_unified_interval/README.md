# Order 67 · integration of the 33–43 interval

**43 highs are excluded in the noncolourable branch.** Under the historical computer-assisted inputs, [every embedded minimal witness has order at least 25](critical_transfer/RoundTwo.md). It uses only lows, so the original host and its signed, completed successor each have at most 42 highs. The [omission proof](integration/Omission.md) also excludes **33 highs in the reduced noncolourable host**. The remaining intervals are **34–42 reduced** and **33–42 original**. The colourable branch already gives the required two triangle-free comparison graphs. Neither branch here proves the full Erdős 151 result.

## Round three · Hall prices and the 25-vertex cut

[Joint catalogue v3](integration/round3/v3/README.md) retains **6,011 reduced states in 367 groups, with 35,723 records**. The [induced cap baseline](hall/README.md) had 6,551 states, 390 groups and 39,502 records. [Version 1](integration/round3/README.md) tests the eight Hall prices and [87 crossing prices](integration/round3/CrossingHall.md) inside the search over active slack and internal bare edges. At a=27 and e=38 the reduced host must have H=40. This removes the E=38 groups at H=38 and 39 for that order.

The [first contact theorem](pure_neighbourhoods/round3/Contact.md) and [version 2](integration/round3/v2/README.md) give a 112-edge ceiling and bounds on disjoint exterior subsets. [Critical transfer](critical_transfer/round3/README.md) lowers the ceiling for each order-25 witness to **111 edges**. With [the diameter recurrence](inactive_recurrence/round3/Recurrence.md), at a=25 and e=22 throughout the reduced interval the total active degree slack satisfies u≤1. The [weighted contact test](active_contacts/round3/Weighted.md) also forces at least two internal bare edges.

At H=42 the count falls from 220 states to **122 in four groups, with 256 records**. For E=16,18,20,22 the X minima are 79,81,83,87. The [exact joint masks](integration/round3/v3/Hist42.csv.gz) retain 16,518 histograms and 350,299 histogram and X pairs. Here **X−E≥63**, with equality on five records. An upper bound of 62 would exclude this endpoint. Across the interval X≥77 remains sharp in the numerical search.

At original H₀=33, [the joint sign verification](integration/round3/v3/README.md) reduces 119 triples to **92**, with 26≤a≤31. The [paired routes](integration/round3/v3/Paired3.csv.gz) fall from 135,929 to 135,629 after the original crossing test and then to **53,860**, with 136 completed states in each orientation. Every surviving original ID still has a route with zero retained marked crossings. Separately, the star argument removes all reduced a=31, E=16 records.

See [counts by H](integration/round3/v3/Counts3.csv), the [dependency ledger](integration/round3/Dependencies.md), [v3 proof and Lean scope](integration/round3/v3/README.md) and [residuals](integration/round3/v3/Joint3.csv.gz). From this directory run `bash integration/round3/v3/Replay.sh --full /tmp/order67-full` to rebuild all three versions from the historical component inputs.

## Round two · historical catalogue

The [round-two proof and dependency ledger](integration/Terminal.md) integrates the five specialist directories through d8160cd7b59efa1a783faa8129caca6419976194. The replay reduces 17,415 states to **6,616 states in 399 groups** and 40,846 records. It checks common integer counts for degrees, incidence, cut costs and deletion bounds. The underlying individual vertex allocations and neighbourhoods still need to be realised together.

* **Common endpoint bound.** [Both endpoints](integration/TwoEnds.md) require **2(X−E) ≥ 124 + 7r**. This applies at reduced H=42 and to the minimum-positive and reverse completed successors of original H=33. The opposite strict inequality remains open.
* **Reduced host.** X≥77. At 77 only 35 states in 15 groups remain, all at H=34–38 with r=0 and at most one mixed high. Both 77 and 78 require E in {44,46,48,52} and a nonterminal first deletion. Every reduced obstruction has six to eight independent pure contributors of total degree at least 74 by [Weight](pure_neighbourhoods/five/Weight.md).
* **Reduced 33 highs.** All six states from the [width calculation](integration/Transport.md) are excluded. [Independent residual summation](integration/OmitAudit.csv) verifies 24 negative cut numerators at the three possible widths.
* **Original 33 highs.** The [514 starting triples](simultaneous_selection/transition/Original3.csv) leave 141 origins after [normalising marked high stars](simultaneous_selection/transition/Normal.md). Every critical witness spans A and 26≤a≤32. At least one promotion is compulsory. [Complementary signs](integration/Transport.md) give 65−a≤H≤67−a≤41 and X≥79+3r+m for every completed successor, where m counts mixed highs. At most two exterior vertices have positive marked degree. The minimum-positive signing leaves 225 possible successor states. The original bound is X₀≥41.
* **42 highs.** In the reduced host a=25, r=0, E≤e≤28. The X floors for E=16,18,…,28 are 79,81,83,85,87,88,91. The sharp common sufficient cap of slope one is X≤61+E. This bound remains open. At E=28 the only state has e=D=28, and every high is pure. The [restoration theorem](inactive_recurrence/closure43/README.md) lists 20 contact histograms and an explicit missing inequality.
* **Status.** The graph arguments, computer-assisted checks and 31 round-two integration Lean axiom reports have different scopes. All nine reduced high counts from 34 through 42 have arithmetic survivors.

| Reduced H | States | Groups | Records | X minimum | E maximum | Possible from 33 |
|---:|---:|---:|---:|---:|---:|---:|
|33|0|0|0|—|—|0|
|34|273|30|846|77|48|16|
|35|598|61|2432|77|52|46|
|36|937|76|4860|77|52|51|
|37|1095|71|6990|77|52|39|
|38|1118|61|8477|77|50|25|
|39|1013|46|7966|79|46|19|
|40|822|30|5627|79|40|17|
|41|540|17|2921|79|34|12|
|42|220|7|727|79|28|0|
|43|0|0|0|—|—|0|

Use [Endpoint.csv](integration/Endpoint.csv) for equality, inactive and deletion strata, [Breakdown.csv](integration/Breakdown.csv) for group targets, [Latest.csv.gz](integration/Latest.csv.gz) for record populations and [Transport.csv.gz](integration/Transport.csv.gz) for the origin join. The last column counts states compatible with a minimum-positive signing. See [Transport.csv](integration/Transport.csv) for the reverse orientation separately. The [first joint proof](integration/JointProof.md) documents the 6,942-state intermediate catalogue, the earlier endpoint of 74 and the distinction between critical-union excess E and induced marked excess e.

From the integration directory run `bash Complete.sh --all /tmp/order67-terminal` for specialist checks and the joint replay. The [driver](integration/Complete.sh) also supports `--full` to rebuild the integration layers from published tables, and `--cached` to check and replay existing layers. Start with the [terminal manifest](integration/TerminalInputs.sha256). Historical coverage through 32 and beginning at 44 is described below.

## Round one at 99c1335919996baa3dd5d9b40fdd51cc6259b2f1

**Historical snapshot before the order-25 transfer.** The reported interval is for the **noncolourable** marked graph under the project's historical computer-assisted inputs. A good colouring instead gives the Erdős comparison immediately. Neither the comparison nor the arithmetic below proves a safe fourteen-set in every host.

The [graph audit](integration/MiddleAudit.md), [variable definitions](integration/Proof.md) and [family intersection](integration/FamilyJoin.md) give the proof chain. The [family catalogue](integration/families.csv) and [totals](integration/Families.txt) retain **17,544 distinct (H,a,E,D) states** in 706 (H,a,E) groups, with 150,065 records after distinguishing induced excess and deletion length. The updated intersection below imposes two further sets of restrictions. All counts are for necessary conditions. No counterexample is known from them.

**New exclusion within H=34.** A reduced noncolourable host must have **E≥42 or D≤52** under the combined inputs. The 347 earlier records violating this alternative all need X≥78. The pure-family upper prices force X≤77. See the [strict crossing proof](integration/FamilyJoin.md#A-strict-crossing-at-34-highs).

## Round-one conclusions and hypotheses

* **Baseline.** In the reduced noncolourable host with the inherited critical order 22, degree, cut and excess results and published triangle-free floors, the [independent projection](integration/Base.txt) gives X≥17, E≤58 and D≤89 uniformly. This strengthens the Middle lower bound X≥6. No transfer of the lower bound on X back to the original host is made.
* **Combined computer-assisted inputs.** With the updated inputs from all five agents, the reduced host requires X≥67, at least 18 pure vertices of degree ≥10 and at least 11 of degree ≥11. Moreover there are **five independent pure vertices of degree at least ten with degree sum at least 55**. The proof uses only the weaker selection projection and the elementary Ramsey bounds. The final projection yields E≤52 throughout the interval. This last ceiling transfers to the original noncolourable host.
* **Original 33 highs.** The selection and anchor replays now give E≤e≤24, D≤31 and original X≥37. The 514 remaining original triples (a,e,D) include 488 with a>24 where every minimal witness has order at least 25. Only 26 have a=24. In the family catalogue 3,978 states still admit an original-33 predecessor by the tested monotonicities. All eleven reduced H values occur in that projection.
* **Colourable.** Use the bare edges with either colour. These two triangle-free graphs have independent sets safe in the host. The comparison bounds in original.py are W≥1336 with published floors and W≥1352 with overlap. Agent 5's optional repainting gives 694X≥1269(67−H)−492H on the original host. The separate fixed-H signing gives 91Y≥231(67−H)−160H for pure excess in that other host. At 33 these are X≥39 and Y≥29. Neither implies the absence of a host. No noncolourable cut is used on this branch.

Reduction may increase H. It preserves the critical union R, a, E and T=a+E. It can decrease e, the excess of all induced marked edges on A, and D. The upper exclusion at 44 and above must be applicable to the reduced host for an interval-wide conclusion about an original host. During deletion only original witness bounds transfer to remainders. Full rank and the 67-vertex contact floor are used on the initial reduced host.

## Family projection at 3b657f127ba5c45cb69cc3085d4f9232101cc11d

P counts pure vertices of degree at least ten, B those of degree at least eleven. The X bounds are enclosing intervals. The P and B floors are inherited from the earlier projection. Different extrema may refer to different records. The [earlier table](integration/frontier.csv) and [earlier totals](integration/Terminal.txt) retain the 175,622 records and 18,788 states before the 514-triple and pure-family filters.

| H | States | Records | X range | P min | B min | E max | D max |
|---:|---:|---:|---:|---:|---:|---:|---:|
|33|605|1,605|67–98|19|15|24|31|
|34|2,509|20,885|66–102|19|15|52|55|
|35|2,572|23,468|66–106|19|14|52|57|
|36|2,576|24,549|65–112|19|14|52|58|
|37|2,449|23,887|65–116|18|13|52|59|
|38|2,192|20,735|65–121|18|13|50|61|
|39|1,802|15,978|66–127|18|13|46|62|
|40|1,369|10,613|67–132|18|12|40|63|
|41|898|5,763|69–137|18|12|34|63|
|42|468|2,386|73–141|19|11|30|62|
|43|104|196|75–141|21|12|24|59|

**A concrete next test at the family stage.** At 43, a=24 and r=0. For E=20,22,24 the respective X intervals are 75–141, 76–139 and 78–138, with 104,64,28 records. Proving X≤74,75,77 on these respective groups would suffice. A single sufficient target is 2X≤128+E, slightly stronger at E=24. Such an upper bound is missing. An embedded order floor of 25 would also suffice at 43. The [example population](integration/profile43.json) has 8,12,4 active vertices of critical degrees 8,9,10, with E=e=D=20 and no marked crossings. Its exterior has 42 elevens and one twelve, W=1360 and X=87. It passes the sparse arithmetic checker and its parameters survive the join. It has no supplied graph realisation. The five-root lemma suggests testing simultaneous extensions against this exterior.

## Updated intersection through 42c2aac79df11c1284d15dc20c56a8fc73ea7de9

Two later agent results apply to the same reduced host. The [conflict calculation](pure_neighbourhoods/Conflict.md) at 6930276c3f68ec56642f531795b00ff06b541334 excludes the only H=34 group with E>50 by X≥76 versus X≤75. The [active contact calculation](active_contacts/README.md) at 42c2aac79df11c1284d15dc20c56a8fc73ea7de9 replaces the uniform floor 65 by 67. Equality requires E=14 and (H,a) among (36,25), (36,26), (37,25), (37,26) and (38,25). Replayed 105,165 conflict column tests, 1,200 contact price vectors for 3,013 bounds and all 66 inactive intersections. These are computer-assisted results with the graph inputs described there.

**Updated counts.** The two follow-ups leave **17,415 states in 692 groups and 147,876 records**, including 3,978 states passing the predecessor test. Each row keeps the same distinction between E and e. The additional cap on the number of internal marked edges outside R uses (e−E)/2. Each contact extremum is imposed only as a one-sided bound. The last column counts states with a possible original-33 predecessor under the tested monotonicities. The high count of such a predecessor is not inferred from the reduced high count.

| H | States | Groups | Records | X range | E max | D max | From 33 |
|---:|---:|---:|---:|---:|---:|---:|---:|
|33|605|50|1,605|69–98|24|31|605|
|34|2,405|128|19,438|68–102|50|55|581|
|35|2,550|119|22,886|68–106|52|57|548|
|36|2,576|107|24,507|67–112|52|58|504|
|37|2,448|89|23,771|67–116|52|59|444|
|38|2,192|71|20,735|67–121|50|61|384|
|39|1,802|53|15,978|68–127|46|62|324|
|40|1,368|37|10,612|69–132|40|63|264|
|41|898|23|5,763|70–137|34|63|186|
|42|468|12|2,386|73–141|30|62|108|
|43|103|3|195|76–141|24|58|30|

At 43 highs the fixed-E floors in [excess.csv](active_contacts/excess.csv) improve the sufficient targets to **X≤75,76,77** at E=20,22,24 respectively. A single sufficient inequality is **2X≤130+E**. This is an open target. The example above is only a test of the earlier projection.

## Historical dependency ledger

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
| Agent 5 published selection source, 5e4ff9759dc199ce80da5a1558178039e60540ca | Replayed original selections, Collapse, Triple, both colour arguments and signed selection tables. The two new corrected upper numerators at 32 and 30 are −6,390,574,553 and −132,724,990,345. | Remote source verified by the selection and original replays. The compressed integer tables used here are included. |
| Additional family and selection inputs | Agent 3 ca92c378b29d172a21ecadc37e76996a4bd26626, 2,731,896 pointwise checks. Agent 5 remote 5e4ff9759dc199ce80da5a1558178039e60540ca, including Triple, Residual, Anchor, Frontier and Join. | The family prices use both critical E and induced e in different places. [FamilyJoin.md](integration/FamilyJoin.md) gives the strengthened low-debt and incidence arguments. |
| Integration bd67cf3dabf279721ed7a8036eaa43e2ee011458 and 007051b6992e780e69689480cf5ddba3916a375e plus the present files | [Cut.lean](integration/Cut.lean) proves the Boolean graph incidence cut, Turán bound and one-step deletion. [Five.lean](integration/Five.lean) checks the numerical independent-five implications. Lean 4.33.1, only propext, Classical.choice and Quot.sound in the reported dependencies. | The graph-to-list bridge, matching, Ramsey steps, imported enumerations, Python cuts and final theorem assembly remain outside Lean. No end-to-end Lean exclusion is claimed. |

## Historical replay

From integration use Python 3.11 with assertions enabled. The baseline is standard library only. The joint options require g++ with C++17 and the branch's order67_lower33 directory. The final intersections need the inactive recurrence and pure neighbourhoods directories at the cited commits. No optimiser is used. Use a fresh output directory for the large JSON lines.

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
(cd ../pure_neighbourhoods && python3 -B Width.py && python3 -B Check.py)
python3 -B family.py "$d/final.jsonl" "$d/families.csv" > "$d/Families.txt"
for f in families.csv Families.txt Base.txt Joint.txt Selected.txt Transfer.txt Combined.txt Terminal.txt envelope.csv combined.csv frontier.csv
do
  diff -u "$f" "$d/$f"
done
```

The stand-alone switches are `--core 24`, `--overlap`, and with core 24 also `--dense` and `--boundary`. Joint enables these plus the additional local cuts, fixed-33 test and deletion losses. Selection adds Tree. Contacts adds Agent 4's extra objectives. Transfer.txt uses the selection layer and original 33 restriction before the final inactive intersection. The initial join writes one record per (H,a,E,D,e,j), including bounds on the pure histogram, possible witness orders and the additional inactive masks. The family replay filters those records using the newer upper and lower tables. See Proof.md and FamilyJoin.md for exact semantics.

For source-level audits use [Inputs.sha256](integration/Inputs.sha256) and [FamilyInputs.sha256](integration/FamilyInputs.sha256) from the parent directory against the named snapshots. These historical manifests are superseded for the joint replay by JointInputs.sha256. The prices, extracted tables and hashed inactive input suffice for the commands above. At the indicated snapshots the main separate replays from each agent's directory are as follows.

* Critical transfer uses `bash replay.sh` and `bash replayTen.sh`.
* Inactive recurrence uses `bash replay.sh`, including the independent table audit.
* Pure neighbourhoods use `python3 -B AnchorDemand.py`.
* Active contacts use `python3 -B PureClipping.py`, `python3 -B deletion_rows.py` and `python3 -B verify.py`.
* Simultaneous selection uses Upper33.py, Upper40.py, Collapse.py and Triple.py from upper, then SmallSelection.py, Reinsertion.py, and `python3 -B Select.py --all "$d/tree.csv"`. The colour subset uses ColourSelection.py and PureReduction.py in colour. To compare the imports from integration run `python3 -B original.py ../simultaneous_selection` and `python3 -B selection.py "$d/tree.csv"`.

The independent Middle replay hard-codes the proposed multipliers, regenerates the local profiles, and checks the two original order tables and three restart entries. The critical order and comparison floors are stated inputs. Successful replays do not supply missing graph proofs.

### Reproduce the updated intersection

After the family replay above, run the following from integration at the indicated revision. This uses the new contact tables separately so the earlier results remain reproducible with their original prices. Output columns are H, states, groups, records, from 33, X minimum and maximum, E maximum and D maximum. The last line adds the four counts.

```bash
(cd ../pure_neighbourhoods && python3 -B Conflict.py)
(cd ../active_contacts && bash replay.sh)
python3 -B - "$d/final.jsonl" <<'PYTHON'
import csv, json, sys
from family import read33, screen, possible
def rows(name):
    with open('../active_contacts/'+name+'.csv') as f:
        for row in csv.DictReader(f):
            yield {k:int(v) for k,v in row.items()}
caps={(v['H'],v['a']):v for v in rows('joint')}
floors={(v['H'],v['a'],v['E']):v['X_min'] for v in rows('excess')}
roster=read33()
groups={h:[] for h in range(33,44)}
with open(sys.argv[1]) as f:
    for line in f:
        z=json.loads(line)
        h,a,E,e,D=(z[k] for k in ('H','a','E','e','D'))
        c=caps[h,a]
        if h==34 and E>50: continue
        if E>c['E_max'] or e>c['e_max'] or D>c['D_max'] or D-E>c['Dextra_max']: continue
        if e-E>2*c['extraAA_max']: continue
        z['X'][0]=max(z['X'][0],c['X_min'],floors[h,a,E])
        z['P'][0]=max(z['P'][0],c['P_min'])
        for b in ('11','12','13'):
            k=b+('_max' if b=='13' else '_min')
            z['pure']['pop'+k]=(min if b=='13' else max)(c['P'+k],z['pure']['pop'+k])
        xs=screen(z,roster)
        if not xs: continue
        hi=max(x[2] for x in xs)
        groups[h].append((a,E,D,e,z['j'],min(x[1] for x in xs),hi,possible(z,hi)))
counts=[]
for h,v in groups.items():
    sizes=[len({t[:3] for t in v}),len({t[:2] for t in v}),len(v),len({t[:3] for t in v if t[-1]})]
    counts.append(sizes)
    print(h,*sizes,min(t[5] for t in v),max(t[6] for t in v),max(t[1] for t in v),max(t[2] for t in v))
print([sum(t) for t in zip(*counts)])
PYTHON
```
