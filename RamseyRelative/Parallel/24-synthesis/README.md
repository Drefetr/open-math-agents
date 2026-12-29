# Erdős 151 · Round two reconciliation

**Deleting $xv$ with $Y=T=\varnothing$ fails even after choosing the best sign, shore and order of one signing.** The obstruction survives arbitrary $Y$ if $T$ stays empty. On a modified family an exponential number of individual near requirements are indispensable in each of the eight orders, yet one point at $t$ repairs every order and both old sides have room for a linear gain. This separates a failure of the restricted test from any evidence for a Ramsey obstruction.

**The first missing step for this edit is simultaneous completion by $V$ with $T$ allowed to change.** Agent 16 guarantees the tests avoiding $v$ on at least four orders under the four independent blockages. There is no proof here that one order can pass the remaining tests with the same rows. Free direct repair is a separate open question. For that problem we close the disconnected case below.

This reconciliation uses all eleven reports, 13–23, at the [pinned commits](#6-source-ledger). Assignment 23 is the Lean input. Assignment 24 is the synthesis. No input branch, numerical endpoint, certificate or verified import was changed.

## 1. Common model

Use [Split](../../Alternating/Split.md) and [Seven](../../Private/Seven.md). In a finite K₄-free host of safe cap $C\ge4$, safety forbids ambient bare edges and triangles. Mark edges in triangles before any deletion. On a terminal set $F$ of order $N$ choose one signing of surviving marked edges splitting each triangle. Each side $H$ keeps its sign and all bare edges. It is triangle-free and its independent sets are safe. The root has one bare neighbour $p$ and four marked neighbours inducing the alternating square. Remove these six labels to get $P$ and use $J=H[P]$.

Write $b=C-1$, $m=C-3$. The root gives $\alpha(J)\le b$. Use **all** independent sets of sizes $b,b-1,m$ as tops, nears and lower traces on this sign. Write $A,A'$ and $D,D'$ for the two shores' signed exterior neighbourhoods, with retained matching $AD',A'D$, and $E$ for the exterior row at $p$. The original link rows are independent top transversals. Each shore union meets every near. These follow by the safe insertions with the root. Mixed nears miss $A\cup D$ or $A'\cup D'$ and must meet $E$ by the old-side cap.

Four outside hypotheses mean that off the **original** union of each shore on each sign there is a bipartite set meeting all tops. Four independent blockages mean no such set is independent. Saturation additionally means the four minimum bipartite sizes equal $2m$. The four choices double to eight when the two anchor orders matter. The two signs share labels, with separate graphs and trace lists.

For a triangle-free graph on sites and rows $R_i\subseteq P$, require independent rows disjoint along site edges. The exact cap test for every independent site set $S$ is
$$
 |S|+\alpha\left(J\left[P-\bigcup_{i\in S}R_i\right]\right)\le C .
$$
The expression maximizes the exterior completion for that site set. For seven sites of independence at most four the nonautomatic requirements are hits on tops, nears and lower traces for pairs, triples and four-sets respectively. The output has order $|P|+7=N+1$. Independent sets in an edited graph need not be safe in the host.

## 2. Implications at fixed cap

The direct graph has edges $xy,yz,xv,zv,yt,uv,vw,wt,tu$ and rows $X,Y,X',U,V,W,T$ in order $x,y,z,u,v,w,t$. Fixed anchors mean $X=A,X'=A'$. Unless a row states stronger quantifiers, results concern one terminal signing and the designated alternating boundary. Open entries ask for success on at least one allowed choice under the four outside hypotheses, even focusing on four independent blockages.

| Target | Status and hypotheses | What success implies |
|---|---|---|
| Direct with bounded anchor loss | False for every fixed budget, even with additions, transfers and five free rows. 12 and 22 include live examples covering every route and signing in the stated model | Free direct |
| Direct, all seven rows free | Open. With both outside hypotheses and both independent blockages on one sign, disconnected relevant exterior suffices by [Free](Free.md). Four blockages and 18 marked exterior link incidences suffice on both signs by 14 | Seven sites keeping $J$ |
| Delete $xv$, fixed anchors, $Y=T=\varnothing$ | False on all eight orders in 15 and 16. Already $T=\varnothing$ fails with $Y$ free in 16. 23 proves the exact criterion | Five free rows after deletion |
| Delete $xv$, fixed anchors, five free rows | Open. The negative family of [Matching](Matching.md) succeeds with $Y$ empty and a singleton $T\subseteq E$ on all eight orders | One site-edge deletion, hence seven sites keeping $J$ |
| Other single site-edge edits | 16 §7 gives one assignment per order surviving all nine deletions on its family. There $T$ must be nonempty for every deletion. Universal sufficiency with a choice of deletion remains open. An insertion alone is impossible since every direct nonedge has a common site neighbour | Seven sites keeping $J$ |
| Delete $xv$ and insert $xu$ | 23 proves the restricted criterion. Disjoint $D,D'$ and both missing-pair near hits suffice. This operation replaces the lower test by $X\cap U=\varnothing$ under the common restricted tests | Site independence three |
| Any of the nine triangle-free graphs of independence three | Open. 17 gives class 6 criteria using $E$, and class 7 packings. Its example blocks both mixed pairs on each sign yet passes both constructions | Seven sites keeping $J$ |
| Extend an unchanged side by one | Equivalent to an independent transversal of its independent $C$-sets, vacuous below cap. Open even for simultaneous blockage under saturation. 18 gives necessary pentagons in its specified contact case | Seven sites keeping $J$, with all old pairs retained |
| Arbitrary seven-site graph with $J$ induced | Open. Use the full formula for all site sizes. Neither the direct nor the independence-three test exhausts this choice | Unrestricted $N+1$ |
| Arbitrary triangle-free comparison of order $N+1$ | Open in general. 18 proves it from one common point of mixed nears. [Sides](Sides.md) extends this to two independent points under a neighbourhood condition | Pays one deletion |
| Full order $N+d$ for walk debt $d$ | Open. 19 pays one real deletion on its families. 20 and [Debt](Debt.md) pay compatible batches and give exact losses under prescribed rows | Pays that walk and implies $N+1$ by restriction for $d\ge1$ |

Deleting an edge both releases a disjointness constraint and creates independent sets. Success need not persist with the same rows. These are separate sufficient routes to an induced-exterior comparison. The star in 23 is an abstract separation with explicit hypotheses. The all-eight failures of 15 and 16 concern genuine hosts with all labels terminal and a specified signing. They give no failure for all signings or for an actual critical walk.

## 3. Checking the eliminations together

**Direct.** On the independent sites $xzuw$, 14 requires each rank $b-i$ trace to meet at least $3-i$ of the four indexed rows. This is exact since all missed sites can be taken together. An outside point $q$ always supplies such a tuple $(A,N_J(q),A',\{q\})$. With $L=X\cup X'$, $K=U\cup W$ take independent $Y,T$ off $L,K$ respectively, disjoint from one another. Both $U,W$ must hit tops missing $Y$, both $X,X'$ tops missing $T$, and $Y\cup K,T\cup L$ must each hit all nears. Then $V$ off $L\cup K$ must hit tops missing **either** $Y$ or $T$.

With $D,D'$ disjoint, fix instead $X=A,U=A',Y=D',T=D,V=\varnothing$ as in 13. The $b$-sets after adjoining $x,u$ split into four groups according to which are used. Projecting onto $P$ gives tops, nears missing $A$, nears missing $A'$, and lower traces missing both. The joint $X'\cup W$ test in 13 covers precisely these four lists. The two individual tests are $X'$ on nears missing $A\cup D$, $W$ on nears missing $A'\cup D'$. This is the same mask test as 14 with different rows fixed. A full closed neighbourhood in that joint union is unnecessary and can be impossible on every order by 13, even with $|E|=1$ and disjoint shores. The wheel example of 14 also rules out a particular menu of local covers while admitting free rows.

**After deletion.** With the anchors fixed, $V$ now ranges over independent subsets of $R=P-(A'\cup U\cup W)$. Test all masks avoiding $v$ first. The remaining demands on $V$ are exactly
$$
 \{I\cap R:I\text{ top missing }Y\text{ or missing }T\}
 \ \cup\
 \{I\cap R:I\text{ near missing }A\cup T\}.
$$
These come from $yv,vt,xvt$. The pair $xv$ is paid by $A$. The domain is larger than the direct domain and now the second list matters. With $Y=T=\varnothing$, 15, 16, 22 and 23 agree. Each of $U,V,W$ is an independent top transversal, $V$ misses $A'\cup U\cup W$, $A\cup V$ and $U\cup W$ hit all nears, and $U\cup W$ hits all lowers off $A\cup A'$. In 15 family II two orders pass the first $V$ test but no passing $V$ leaves compatible $U,W$. That second proof uses $Y$ empty. The matching obstruction needs only $T$ empty. Thus neither obstruction can be carried through an arbitrary choice of $T$.

**Corrections.** Accept the two paper existence results of 12 with 22's qualifications. In Host §2 attainment and avoidance require the anchors absent. The loss upper bound still applies with them present. In Hybrid §5 select one unit per **old** class and fix designations before making the greedy choices from large pools. With $w=k+1$ the optimum anchor loss remains $w$ in both families. For one fixed five-row choice required to survive every set of incidence erasures, counting only triangle legality and the two upper ranks, the sharp radii are $2w-1$ and $\min(2w,d_++2,d_-+2)-1$ respectively in 22's notation. These radii do not cover the lower rank. Separately, discard the unqualified three-centre inference of 05 §4. Independent centres can have a common neighbour that breaks row independence. See [Free §3](Free.md#3-scope-and-proof-checks-for-1316) and 14 §3.

## 4. New deductions and their scope

All four notes below are paper arguments. The examples have different hypotheses and cannot be combined by identifying their exteriors.

* [Matching.md](Matching.md) strengthens 16 and 21 simultaneously. Protect eight reserve points, characterize equality in the signed near count, and choose complementary matching endpoints to miss any one specified requirement alone. The unique minimal infeasible list has $2^k$ requirements with $k/C\to0.3745$ in every order. The same hosts admit all nine alternative graphs and a common induced extension of the two old sides by $\lfloor(C-34)/2000\rfloor$ vertices. Their outside minima are two, far from saturation.
* [Free.md](Free.md) completes 14's component analysis. A modified row subtracts shared neighbours and permits two centres at distance two. If both shores on one sign have bipartite outside hits and neither has an independent hit, failure of free direct repair forces connectedness even on the union of the lower traces. A counterexample on both signs must pass this filter twice.
* [Sides.md](Sides.md) combines 17 and 18. Suppose an independent pair meets every mixed near on one sign. In $M=H-\{r,p\}$ take the union of its two open neighbourhoods. If removing one link vertex makes that union independent, the unrestricted one-step comparison follows. For an actual two-point row $E$, failure forces a pentagon through those contacts and $p$ avoiding each prescribed link, possibly a different cycle for each link. This conclusion requires neither saturation nor criticality.
* [Debt.md](Debt.md) couples 19 and 20 on one sign. Without moving $J$, a restored vertex still needs compatible site neighbours meeting every maximal-size completion that avoids its exterior row. A deleted clause internal to $P$ changes $J$ and requires a new cap test. On a live family of debt $r+t$ with prescribed rows, reserving labels $D_0$ for the extra vertices gives exact minimum independence
  $$
  C+\max_{A\text{ independent in }\Gamma}
  \left(|A|-\left|\left(\bigcup_{i\in A}L_i\right)\setminus D_0\right|\right).
  $$
  The separate repairs can both succeed on both signs and lose $t$ units together. A different construction keeps the entire old side and restores all $r+t$ vertices. This rules out composing the prescriptions without a joint test.

In particular the $k+1$ lower bound of 19 §6 under original spokes concerns old pair edits on real one-step examples, including a case holding for every signing after the specified live deletion. Its successful edits at the link preserve the displayed exterior. One extra neighbour makes all old edits unnecessary. The selective-leg cost $\lambda+2$ in §7 has different signing and exterior conditions. None of these bounds is an unrestricted lower bound. For multiple blocks take the maximum over traces **after** fixing one sign, all rows and all cross edges. Choosing the better sign separately for each trace need not define any graph.

## 5. Focus for the next proof

**Can the five free rows after deleting $xv$ be chosen so that one independent $V$ hits both projected lists in §3 on at least one order?** Start with 16's four guaranteed orders passing every test avoiding $v$. Allow changes to $Y,T,U,W$ while retaining those tests. An impossibility proof must also treat the other orders and need not respect a particular pivot. A useful first test is to couple the mixed-near hits of $E$ with $T$ while explicitly keeping $T$ disjoint from $Y,U,W$. In Matching just one actual bare contact suffices. No such containment of $T$ is assumed in the question.

For the unrestricted one-step route, the first unresolved small-contact case has two bare exterior neighbours of $p$. If there are at most two ambient terminal contacts and one is marked, one side has at most one contact and 18 applies (use 17 for empty mixed lists). In the remaining case each sign must lack a common mixed-near hit, pass the pentagon restriction of Sides and avoid 17's sufficient selector conditions. No proof here that these residual hypotheses can coexist in a comparison obstruction.

The broad bridge is still to obtain a triangle-free graph on **all** $N+d$ labels at independence cap $C$ for some attainable remainder, or an equally strong order comparison. There need not be $d$ disjoint alternating boundaries, and a one-step repair need not retain any new applicable boundary. Neither the actual sides nor the examples are assumed independence-critical. Passing to a critical graph requires rechecking the signed data. This work does not establish $M_4(C)=M_3(C)$, assume a stronger Ramsey gap, change a numerical price separation, or address hosts containing a K₄.

## 6. Source ledger

Base [research/rr-12-synthesis at c2abbfcc9d](https://github.com/Drefetr/open-math-agents/tree/c2abbfcc9dec9371162213c0e5f47e5d15284953/RamseyRelative/Parallel/12-synthesis) was refreshed and unchanged from the hand-off. Its [earlier ledger](../12-synthesis/README.md#3-source-ledger) pins 01–11. All round-two heads descend from this base with zero behind. There were no missing reports. Each diff consists only of additions to the indicated folder. [Sources.json](Sources.json) gives every added path and Git blob ID. [Stage.txt](Stage.txt) records checks on 48 first-round and 84 second-round blobs including exact path diffs and ancestry. The intermediate and final changes of 16 are counted together.

| Report | Commit | Ahead | Files added | Contribution |
|---|---|---:|---:|---|
| [13-pivot](https://github.com/Drefetr/open-math-agents/tree/6f867e39a3da1eca63155e01ac43e340ac55408d/RamseyRelative/Parallel/13-pivot) | [6f867e39a3](https://github.com/Drefetr/open-math-agents/commit/6f867e39a3da1eca63155e01ac43e340ac55408d) | 1 | 5 | Full neighbourhood pivots fail, partial pivots succeed |
| [14-fourrows](https://github.com/Drefetr/open-math-agents/tree/6bd3994f5518cca5f34205db44e5f6a140adb749/RamseyRelative/Parallel/14-fourrows) | [6bd3994f55](https://github.com/Drefetr/open-math-agents/commit/6bd3994f5518cca5f34205db44e5f6a140adb749) | 1 | 8 | Four-row elimination, contact counts and wheel example |
| [15-three](https://github.com/Drefetr/open-math-agents/tree/6ffb64189c5b13884111468b3f4497d4f8a77c31/RamseyRelative/Parallel/15-three) | [6ffb64189c](https://github.com/Drefetr/open-math-agents/commit/6ffb64189c5b13884111468b3f4497d4f8a77c31) | 1 | 3 | Two distinct obstructions to the three-transversal test |
| [16-edge](https://github.com/Drefetr/open-math-agents/tree/e1f3fba8e3c91aa84a618134f9ce1eb226429aa3/RamseyRelative/Parallel/16-edge) | [e1f3fba8e3](https://github.com/Drefetr/open-math-agents/commit/e1f3fba8e3c91aa84a618134f9ce1eb226429aa3) | 2 | 9 | Last-row criterion, one-centre construction and necessary nonempty T |
| [17-topology](https://github.com/Drefetr/open-math-agents/tree/e018e9ce30eaae382636da1aa6ee270a8fc7ea22/RamseyRelative/Parallel/17-topology) | [e018e9ce30](https://github.com/Drefetr/open-math-agents/commit/e018e9ce30eaae382636da1aa6ee270a8fc7ea22) | 1 | 6 | Class 6 selectors and class 7 packings |
| [18-blocked](https://github.com/Drefetr/open-math-agents/tree/b2ed23ecf1c17f363a1ac2102491b85476630755/RamseyRelative/Parallel/18-blocked) | [b2ed23ecf1](https://github.com/Drefetr/open-math-agents/commit/b2ed23ecf1c17f363a1ac2102491b85476630755) | 1 | 4 | Common point comparison and unchanged-side obstructions |
| [19-spoke](https://github.com/Drefetr/open-math-agents/tree/2564b22e1ba4a211bc38826645fd543697115336/RamseyRelative/Parallel/19-spoke) | [2564b22e1b](https://github.com/Drefetr/open-math-agents/commit/2564b22e1ba4a211bc38826645fd543697115336) | 1 | 4 | Real live spoke clauses and exact old-edit costs |
| [20-batch](https://github.com/Drefetr/open-math-agents/tree/ae5f8dd92a9f1c3cc93ef5b5362f16b1543e4ffb/RamseyRelative/Parallel/20-batch) | [ae5f8dd92a](https://github.com/Drefetr/open-math-agents/commit/ae5f8dd92a9f1c3cc93ef5b5362f16b1543e4ffb) | 1 | 5 | Simultaneous boundary criteria and sharp examples |
| [21-search](https://github.com/Drefetr/open-math-agents/tree/50414e359ec3c5f801335f228e443a14757b42da/RamseyRelative/Parallel/21-search) | [50414e359e](https://github.com/Drefetr/open-math-agents/commit/50414e359ec3c5f801335f228e443a14757b42da) | 1 | 17 | Genuine ordered separation and independently replayable proofs |
| [22-referee](https://github.com/Drefetr/open-math-agents/tree/42cb219ee78d462bcded53186e85928f79bba7ea/RamseyRelative/Parallel/22-referee) | [42cb219ee7](https://github.com/Drefetr/open-math-agents/commit/42cb219ee78d462bcded53186e85928f79bba7ea) | 1 | 8 | Independent audit of 12 and sharp fixed-row robustness |
| [23-lean](https://github.com/Drefetr/open-math-agents/tree/d088ac2f4782c3dd9467429fe48c237daf92fa74/RamseyRelative/Parallel/23-lean) | [d088ac2f47](https://github.com/Drefetr/open-math-agents/commit/d088ac2f4782c3dd9467429fe48c237daf92fa74) | 1 | 15 | Exact Lean equivalences and disjoint-shore corollary |

## 7. Evidence and reproduction

**Replayed controls.** [Replay.txt](Replay.txt) records exact transcript matches for 13–22 and the earlier controls used by 22. The verifier for 21 checks membership witnesses or both branches of each negative proof tree. All five proof files regenerated byte for byte, with no unknowns. Four of the five hosts pass the outside hypotheses. Among those four, the restricted deletion passed 30 of 32 orders, five free rows passed 32 of 32, and free direct, each independence-three type and unchanged-side extension passed all eight sign tests. The order-85 control fails the outside premise.

**Cross-replay.** [Cross.txt](Cross.txt) applies 21's full search and verifier to the 60-label seed in 14, which has no bipartite outside solution and serves only as a control. Across that seed and all five fixtures of 21 it reconstructs each whole-side list by boundary masks, compares it to whole-graph enumeration and checks an extending neighbourhood. It solves the separate first $V$ test from 15, checks the restricted successful rows against 23, and uses 17's repeated-anchor packing with the actual bipartition supplied by 21. A dot means no such bipartition was supplied. All 32 eligible packings succeed. [CrossProofs.json](CrossProofs.json) contains the additional row bitmasks and branch trees in 21’s proof format. The two restricted failures, order 160 and its 164-label enlargement at sign 0, shore 0, order 1, already fail at $V$. They pass the repeated-anchor test on that very order. This finite data does not realize the second type of failure from 15.

**Local controls.** [Checks.txt](Checks.txt) checks matching choices up to eight pairs, all site masks, and small scalar inequalities. It also checks the relaxed count of [Debt §2](Debt.md#2-an-exact-cost-for-combining-two-successful-repairs) on two and three blocks with cyclic successor, eight internal edges, increasing arc directions, all graphs, lists and reservations. The code maximizes over site masks with the private lower charges of 20 §3, charging the union of labels used by $u,w$ outside the reservation. These checks do not instantiate the asymptotic graph constructions.

**Lean scope.** In 23, `deleted_xv_iff`, `inserted_xu_iff`, `realizable_iff` and `disjoint_shore` concern exact criteria and explicit positive hypotheses on one finite exterior. They do not certify the new paper results or the existence of suitable rows on arbitrary hosts. Native Lean 4.33.1 passed all 13 modules, 32 signature and axiom checks, bundled kernel replay and a fresh replay of Audit with its imports. The unpatched Capacity negative control failed at the two expected pattern arities. The existing patch from 11 is applied only in the temporary build. Both optional WASM runs matched 23, with its documented import change for 4.34.1 and concatenated module for 4.33.0-pre. No new axioms or placeholders were added.

**Commands.** Run in a clone of the fork with this branch checked out. Python 3.12.16, Linux x86-64, assertions enabled. The overlay is outside the checkout. No merges are used. Fetch missing pinned Git objects by SHA if a ref has moved.

```bash
set -euo pipefail
git fetch origin '+refs/heads/research/rr-*:refs/remotes/origin/research/rr-*'
here="$PWD/RamseyRelative/Parallel/24-synthesis"
tmp=$(mktemp -d)
python3 -B "$here/stage.py" "$tmp/tree" > "$tmp/stage"
diff -u "$here/Stage.txt" "$tmp/stage"
P="$tmp/tree/RamseyRelative/Parallel"
python3 -B "$here/replay.py" "$P" > "$tmp/replay"
diff -u "$here/Replay.txt" "$tmp/replay"
python3 -B "$here/cross.py" "$P" > "$tmp/cross"
diff -u "$here/Cross.txt" "$tmp/cross"
python3 -B "$here/cross.py" "$P" "$tmp/proofs.json" > "$tmp/generated"
diff -u "$here/Cross.txt" "$tmp/generated"
cmp "$here/CrossProofs.json" "$tmp/proofs.json"
python3 -B "$here/cube.py" > "$tmp/checks"
diff -u "$here/Checks.txt" "$tmp/checks"
```

For Lean use the toolchains, dependencies and pinned asset checkouts of [23](https://github.com/Drefetr/open-math-agents/blob/d088ac2f4782c3dd9467429fe48c237daf92fa74/RamseyRelative/Parallel/23-lean/README.md). The wrapper adapts the source lookup to copy 11's files from the verified overlay instead of using Git inside it. The original SHA-256 checks are retained. See [Lean.txt](Lean.txt) for the transcript digests. It compares against the pinned transcripts, checking the two additional native fresh lines separately.

```bash
{
  bash "$here/lean.sh" "$P" native
  bash "$here/lean.sh" "$P" negative
  bash "$here/lean.sh" "$P" wasm34 "$W34"
  bash "$here/lean.sh" "$P" wasm33 "$W33"
} > "$tmp/lean"
diff -u "$here/Lean.txt" "$tmp/lean"
```
