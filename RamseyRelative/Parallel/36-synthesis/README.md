# Erdős 151 · Round 3 reconciliation

**One old pair change can fail at any adaptive debt, even with every local clause individually removable.** For every $d\ge1$, $0\le g<d$ and every sufficiently large exact safe cap $C$, there is a noncolourable K₄-free host where every adaptive route deletes the same $d$ roots. For every good signing of the remainder, on **each** sign, the best gain with at most one old pair change is exactly $g$. Two specified old bare-edge erasures permit gain at least $g+d$ with identical new rows for all those sides. Thus the price of paying the debt on this family is exactly two. In particular the case $d=3,g=2$ defeats a one-edit continuation even after reselecting the successful pair.

**This is a paper theorem.** [Walk §§1–4](Walk.md) proves it by sharing the marked cores of 31 between two private layers and applying the class argument of 32. Each root has ten clauses, each removable in isolation. Sharing the core is essential for that assertion. In an untouched layer, a missing class would leave a disjoint maximum. The target completions and common missed nears then inject the new vertices into $g$ free labels even after one edit. For attainment, erasing one switch edge per layer charges the first additional vertex. Separate switches charge the others for **every subset** of the new vertices. [Walk §5](Walk.md) also explains a limitation of iterating the symmetric construction to force higher edit costs. The theorem gives no universal upper bound of two.

The main alternating-boundary results are independent of this live example.

* [Rows](Rows.md) gives exact prices for rows shared between orders. On 27's family, $1\le k\le d$, the price after deleting $xv$ is $k$ per order and $4k$ for a common five-row choice. Restricting $T$ to the real row of $p$ changes these to $d$ and $8d$. Even with $k=1$ the least bipartite support for repeated packing can grow without bound.
* [Contacts](Contacts.md) couples 29 and 30. Exactly two bare contacts, disjoint mixed nears on each sign and pentagons avoiding all four links can coexist with **failure of repeated packing on every order and every outside colouring**. Both ordered anchors still work for the direct graph. The whole side also extends.
* [Cuts](Cuts.md) reduces the remaining two-component cases of 28 and proves sharp induced extension bounds on the path example of 29. [Comparisons](Comparisons.md) tests the competing repairs, including all negative branches in the nine-host cross-check.

The live obstruction, high contact prices and repeated-packing failure are **different families**. Nothing here asserts their simultaneous realization. There is no new numerical cap threshold.

## 1. State and quantifiers

A safe set in the ambient K₄-free graph avoids both bare edges and triangles. Mark edges in triangles before deletion. At cap $C\ge4$ let a good signing on $F$ of size $N$ split every surviving triangle. Each side $H$ retains the bare edges and one sign. It is triangle-free and its independent sets are safe. For one alternating root with bare neighbour $p$ and four marked neighbours inducing the alternating square, remove these six labels to get $P$. Work with one $J=H[P]$ at a time. See [Split](../../Alternating/Split.md) and [Seven](../../Private/Seven.md).

Set $b=C-1$, $m=C-3$. Tops, nears and lowers are **all** independent sets of $J$ of sizes $b,b-1,m$, including ones not extendible to a top. We have $\alpha(J)\le b$. Write $A,A'$ and $D,D'$ for the link rows, matched as $AD',A'D$, and $E$ for the row at $p$. Each link row hits every top, each shore union hits every near, and mixed nears missing $A\cup D$ or $A'\cup D'$ meet $E$. These facts apply to the original rows. An outside hit is off the entire original shore union. The focus assumes a bipartite top hit and no independent top hit there on both shores on both signs. Saturation would require all four minimum bipartite sizes to be $2m$. No such assumption, nor criticality, is built into the focus.

For an independent set $I$ of sites in a triangle-free site graph, with independent rows disjoint along edges, use the exact completion size
$$
 |I|+\alpha\left(J\left[P-\bigcup_{i\in I}R_i\right]\right).
$$
Demand at most $C$ for every $I$. This follows by maximizing the exterior part with that site part fixed. A seven-site success gains one with $J$ induced. There are eight ordered choices for our fixed signing and root. A common-row choice asks for the same indicated row subsets across orders, checked separately in their own graphs. Arbitrary rewiring carries no ambient safety guarantee.

The direct graph has edges $xy,yz,xv,zv,yt,uv,vw,wt,tu$ and ordered rows $(A,Y,A',U,V,W,T)$ when anchors are fixed. Write $\tau,\tau_E$ for the minimum size of $T$ after deleting $xv$, respectively unrestricted and with $T\subseteq E$. Use infinity for infeasibility and minimize over orders only when indicated. A free direct construction can replace the anchors too. Repeated packing refers to the more restrictive class 7 prescription in 29 §1.

## 2. Implication index

Numbers refer to the permanent reports in §5. Unless specified, these are paper statements on one signing. The conclusions in different rows may use different constructions.

| Inputs | Conclusion | Scope and first limit |
|---|---|---|
| 34 on 24 | Matching, Free, Sides and Debt pass the referee audit. Matching has exact independent gains $C-3$ exterior-only, $C-2$ common and $C$ one-sign. | Sides can use a connector cover by the ends of one retained edge. This unrestricted comparison can change the exterior. Hall's criterion in Debt retains its specified row domains. |
| 25, 35 | The two-support and final-row tests are equivalent through the same 29 independent masks. | 35 proves the graph and final-row equivalences in Lean. Existence of a passing choice remains open. |
| 25, 26 | Simultaneous failure implies an eligible edge in 25 and failed exchange lists at every such edge. It also implies $\lvert P\rvert=O(\Delta^5)$ and all but $O(\Delta^4)$ points carrying eight specified triangles, with $\Delta$ bounding both exterior degrees. | The latter bound needs no outside hypotheses. The triangle pattern alone is insufficient. |
| 27, 33 | Every pair of **finite** positive prices $k\le d$ occurs uniformly across the eight orders. The independent construction of 33 gives $(1,2k)$. | These are unbounded finite prices. No example proves all eight $\tau=\infty$. |
| 28, 34, Cuts | Restrict each sign to its own union of lowers. Under both independent blockages and one outside bipartite hit, free direct failure requires connectedness. With both outside hits every cut leaves two components. | If no top uses the cut, one component is a singleton. In the mixed case at least one of the loss-one piece with the cut and the neutral piece lacks an independent transversal of its maxima. Neither result proves 2-connectivity. |
| 29, 30, Contacts | Packing can fail on all eight orders even with two bare contacts at $p$. For 30, if on each side there is a unique connector, the same unordered edge, and disjoint open neighbourhoods in $M$, the unrestricted comparison succeeds. | The construction here has multiple connectors. A unique connector and no double incidence at a missing pair suffice on one side under the disjointness hypothesis. The eleven-site proof need not keep $J$. |
| 31, including Two | A genuinely selected single deletion can cost exactly two old changes on every signing and sign despite every clause being removable. The follow-up also rules out arbitrary additions alone on its family. | The two edits and six new contacts in that follow-up are common. The stronger additions-only obstruction is not assumed in Walk. |
| 32, including TwoEdits and Small | For prescribed debt $d$ and unedited gain $g<d$, examples with exact repair prices one and two exist, even with a unique small colourabilizing deletion set. For three deletions and $N\le2C-1$ in a noncolourable host, some sign gains three unchanged. | The two-edit example of 32 erases marked edges. Walk uses bare erasures and individual clause removability, relinquishing uniqueness among arbitrary deletion sets. |
| 33, Comparisons | Every tested free direct graph and whole side succeeds. The 160-label pack example separates two obstructions on reversed orders. | Finite, fully replayed. This is not evidence of existence for all caps. |
| 35 | The residual search outside the first anchor can be restricted to $C-4$ points. At $C=4$ only an empty projection obstructs a fixed passing preliminary choice. | At $C=5$ two nonempty demands can clash. A negative certificate on one domain cannot refute all preliminary choices. |

For the cut-row equivalence take $K=U\cup W$, $B=V\cup T$, $Z=P-(A\cup A')$. The first two are disjoint bipartite supports, with independent $Y\subseteq Z$. Both hit tops. The union $K$ hits nears missing at least one of $A,A',Y$ and lowers in $Z$. The union $B$ hits nears missing $A$. In $B$, contacts of $A'$ are pinned to $T$ and contacts of $Y$ to $V$. Each top missing $Y$ must meet each of $U,W,V$. The same conditions, when $Y,U,W,T$ are chosen first, leave exactly an independent hit by $V$ in $P-(A'\cup K)$ of the following projected traces.

* Every top missing $Y$ **or** missing $T$.
* Every near missing $A\cup T$.

The equivalence follows by separating the remaining masks $yv,vt,xvt$. [Rows §1](Rows.md) gives the isolate conventions. There is no choice of a different $K$ for each demand. With $xv$ restored, $V$ must also avoid $A$, but $xvt$ is no longer independent. This explains how deleting an edge can raise the minimum price while enlarging the allowed domain.

## 3. Composing actual restorations

Let $H^*$ be the **one** old graph after all intended pair changes on the chosen side. Count a change of an old unordered pair as one. Choosing the contacts of a newly restored vertex costs no old change. Recompute triangle-freeness and rank on $H^*$. For new vertices $1,\ldots,d$ with triangle-free internal graph $L$ and rows $R_i$, first require that each row is independent in $H^*$ and that rows are disjoint on edges of $L$. Then for every independent $I$ of $L$ require
$$
 \alpha\left(H^*-\bigcup_{i\in I}R_i\right)\le C-|I|.
$$
This is necessary and sufficient by the same completion argument, including the empty case. Thus at three restorations each singleton must hit all independent $C$-sets, every nonadjacent pair must jointly hit all $(C-1)$-sets and an independent triple must hit all $(C-2)$-sets. If $|I|>C$ the test fails automatically. An intersecting pair cannot be joined. The minimal conflicting pairs for joint hits force new edges, which themselves must avoid triangles. All decisions refer to one signing and one side throughout.

[Walk](Walk.md) proves that these requirements can block even an entirely reselected extension with one old edit, although local clause releases and any desired smaller unedited gain are present. Conversely its constructive rank loss pays **every** subset, so it supplies a genuine simultaneous repair on that family. Separate local repairs need not compose. A site-edge deletion in a seven-site gadget is not an edit count on a whole side.

**A transferable recurrence from 32 §5.** Keep a table $f(P,S)[L]$ giving the largest independent subset of old labels $P$ that leaves exactly the labels $L$ available among the proposed new vertices $S$. For an old vertex $v$ put $D_v=\{i:v\in R_i\}$. Splitting on membership gives the pointwise recurrence
$$
 f(P,S)=\max\{f(P-v,S),\ 1+f(P-N_{H^*}[v],S-D_v)\}.
$$
The empty table domain has value zero at $L=S$ and minus infinity elsewhere. At the full state require $f(F,V(L_{\rm new}))[L]+\alpha(L_{\rm new}[L])\le C$ for every attainable mask, writing $L_{\rm new}$ for the fixed graph of new vertices. For at most three additions it is exact to enumerate bipartitions and install every cross edge allowed by disjointness. All triangle-free graphs of that size are bipartite and adding these edges can only help. The new rank is then the mask size minus its maximum matching size. On an unchanged old side the local forbidden-subset test of 32 can sometimes pay this inequality from ambient safety. After an old edit the exact rank test still applies, but that safety argument would need a new justification.

## 4. Verification and reproduction

I used a separate worktree at the refreshed Round 2 synthesis `11e151991283a453d6fa95bc38288f297f328b7a`. The referee report was checked first. [Sources.json](Sources.json) records every Round 3 commit and blob. [stage.py](stage.py) reads the two earlier ledgers as well, checks ancestry, commit counts and the complete added-only diffs against the respective bases, then exports the files into a new overlay and hashes the results. [Stage.txt](Stage.txt) records 230 verified report blobs across the three rounds, 98 this round. No missing or conflicting input was found. During reconciliation 31 advanced from `573a39cfeb4b4360c2c9a08eefaeba51c9f41bfb`. The new switch proof and both checks are included. The two commits of 32 were already present. Later branch updates are outside these pins.

From a checkout of this synthesis in the fork with Git, Bash, GNU patch and coreutils, Python 3.12 (tested on 3.12.16), native Lean 4.33.1 and `leanchecker` on PATH, run the following. Fetch any missing historical objects by the pinned SHAs if the branch names have changed. The search regeneration may take several minutes.

```bash
set -euo pipefail
unset PYTHONOPTIMIZE
git fetch --no-tags origin 'refs/heads/research/rr-*:refs/remotes/origin/research/rr-*'
d="$PWD/RamseyRelative/Parallel/36-synthesis"
tmp=$(mktemp -d)
python3 -B "$d/stage.py" "$tmp/tree" > "$tmp/stage"
diff -u "$d/Stage.txt" "$tmp/stage"
P="$tmp/tree/RamseyRelative/Parallel"
bash "$d/replay.sh" "$P" > "$tmp/replay"
diff -u "$d/Replay.txt" "$tmp/replay"
bash "$d/lean.sh" "$P" > "$tmp/lean"
diff -u "$d/Lean.txt" "$tmp/lean"
(cd "$P/33-search" && sh reproduce.sh .. && sh reproduce.sh) > "$tmp/search"
diff -u "$d/Search.txt" "$tmp/search"
python3 -B "$d/pentagon.py" > "$tmp/pentagon.json"
python3 -B "$P/33-search/search.py" "$tmp/pentagon.json" --nodes 20000 > "$tmp/pent"
cmp "$d/Pent.json" "$tmp/pent"
python3 -B "$d/cross.py" "$P" > "$tmp/cross"
diff -u "$d/Cross.txt" "$tmp/cross"
python3 -B "$d/local.py" "$P" > "$tmp/local"
diff -u "$d/Local.txt" "$tmp/local"
```

* [Replay.txt](Replay.txt) compares the referee controls, 24's matching logic, 25–32 and the supplemental checks with their pinned outputs. The parameterized hosts and new synthesis theorems remain paper proofs. [Local.txt](Local.txt) checks finite projection pairs, all switch selections through debt 12, 470 local boundary charges, site masks and the duplicated-isolate example.
* [Search.txt](Search.txt) records byte-for-byte regeneration on the five earlier and three new inputs. Both 33 runs also check their expected transcripts, including the proof-tree and corruption tests. [Cross.txt](Cross.txt) adds 30's example and compares all 72 orders, with 728 positive, 78 negative and zero unresolved decisions. See [Comparisons](Comparisons.md) for exact domains.
* [Lean.txt](Lean.txt) matches the native and negative transcripts of 35. The wrapper replaces only the Git lookup and source location with the verified overlay. Unpatched `Capacity.lean` still fails the two documented syntax checks. The existing compatibility patch from 11 is applied **only to a temporary build**. All 23 modules passed kernel replay, 32 inherited and 43 new signature and axiom checks passed, and the fresh audit passed. Among the new reports one has no axioms and the others use only `propext`, `Classical.choice` and `Quot.sound`. This verifies the finite graph reductions, not universal existence, the new paper constructions or the Python search by reflection. No endpoint or imported Lean source was edited.

## 5. Permanent source ledger

All paths in this table point directly to the separate research branches at immutable commits. The [base synthesis](https://github.com/Drefetr/open-math-agents/tree/11e151991283a453d6fa95bc38288f297f328b7a/RamseyRelative/Parallel/24-synthesis) indexes the previous reports.

| Report | Commit | Commits ahead | New files |
|---|---|---:|---:|
| [25-supports](https://github.com/Drefetr/open-math-agents/tree/ddecd80ecb7bea0c5257031c8bbfb45a564e4e7a/RamseyRelative/Parallel/25-supports) | [ddecd80ecb7b](https://github.com/Drefetr/open-math-agents/commit/ddecd80ecb7bea0c5257031c8bbfb45a564e4e7a) | 1 | 4 |
| [26-resistance](https://github.com/Drefetr/open-math-agents/tree/acd5a83264b3c241b6b0332a087dc4c7d0c66e30/RamseyRelative/Parallel/26-resistance) | [acd5a83264b3](https://github.com/Drefetr/open-math-agents/commit/acd5a83264b3c241b6b0332a087dc4c7d0c66e30) | 1 | 6 |
| [27-contact](https://github.com/Drefetr/open-math-agents/tree/11d0acd30cb3a5ade6bc91ea97ff31dc8527c7c1/RamseyRelative/Parallel/27-contact) | [11d0acd30cb3](https://github.com/Drefetr/open-math-agents/commit/11d0acd30cb3a5ade6bc91ea97ff31dc8527c7c1) | 1 | 3 |
| [28-cut](https://github.com/Drefetr/open-math-agents/tree/eb472c0f4bcc07645cf47bcb9bcce344d19a90dd/RamseyRelative/Parallel/28-cut) | [eb472c0f4bcc](https://github.com/Drefetr/open-math-agents/commit/eb472c0f4bcc07645cf47bcb9bcce344d19a90dd) | 1 | 5 |
| [29-packing](https://github.com/Drefetr/open-math-agents/tree/f7917e77ce120e8e4b208ff219ec6cc8992f7825/RamseyRelative/Parallel/29-packing) | [f7917e77ce12](https://github.com/Drefetr/open-math-agents/commit/f7917e77ce120e8e4b208ff219ec6cc8992f7825) | 1 | 6 |
| [30-pentagons](https://github.com/Drefetr/open-math-agents/tree/ae020aa47340256c9c46d8cefe83dbbac252d61c/RamseyRelative/Parallel/30-pentagons) | [ae020aa47340](https://github.com/Drefetr/open-math-agents/commit/ae020aa47340256c9c46d8cefe83dbbac252d61c) | 1 | 3 |
| [31-exchange](https://github.com/Drefetr/open-math-agents/tree/dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500/RamseyRelative/Parallel/31-exchange) | [dc80d1ed5bb5](https://github.com/Drefetr/open-math-agents/commit/dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500) | 2 | 10 |
| [32-triple](https://github.com/Drefetr/open-math-agents/tree/8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088/RamseyRelative/Parallel/32-triple) | [8de4ff9b1aa9](https://github.com/Drefetr/open-math-agents/commit/8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088) | 2 | 11 |
| [33-search](https://github.com/Drefetr/open-math-agents/tree/f6ef49aef8c2686b0facf1094caf7ea4e99ef036/RamseyRelative/Parallel/33-search) | [f6ef49aef8c2](https://github.com/Drefetr/open-math-agents/commit/f6ef49aef8c2686b0facf1094caf7ea4e99ef036) | 1 | 26 |
| [34-referee](https://github.com/Drefetr/open-math-agents/tree/66deb38ebb115e0cc9cf812cf7baecbd331178d2/RamseyRelative/Parallel/34-referee) | [66deb38ebb11](https://github.com/Drefetr/open-math-agents/commit/66deb38ebb115e0cc9cf812cf7baecbd331178d2) | 1 | 9 |
| [35-lean](https://github.com/Drefetr/open-math-agents/tree/c7457136036f0e7ce98003d7df4e321bd1f1d187/RamseyRelative/Parallel/35-lean) | [c7457136036f](https://github.com/Drefetr/open-math-agents/commit/c7457136036f0e7ce98003d7df4e321bd1f1d187) | 1 | 15 |

## 6. Remaining Ramsey-relative bridge

Let $M_4(C)$ be maximum order under the K₄-free safe cap and $M_3(C)=R(3,C+1)-1$ maximum order under the triangle-free independence cap. The latter graphs already give $M_3(C)\le M_4(C)$. Colourable hosts give the reverse comparison individually. For a general noncolourable host leaving $N$ labels after $d$ deletions, the missing uniform step is to produce **some** triangle-free graph of order $N+d$ and independence at most $C$. A proof may choose one successful route and signing, change the exterior, or abandon the original labels entirely. Even a universal one-step seven-site theorem would still require a way to pay the remaining debt. The live counterexamples concern limited edits and do not refute this bridge. Invoking a uniform lower bound for $M_3(C)-M_3(C-1)$ to provide the missing vertices would require a separate Ramsey-gap theorem. The unrestricted case with a K₄ is also separate.

**Next question.** Take a genuine adaptive three-deletion route, a specified good signing and a terminal side admitting an unedited gain of two, with the ten individually removable clauses of 31 at each of three independent deleted roots. Must some side of this signing admit gain three after at most two old pair changes, allowing the pair to be reselected? A negative example must resist every pair of edits on both signs, including the two cross erasures of Walk §5. A positive proof must pay all three ranks on a single edited graph. This tests whether the exact lower bound survives the first genuinely joint restoration problem.
