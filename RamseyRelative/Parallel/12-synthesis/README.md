# Erdős 151 · What survives changes to both anchors?

**No constant number of lost anchor labels suffices on the direct nine-edge graph.**
For every $k\ge1$, some genuine hosts require **exactly $k+1$** on
every shore of both signs, even allowing arbitrary additions and
transfers at the anchors and arbitrary choices of the other five rows.
They satisfy all four outside bipartite hypotheses and none of the four
regions has an independent transversal. There are versions with the
same conclusion after every live route and for every good terminal signing.

**The cost depends on which edges may change.** In these same examples
deleting the single site edge $xv$ permits both original anchors to
stay intact. Either whole signed side even admits induced extension,
and in the live examples we can pay the full debt. These are paper
results. The two deterministic implications used to forbid a direct
repair are checked separately in [Budget.lean](Budget.lean).

## 1. The two results and their dependencies

Fix the ambient marking of a K₄-free host of safe cap $C\ge4$.
A safe set contains no ambient bare edge and no triangle. On the terminal
labels of order $N$, retain every bare edge in both sides and split marked
edges by one signing with no monochromatic triangle. Take an alternating
root with one bare and four marked neighbours as in
[Split](../../Alternating/Split.md). After removing those six boundary
labels the two graphs have the **same labels** $P$ and possibly different
induced exteriors $J$. Work on one sign at a time. Its independent sets
are ambient-safe. The root bounds $\alpha(J)\le b=C-1$. Tops, near sets
and lower traces are all independent sets of $J$ of sizes $b,b-1,m=b-2$.
A shore has original rows $A,A'$ with union $B$ and outside region $Z=P-B$.
Each row hits every top and the two together hit every near set by the
safe insertions in Split. Write $\tau(D)$ for the minimum size of a
bipartite subset of $D$ hitting all tops, infinite if none exists.

For the sites $x,y,z,u,v,w,t$ use rows $X,Y,X',U,V,W,T$ and the edges
$xy,yz,xv,zv,yt,uv,vw,wt,tu$. Call $|B-(X\cup X')|$ the anchor loss.
An incidence erasure may cost zero in this measure when rows overlap.
All lower bounds below therefore apply to incidence erasures too.
For all sufficiently large integers $h$ with $k$ fixed first, the two
constructions give arbitrarily large caps with the following properties.

| Property on each of the four orientations | [Size obstruction](Host.md) | [Two-colouring obstruction](Hybrid.md) |
| --- | --- | --- |
| Minimum in $Z\cup R$ for every $R\subseteq B$ with at most $k$ labels | $2m$ | $2m-d_+-d_-$, with any $k+1\le d_+,d_-\le h^2$ |
| Why every allowed repair fails | A necessary support has at most $2m-1$ points | Every support contains a fixed connected one with parts $m-d_+,m-d_-$. Either colouring forces incompatible top and lower demands |
| What passes | One fixed choice of five rows through both upper ranks after every set of at most $k$ incidence erasures | Same, even with room in both size bounds |
| Sharp upper bound | Erase $k+1$ incidences on one anchor | Same |
| Live version | Prescribe $0\le d\le h^{22}$ deletions before sampling | Same. The numbers $d_\pm$ are independent of this debt |

The hypothesis for the lower bound quantifies over all new anchor rows
of loss at most $k$. The assertion about simultaneous upper tests uses
only erasures. Those quantifiers are different.

1. [Device](Device.md) protects a pair of conflicting choices against
   $k$ released labels. Equal coordinate columns put them on one level,
   and a packet on a five-cycle replaces the whole level. For arbitrary
   mixtures of packets, charge the main direction on disjoint intervals
   and match the other decoys to fresh copies away from those intervals.
2. [Host §§2–5](Host.md) uses this device in the slot argument of 02 and
   the path protection of 10. It imports the [40-point core](../../Bipartite/Example.md),
   checks the constants in [bare separation](../../Components/Separation.md)
   and bounds **all** ambient-safe sets, including mixed classes.
   [Host §6](Host.md) forces a path, excludes neighbours of odd subpaths
   and counts the remaining top witnesses.
3. [Hybrid §§1–4](Hybrid.md) changes the bulk classes using 03. Surviving
   odd paths inside the old anchor union prohibit moving lower witnesses
   to either anchor. A separate top for each flip forces both $U,W$
   into conflict with those lower witnesses. This treats supersets of the
   minimum support and arbitrary overlap as well.
4. [Host §7](Host.md) uses the seed and distant sender inputs of
   [Live](../../Components/Live.md). All statements about every route
   and signing are for the lifted constructions. No criticality,
   first-counterexample minimality or blocked whole side is claimed.
5. [Batches](Batches.md) gives a disjoint leaf-path extension theorem,
   a simultaneous copying bound from the mixed-set estimates, an
   induced extension on the family of 08 and the sharp site-edge
   edit counts on both new families. All positive outputs are checked
   for triangle-freeness and independence in the output graph.

## 2. Implications and their limits

For a triangle-free site graph, require each row independent in $J$
and two rows disjoint along each site edge. For **every independent**
site set $S$ the exact remaining test is

$$
 |S|+\alpha\left(J\left[P-\bigcup_{s\in S}\mathrm{row}(s)\right]\right)\le C.
$$

Indeed its left side is the largest independent set with site part
exactly $S$. In the direct graph there are 12 independent pairs, six
triples and one four-set $xzuw$. Their row unions must hit respectively
all tops, near sets and lower traces. This is equivalent by taking
subsets of any larger missed independent set. The empty set and singles
are automatic. No old anchor test is inherited after an edit. For other
site graphs use the full formula, with all required ranks.

The independent sets $Y\cup\{x,z,t\}$ and $V\cup\{x,z,u,w\}$ give
$|Y|\le m$, $|V|\le m-1$. The pair $yv$ requires $Y\cup V$ to hit all
tops. The union is bipartite, lies outside both new anchors and uses
at most the anchor loss in $B$. Thus [11](#3-source-ledger) and
`no_budget_extension` rule out the first family. The other implication,
`no_extension_of_flips`, needs no size lower bound. For every such
ordered $Y,V$ suppose some top $I$ misses $Y$, some lower trace $M$
misses both anchors, and $I-V$ is complete to $M-V$. Each of $U,W$
must hit $I-V$ by $yu,yw$ and disjointness from $V$. At least one
must hit $M-V$ by $xzuw$. That row is not independent. The witnesses
may depend on the ordered colouring. Hybrid supplies exactly this premise.

| Target for one sign, at the same cap | Status under the four outside bipartite hypotheses | What success gives |
| --- | --- | --- |
| Direct graph with the two original anchor rows | False in general, even with both upper ranks feasible. [Components](../../Components/README.md) already suffices | The next row with zero changes |
| Direct graph with at most one erased incidence | False by 01, 02, 05, 10. Two also fail by 02. Host and Hybrid exclude every constant budget | A free choice of all seven rows on the direct graph |
| Direct graph with all seven rows free | Open. 05 gives an exact residual test and positive cases. Both new families succeed | Seven sites with $J$ induced |
| Seven sites with any triangle-free site graph and arbitrary rows | Open. 06 treats the nine types with site independence three. That subclass and the direct graph of site independence four are different tests | A comparison of order $N+1$ |
| Extend the whole old side by one vertex | Equivalent to an independent transversal of all its independent $C$-sets, vacuous below cap. Open for at least one side in general | Seven sites keeping the six old sites and all old pairs, hence a comparison |
| Any triangle-free graph of order $N+1$ | Open here. 07 gives further comparison criteria under saturation. Suppression and folding may also change the exterior | Debt one paid |
| Order $N+d$ for the full walk debt $d$ | Open in general. 08 and Batches give sufficient compatibility conditions and full recovery on specific live families | Pays this walk. For $d\ge1$ also implies the order $N+1$ comparison by restriction |

For an existence theorem one successful sign, shore and signing on
one attainable remainder suffice. To rule that out, failure must survive
**all** choices admitted by the proposed theorem. Four orientations for
one signing need not exhaust the good signings. Likewise extending a
whole side implies a seven-site solution, but its site graph need not
be the direct one. A one-step comparison need not reproduce the data
required to iterate it. No step moves an independent trace from one sign
to the other or asserts ambient safety after rewiring.

## 3. Source ledger

Base and refreshed `research/ramsey-relative-recurrence` both equal
[abf2f98c4966e44b27619648dad3607abbbc4330](https://github.com/Drefetr/open-math-agents/commit/abf2f98c4966e44b27619648dad3607abbbc4330).
All eleven heads were accessible. The comparisons show 13 commits in
total, zero behind the base and 48 files in the separate directories.
02 and 10 each have two commits. The links go to the exact snapshots.
[Sources.json](Sources.json) records branch names, full commits and
blob IDs. The proposed integration is a separate commit on
`research/rr-12-synthesis` confined to `RamseyRelative/Parallel/12-synthesis/`.
No other branch has been merged or updated.

| Snapshot | Commit | Audited conclusion and scope |
| --- | --- | --- |
| [01-release](https://github.com/Drefetr/open-math-agents/tree/c466ea112152736e3243215b1c2aea0410df1c11/RamseyRelative/Parallel/01-release) | c466ea1121 | Exact cost two in all orientations. The separate star repair can lose a private top hit and a joint near hit in one erasure. This is why reusing the old anchor tests would reject valid repairs. |
| [02-resilient](https://github.com/Drefetr/open-math-agents/tree/f49dc0e4b2eeabeb8659fb96eb4e11c87e9f1237/RamseyRelative/Parallel/02-resilient) | f49dc0e4b2 | First construction has exact cost two. Two.md raises it to three with two pools of alternatives and even cycles, including every route and every good signing in the live version. |
| [03-frontier](https://github.com/Drefetr/open-math-agents/tree/69264e76f81e0ce51ddb8a8604ac2be58bed93cb/RamseyRelative/Parallel/03-frontier) | 69264e76f8 | Unique connected minimum with parts $m,m-d$ for $1\le d\le h^2$. Fixed anchors fail even below saturation. An uncoloured union covering the demands may have neither flip feasible. |
| [04-signed](https://github.com/Drefetr/open-math-agents/tree/457aa059d64c43eae3a9a307f44d8ac6e2f67cdc/RamseyRelative/Parallel/04-signed) | 457aa059d6 | Unbounded cost in **seed** labels on all eight directed missing pairs, with singleton centres and one unpaid residual maximum per direction. These same examples have zero anchor cost. The odd-path test in §3 has additional singleton, same-shore disjointness and empty bare-neighbour row hypotheses. |
| [05-free](https://github.com/Drefetr/open-math-agents/tree/d94f64daa44176a1e20a841d37a1109aca40dbdd/RamseyRelative/Parallel/05-free) | d94f64daa4 | Exact residual test for moving both anchors. A disjoint shore plus near coverage by the two missing cross pairs suffices for free rows. The coverage follows when the bare neighbour has empty exterior row on that sign. Two.md gives exact cost two even for loss of union labels. |
| [06-topology](https://github.com/Drefetr/open-math-agents/tree/a04aa0007dc5e7e95d3a8517ee70c49c9eff5f5b/RamseyRelative/Parallel/06-topology) | a04aa0007d | Nine isomorphism types on seven sites with independence three, 13,842 labelled graphs. An exact two-list test covers all nine. In particular a leaf at the bare neighbour allows an unchanged-side extension. A single bare edge at the root does not imply a leaf at its other end. |
| [07-blocked](https://github.com/Drefetr/open-math-agents/tree/e077088376417b29c0a609f8863c92d523abf7b3/RamseyRelative/Parallel/07-blocked) | e077088376 | Paper only. Whole-side maximum-set tests and a representative argument for the baseline family, even after dense exterior additions under the stated cap, triangle and boundary conditions. Under four-way saturation, independent $S$ in $Q=P-L$ with fewer than $\lvert S\rvert$ neighbours in $J[Q]$ pays debt one for a saturated support $L$. This comparison can change old pairs. |
| [08-batch](https://github.com/Drefetr/open-math-agents/tree/dd0059c3ada9317763f59f975de792e24661c448/RamseyRelative/Parallel/08-batch) | dd0059c3ad | Derangements and deficit partitions give sufficient simultaneous conditions. On its live family the optimum with prescribed menus on $a$ replaced blocks is $C+a-\nu$, where $\nu$ is maximum matching size into the menus. The unrestricted menus have a full matching. See Batches §3 for a separate induced extension. |
| [09-search](https://github.com/Drefetr/open-math-agents/tree/7bca6a1eb35ead938605ba9eef7597aac4001dd2/RamseyRelative/Parallel/09-search) | 7bca6a1eb3 | Exact finite coverage of the two stated domains by shared certificates. The order-85 negative control lacks a bipartite outside transversal in every orientation. The abstract negative example fails host realizability. With no independent outside transversal in any orientation the marked exterior link counts are at least four each and at least 18 in total. |
| [10-audit](https://github.com/Drefetr/open-math-agents/tree/d8d38a180ba66ceec495bfb402b9f3c55756da1d/RamseyRelative/Parallel/10-audit) | d8d38a180b | Audits the baseline forcing, sampling and live quantifiers. In a live lift skip extra classes when selecting fillers. OneContact.md gives a separate cost-two family with the same forced support and upper solution through every one-contact erasure. |
| [11-lean](https://github.com/Drefetr/open-math-agents/tree/ec9b64e9a31d416ab6b52807d5f125047a6f5e44/RamseyRelative/Parallel/11-lean) | ec9b64e9a3 | Conditional Lean declarations for finite counting, the site decomposition, strict capacity, odd-walk forcing, lower trace and all single deletions. The two binder corrections in Capacity.patch are applied only to staged copies. |

**How the results fit together.** The [baseline](../../Components/README.md)
has cost one. The new costs two, three and unbounded occur in different
hosts. Even within the saturation case, the original minimum alone
does not price a release. In 04 the costly rows are the two proposed
seeds for $U,W$, independently of the old anchors at $x,z$. In 08 a
restricted menu can fail despite individual feasibility. Neither loss
bound rules out changing the menu. In 09 there are 1,114,844 accepted
labelled order-63 inputs and 697 accepted slot inputs. Their
107,025,024 and 106,616 successful orientation/edit cases come from
the two finite family arguments. These counts are not independent
solver runs. The order-85 control fails all four unchanged tests but
passes 124 of 132 erasures. It cannot witness a failure under the
outside hypotheses. None of these calculations is used to infer an
asymptotic host or a universal positive conclusion.

## 4. Reproduction

The replay used an isolated overlay from the GitHub connector because
Git transport failed. We verified the agent blob IDs, rechecked the
base sources used in the proofs and replays, and separately tested
`stage.py` against local Git objects. From a checkout of this synthesis
use the following commands with the fork as `origin`. The fetch must
make the pinned commits available. The staging script reads those
objects directly, without switching branches.

~~~sh
set -eu
git fetch origin 'refs/heads/research/rr-*:refs/remotes/origin/research/rr-*'
here="$PWD/RamseyRelative/Parallel/12-synthesis"
tmp=$(mktemp -d)
python3 -B "$here/stage.py" "$tmp/overlay"
rr="$tmp/overlay/RamseyRelative"
python3 -B "$here/replay.py" "$rr" > "$tmp/python"
diff -u "$here/Replay.txt" "$tmp/python"
(
  cd "$here"
  for a in device hybrid batches; do
    echo "python3 -B $a.py"
    python3 -B "$a.py"
  done
) > "$tmp/local"
diff -u "$here/Controls.txt" "$tmp/local"
~~~

[Replay.txt](Replay.txt) records the Python 3.12.16 run of 21 primary
scripts. The four available Python reference transcripts for Components,
03, 06 and 09 matched byte for byte. For the rest the runner records
the actual output and SHA-256. The 03 plant script prepends a directory
that also contains `replay.py`. We preload the intended sibling module
to resolve this import collision without changing any agent source.
09 also produced and independently verified the 104-test JSON result.
Its suite replays the negative controls.

[Controls.txt](Controls.txt) records fresh checks of
[device.py](device.py), [hybrid.py](hybrid.py) and [batches.py](batches.py).
They cover local charging and coordinate choices, partner lists and
both projected colour conflicts for $k=1,2,3,4$, the site tests in
Batches §§4–5, all triangle-free labelled graphs of orders three
through six for the leaf lemma and the stated copying examples.
They do not enumerate the large hosts or verify the probabilistic steps.

**Lean.** Use the pinned compiler assets and runtime prerequisites in
[11's instructions](https://github.com/Drefetr/open-math-agents/blob/ec9b64e9a31d416ab6b52807d5f125047a6f5e44/RamseyRelative/Parallel/11-lean/README.md).
Set `W34` to the root of the indicated wasm-llvm checkout.

~~~sh
bash "$rr/Parallel/11-lean/replay.sh" wasm34 "$W34" > "$tmp/original"
diff -u "$rr/Parallel/11-lean/Checks.txt" "$tmp/original"
bash "$here/lean-check.sh" "$rr" wasm34 "$W34" > "$tmp/lean"
diff -u "$here/Lean.txt" "$tmp/lean"
~~~

[Lean.txt](Lean.txt) records the checked build. The original 11 replay
matched its transcript exactly. The second run adds just the hash and
check of Budget. The two expected binder errors come from a separate
negative control on unpatched Capacity. The positive run uses 11's
staged patch and changes the first import in the temporary Candidates
from Std to Init for the WASM 4.34.1 compiler. The original 45 axiom
reports and the four new ones use only subsets of propext,
Classical.choice and Quot.sound. No new axioms, solver assumptions
or imports in a numerical endpoint are needed. Native Lean 4.33.1
was unavailable. The monolithic 4.33.0-pre run with Std is a supplied
log from 11, not an independent rerun of this synthesis. Neither the
asymptotic constructions nor the positive batch arguments have been
translated into Lean here.

## 5. Next implication to test

The first open direct implication is **free seven rows on the nine
edges**. An obstruction has to survive arbitrary changes to both
anchors, including the five-cycle construction of 05. A focused
parallel question is whether both *whole* sides can be blocked under
four-way saturation. Apply 07 §2 to the actual signed graphs, before
any edge minimization. Exclude a leaf at $p$ on either side by
[Batches §1](Batches.md). For a putative comparison failure impose
the deficiency and uniqueness tests of 07 as well. Ask whether the
two lists of required misses can be realized in the same ambient
marking. Whole-side blockage alone would still leave arbitrary
comparison open.

A smaller constructive target is [Batches §5](Batches.md). Delete
$xv$, keep the original anchors, and take $Y=T=\varnothing$.
Can the three independent top transversals there always be chosen
on one orientation with the two near requirements and the one
residual lower requirement? The equivalence is exact within this
restriction. A negative answer there would leave the other rows
and site graphs available.

The remaining Ramsey-relative bridge is to obtain a triangle-free
graph of order $N+d$ at cap $C$ for **every** required noncolourable
host or to give a comparison bypassing the walk. This would address
the K₄-free equality $M_4(C)=M_3(C)$ together with the colourable
branch. Neither finite host-price feasibility nor the case of
ambient graphs containing a K₄ follows from the present synthesis.

