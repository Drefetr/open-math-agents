# Round 2 · Referee report on unbounded anchor loss

**Verdict.** Both existence theorems in [the synthesis](../12-synthesis/README.md)
pass as paper proofs. The optimum on the labelled nine-edge graph
is exactly $k+1$ on **all four orientations of the same host** in
each family. This includes the live versions. I found two omitted
qualifications in the construction instructions, given below with
their consequences. Neither affects an inference needed for the
theorems. The size obstruction and the two-colouring obstruction
are different proofs.

There is also a sharp robustness result beyond the stated $k$ erasures.
Write $w=k+1$. In each orientation the largest integer $e$ for which
**one fixed choice of five rows** passes every triangle and both
upper ranks through **every** set of at most $e$ incidence erasures is

$$
 e_{\rm Host}=2w-1,\qquad
 e_{\rm Hybrid}=\min(2w,d_++2,d_-+2)-1 .
$$

The proof and matching failure witnesses are in §3. The same examples
allow a one-edge repair with the original anchors, a two-edge repair
if site independence three is required, and induced extension of
either whole side. They leave unrestricted comparison open.

## 1. Hypotheses, dependencies and qualifications

Fix an integer $k\ge1$. First choose and freeze the finite device
using its own sufficiently large integer parameter. For all sufficiently
large outer integers $h$ take $s=h^4$, $n=h^{20}+O_k(1)$ with the
residue in [Counts §1](Counts.md), $b=n+s$, $C=b+1$, $m=b-2$.
In Hybrid choose any integers $w\le d_\pm\le h^2$. Prescribe
$0\le d\le h^{22}$ live deletions before sampling, separately from
$d_\pm$. These are arbitrarily large exact caps. No uniform threshold
for $h$ independent of $k$ is asserted.

In the K₄-free ambient graph a safe set avoids every triangle and
every bare edge. An edge is bare if it belongs to no triangle. Keep that marking after deletions. On the
terminal $N$ labels keep bare edges on both sides and sign every
surviving marked edge once so each triangle splits. The base version
uses one specified signing. The sender version works for **every**
live route to colourability and **every** good terminal signing,
including at $d=0$. Only here do we need signal senders and, for
positive debt, separate uncolourable seeds.

The root has one bare neighbour $p$ and four marked neighbours
inducing the alternating four-cycle. Remove these six labels. Work
on the signed exterior $J$ on $P$ for just one sign and one anchor
shore, with original rows $A,A'$, $B=A\cup A'$, $Z=P-B$.
Tops, nears and lower traces comprise **all** independent sets in
this $J$ of sizes $b,b-1,m$. By splitting and bare retention,
independent sets of an old side are ambient-safe. The root gives
$\alpha(J)\le b$. By [Split](../../Alternating/Split.md), a missed
top could take the root and the missed link vertex safely, and a
jointly missed near could take the root and both shore mates.
Their spokes are marked, the mates nonadjacent and any triangle
through one mate and two trace points would be monochromatic.
This proves the original hits without assuming a leaf. No edited
anchor inherits them automatically. The constructions imply the
four outside bipartite hypotheses and exclude independent outside
transversals. No criticality, saturation in Hybrid, or leaf assumption
in this reduction is used.

### Claim ledger

Here S denotes [Parallel/12-synthesis](../12-synthesis/).
The detailed proofs are part of this report.

| Claim in S | Necessary dependencies | Verdict and location |
|---|---|---|
| Device §§1–2,5 | Grid matching, modular levels, five-cycle packets | Pass. [Grid §§1–3](Grid.md) checks the full replacement across different packets and copies. |
| Device §§3–5 | Hall on all small subsets, eligibility before sampling, deletion | Pass. [Grid §§2–3](Grid.md) separates main, trigger and rival intervals. The constants may depend on $k$. |
| Host §2 | Device with its full hypotheses, signed slot choice | Loss and avoidance pass. Restore the anchor qualification below. [Grid §4](Grid.md) |
| Host §§3–5, Hybrid §§1–2 | Core, slot refunds, ordinary trees, matching or blockers, separation | Pass. [Counts §§1–3](Counts.md) checks every safe set before using any sign. |
| Host §§1,6 | Path completions, odd subpaths, target pairs, site degree | Pass. §2 gives the size bound for every budgeted transversal. |
| Hybrid §§3–4 | Connected forced support, surviving odd anchor paths, two bulk tops and two lower traces | Pass on arbitrary supersets and transfers. §2 checks both flips separately by one argument indexed by the bulk class. |
| Host §6, Hybrid §5 | Uniform unit losses, available pools, independent masks | Pass with the class restriction below. §3 strengthens the erasure radius and checks the exact repair. |
| Host §7, Hybrid §2 | Seed, distant senders, expansion into surviving destinations | Pass. [Counts §4](Counts.md) also gives a nested family and a stronger simultaneous copy bound. |
| Batches §§1–3 | Leaf paths, weighted independence, 08 neutral count | Pass under the respective hypotheses. §4 and [Counts §4](Counts.md) |
| Batches §§4–5 | Original anchor guarantees, triangle tests, full site enumeration | Pass, including necessity within the specified empty-row restriction. §4 |
| Budget.lean | Conditional support or trace witnesses | Recompiled. The host constructions and the positive results remain paper proofs. §5 |

### Corrections to literal readings

1. In [Host §2](../12-synthesis/Host.md#2-a-block-protecting-up-to-k-vacancies)
   insert **with the anchors absent** in the full-grid attainment
   sentence and the following avoidance sentence. At most one
   selected trigger alone does not suffice. Select both same-shore
   anchors and neither trigger. This is safe and leaves zero grid
   points available. [Device](../12-synthesis/Device.md) states
   the correct hypothesis. Only exterior completions use attainment.
   Upper bounds with anchors present use just the loss inequality.
2. In [Hybrid §5](../12-synthesis/Hybrid.md#5-attaining-the-two-upper-ranks-and-the-exact-edit-cost)
   read both occurrences of “per class” in the positive repair as
   **per old class**. In the live lift even the sender class has
   no unit to choose. All three ranks avoid extra labels by Counts §3.
   Also the $\Omega_k(n)$ pool estimate there applies to the greedy
   choices **after** fixing the designations. The designation pools
   themselves have only $d_\sigma+2$ points, sufficient for two.

## 2. Lower bounds on all four orientations

The sites $x,y,z,u,v,w,t$ have rows $X,Y,X',U,V,W,T$ and edges
$xy,yz,xv,zv,yt,uv,vw,wt,tu$. For any triangle-free site graph,
require row independence in $J$ and disjointness across site edges.
These are the remaining triangle tests. For every independent site
set $I$ the largest possible occupancy is
$$
 |I|+\alpha\left(J\left[P-\bigcup_{s\in I}\operatorname{row}(s)\right]\right).
$$
The empty set and singles pass automatically. Here are all other
independent sets for the original edges, obtained by separating
cases with $y$, with $v$ but no $y$, and with neither.
They agree with [Seven §1](../../Private/Seven.md).

| Rank to hit | Masks |
|---|---|
| Top | $xz,xu,xw,xt,yu,yv,yw,zu,zw,zt,uw,vt$ |
| Near | $xzu,xzw,xzt,xuw,yuw,zuw$ |
| Lower | $xzuw$ |

These tests are exact by taking subsets of any larger missed trace.
For arbitrary new anchors put $\lambda=|B-(X\cup X')|$.
The pair $yv$ forces $L=Y\cup V$ to hit every top.
It is bipartite, allowing overlap by placing duplicates on just
one side, and is disjoint from $X\cup X'$ by four edges. Thus
$|L\cap B|\le\lambda$. For full success the independent sets
$Y\cup\{x,z,t\}$ and $V\cup\{x,z,u,w\}$ give
$|Y|\le m,\ |V|\le m-1$. None of these arguments assumes that
the modified graph has retained an ambient safety interpretation.

**Common forcing.** Take any bipartite transversal $L$ with
$|L\cap B|\le k$. If a point $\xi$ of $Q$ were absent, choose
$\xi$ alone and use [Grid §4](Grid.md) independently in every
block of the home path class. The designated slot choices work
for that singleton. Replacement preserves compatibility and
[Counts §2](Counts.md) protects the entire witness. Its size is
$1+(b-1)=b$ and it misses $L$. Thus $Q\subseteq L$.
Every target-class point would close an odd cycle on its two path
neighbours, so no such point belongs to $L$, even if released.
The single-leaf tops now force every ordinary bulk point, and
the paired tops force a member of every designated target.
Live extra labels do not enter any of these witnesses.

**Host, the saturated case.** In each bulk there are four designations,
two per shore. With the notation of Counts §1 put
$$
 L_* = Q\cup((X_+\cup X_-)\cap Z).
$$
Its parts are even positions with the outside plus points and odd
positions with the outside minus points. Each of the two internal
matching edges in each bulk loses a home endpoint. There are no
path-to-bulk edges. Every top is hit, since a path top uses $Q$,
each target top uses an ordinary leaf or a full designated pair,
and there are no bulk tops. The four designated targets are disjoint,
so the forcing count gives
$$
 |L|\ge 2s+2(n-4)+4=2m=|L_*|.
$$
Consequently the minimum in $Z\cup R$ is exactly $2m$ for **every**
$R\subseteq B$ of size at most $k$. No independent transversal fits
since $2m>b$. The degree bounds exclude any repair with $\lambda\le k$.
This count does not need containment of $L_*$ after releases.

**Hybrid, the two-colouring case.** Write $i$ for the home shore,
$Q_+,Q_-$ for the even and odd positions, and
$$
 L_\sigma=Q_\sigma\cup(X_\sigma-D_i^\sigma),\qquad
 L_*=L_+\cup L_- .
$$
Each opposite-shore designation has $k+1$ distinct home partners.
At least one of them is outside $L$, so the paired tops force this
opposite designation. Thus $L_*\subseteq L$. Its displayed parts
are independent, including at the bridge. The same top classification,
now with full $X_\sigma$ in a bulk top, proves transversality.
Both parts have size $m-d_\sigma\le m-1$, so either ordering fits
the degree bounds. This is the unique minimum in every $Z\cup R$
above and there is no independent one since $Q$ has edges.

Between the two ordinary sets the sampled graph is connected.
A component with larger side below $H$ contradicts expansion of
that side. Once one side reaches $H$, expanding $H$ points makes
the other reach $H$ as well. Two components now contradict large-set
separation. Each designation has a neighbour in the other ordinary
set by singleton expansion. The bridge fixes the relative colouring
with $Q$. Thus $J[L_*]$ is connected without isolates.

Suppose $\lambda\le k$ and a repair exists. In the bipartite cover
$Y,V$ no point of $L_*$ can occur twice, since any neighbour in
$L_*$ then has no row. In **either** ordered colouring let $\sigma$
be the class with $L_\sigma\subseteq V$ and $L_{-\sigma}\subseteq Y$.
Every home designation in $D_i^\sigma$ sees an opposite ordinary
point in $Y$, so even a released one cannot join $Y$. The top
$I_\sigma=Q_\sigma\cup X_\sigma$ misses $Y$. By $yu,yw$, **both**
$U,W$ must meet $D_i^\sigma$, because each avoids $V$.

One of the $k+1$ disjoint three-edge grid paths survives wholly
in $X\cup X'$. Adjacent vertices occupy opposite rows and no vertex
on it can be duplicated. The endpoints therefore occupy different
rows even after arbitrary transfers. Each blocker in $B_i^\sigma$
sees both endpoints, excluding it from both anchors simultaneously.
The trace
$$
 M_\sigma=L_\sigma\cup B_i^\sigma
$$
has size $m$, is independent by the bulk and bridge prescriptions,
and misses both new anchors. The $L_\sigma$ part is already in $V$.
The mask $xzuw$ demands a blocker in $U$ or $W$. That row also
needs a home designation, impossible by the complete join. Taking
$\sigma=+$ and $\sigma=-$ covers the two flips on every superset.
The witnesses may depend on the colouring. Neither $T$ nor support
minimality entered. All sign-dependent choices above were made in
one exterior at a time.

## 3. Upper robustness and sharp positive rows

For a fixed orientation let $c$ be the minimum number of old anchor
incidences into a top. The two original rows are disjoint here.
No old point sees two vertices of one shore, including after sender
attachment and bare sampling. This last disjointness is a property
of these constructions.

* A target top uses all $2w$ home filler contacts. A singleton
  ordinary-leaf witness has exactly those contacts, since the
  ordinary leaf and tree ends miss the link.
* A path top of the home class meets every leaf unit. On the
  opposite path class its at least $k+2$ full copies each give two
  distinct hits, one per anchor. This uses splitting on the chosen
  sign and the disjoint opposite columns of a full core.
* Host has no bulk top. In Hybrid a bulk top uses every designation
  of that bulk. The top $Q_\sigma\cup X_\sigma$ has exactly
  $d_\sigma+2$ home contacts.

Hence $c=2w$ in Host and $c=\min(2w,d_++2,d_-+2)$ in Hybrid.
Erasing all $c$ contacts of an attaining top defeats $xz$ for
**every** choice of the other rows. For the converse take $V$ to be
the plus part of the displayed $L_*$ and $Y$ the minus part.
Set $U=W=K$ and choose $K,T$ according to this table.

| Pool | $K$ | $T$ |
|---|---|---|
| Each old path or target class, both families | Two units | Two different units |
| Host bulk | None | None |
| Hybrid plus bulk | Two home designations | Two ordinary points |
| Hybrid minus bulk | Two ordinary points | Two home designations |

Each row is independent. Choose its designations first and take
whole units greedily thereafter. Omit link-attached fillers,
the bridge leaf and blocks used for blocker paths. Each remaining
pool has $\Omega_k(n_0)$ choices even with a specified leaf type.
There are no prescribed conflicts among candidate labels in a row.
At most $O_k(h^2)$ earlier labels forbid $O_k(h^5)=o(n_0)$
candidates by added edges. Choosing the second row disjoint costs
only boundedly many further units per pool. Thus $K\cap V$ and
$T\cap(Y\cup K)$ are empty. The two upper ranks meet each of $K,T$
by the unit losses, using the no-blocker conclusion for Hybrid bulk
nears. Every triple uses one of $u,w,t$. Among pairs avoiding these
sites only $yv$ and $xz$ remain. The former uses $L_*$ and the latter
survives all $c-1$ erasures by the contact count. Erasures preserve
triangle legality. This proves the exact robustness formula. It makes
no assertion that arbitrary anchor additions preserve these rows.

**Full repair.** Choose an independent row $R$ with one unit per
old class, ordinary in the bulk and without link-attached fillers.
In the home path class take a type-zero leaf unit. Its $w$ leaves
are exactly $R\cap B$ and touch only the first anchor. Erase those
incidences. An affected top or near contains a leaf of that unit.
Elsewhere that leaf is a listed outsider, so the trace must be
dominated by the home path class. At most one leaf unit is missed,
leaving many of each type after the change. This proves the edited
individual top and joint near tests afresh.

Use $Y=V=R$, $T=\varnothing$ and $U=W=K'$ with three further units
per old class, independent and disjoint from $R$. The same greedy
count applies. All adjacent rows are disjoint and $K'$ meets all
three ranks, including bulk lower traces with blockers. Every mask
using $u$ or $w$ passes. The remaining pairs are $xz,xt,zt,yv$,
covered by an anchor or $R$. The remaining triple is $xzt$, covered
by the edited joint test. There is no remaining four-set. This gives
$N+1$ with $J$ induced. Each lost union label costs at least one
erasure and these $w$ erasures lose exactly $w$ labels. With §2 this
proves both optima, allowing arbitrary additions and transfers in
the lower bound. It also witnesses feasibility with all rows free.

## 4. Positive comparisons and [Batches](../12-synthesis/Batches.md)

**Whole sides.** For disjoint leaf paths $p_i,r_i,a_i$ add $z_i$
with neighbourhood $\{p_i\}\cup(N(a_i)-\{r_i\})$ among old vertices
and copy exactly the $a_i a_j$ edges among new ones. Old neighbourhoods
are independent and those for adjacent new vertices are disjoint by
triangle-freeness, path disjointness and leaf degrees. New triangles
entirely among copies are also impossible. Replace selected $z_i$
by $p_i$ and simultaneously replace any corresponding selected $r_i$
by $a_i$. These inserted vertices were absent, the sole leaf neighbours
are gone, all other neighbours of inserted $a_i$ were excluded by
$z_i$, and the inserted $a_i$ are independent by the copied edges.
The size is unchanged and containment gives equality of ranks.
The constructed $p$ is a leaf in the base prescription. The common
problem alone does not give that condition. Independently, $K'$ above
hits every whole-side independent $C$-set since the boundary matching
leaves an exterior trace of size at least $m$. Thus a single new vertex
with that neighbourhood always works here. For the joint copy argument
and live debt see [Counts §4](Counts.md).

In [08 §§4–5](https://github.com/Drefetr/open-math-agents/blob/dd0059c3ada9317763f59f975de792e24661c448/RamseyRelative/Parallel/08-batch/README.md)
the $L$ new independent vertices of Batches §3 use nonadjacent
neutral pairs $M_\ell$. With one neutral shore represented, each
selected new vertex costs a distinct absent unreserved index in
08 equation (3), disjoint from the link payments. With both or
neither represented the total is at most
$64d+s+2+5d+L\le75d+s+L=C$ for its $d\ge2$.
Thus the unrestricted gain is $L$. The menu optimum for replacing
blocks has different hypotheses.

**Exact reduction after deleting $xv$.** Restore original anchors.
For $Y=T=\varnothing$ the additional triangle tests are independence
of $U,V,W$ and $V\cap(X'\cup U\cup W)=\varnothing$. Add $xv$ to
the pair list of §2 and $xvt$ to the triples. The four-set remains
unique and the matching $xy,zv,wt$ precludes larger sets.
The resulting rank tests reduce exactly to the following.

| Rank | Necessary witnesses | Remaining condition |
|---|---|---|
| Top | $yu,yv,yw$ | $U,V,W$ each hit all tops |
| Near | $xvt,yuw$ | $X\cup V$ and $U\cup W$ each hit all nears |
| Lower | $xzuw$ | $U\cup W$ hits all lower traces missing $X\cup X'$ |

For sufficiency every pair has an anchor or a top transversal since
$y,t$ are adjacent. The other triples $xzu,xzw,xzt$ use the two
anchors, and $xuw,zuw$ use $U\cup W$. Adding $xu$ requires
$X\cap U=\varnothing$, removes $xu,xzu,xuw,xzuw$ from these lists
and leaves all necessary upper witnesses. Drop the lower test.
There is no site triangle as $x$ previously saw only $y$ and $yu$
is absent. The triple $xzt$ remains. If $D,D'$ are disjoint and the
missing pairs $X\cup D,X'\cup D'$ meet the nears, the assignment
$V=D,U=D',W=X'$ satisfies the two-edit test by retained-edge
disjointness. For deletion alone its additional requirement is exactly
that $D'$ meet all lower traces outside the two anchors.

On both families take two units per old class in $V$ and three further
ones in $U=W=K$. In the home path class use the type attached to $x$
in $V$ and to $z$ in $K$, and elsewhere use the same unrestricted
pools as in §3. These two disjoint independent rows have all required
hits, $V$ misses $X'$ and $K$ misses $X$. Thus either edit prescription
works. Zero edits fail by §2. To reach site independence three, deletion
alone preserves $xzuw$, and each original nonedge has a common site
neighbour, so addition alone makes a triangle. This proves the sharp
counts one and two when each labelled edge toggle costs one.

**Nonleaf variant.** After sampling, join $p$ to all ordinary points
of $X_+$ by bare edges. These form an independent set missing the
root. No new triangle appears, no old marking changes and the cap
can only decrease, with equality still witnessed by a top and the
root. All exterior and anchor arguments are unchanged. The boundary
matching persists, as do the whole-side and live comparisons without
using the leaf lemma. Thus the unbounded loss also holds with
$\deg(p)=\Theta(n)$.

## 5. Source record, independent checks and reproduction

The refreshed fork [Drefetr/open-math-agents](https://github.com/Drefetr/open-math-agents)
at `research/rr-12-synthesis` was
[`c2abbfcc9dec9371162213c0e5f47e5d15284953`](https://github.com/Drefetr/open-math-agents/commit/c2abbfcc9dec9371162213c0e5f47e5d15284953).
Comparison with the reference was identical, zero ahead and behind,
zero changed files. Direct Git transport failed certificate validation.
I used a separate sparse checkout of connector-fetched blobs verified
with `git hash-object`. The remote `research/rr-22-referee` did not
exist at inspection and was created at that exact synthesis commit.
The contribution is confined to `RamseyRelative/Parallel/22-referee/`.

I read the synthesis in that snapshot and used the following separate
snapshots for the predecessors. [Sources.json](../12-synthesis/Sources.json)
pins all 48 agent blobs. The older base for the disposable replay
was `abf2f98c4966e44b27619648dad3607abbbc4330`.

| Pinned report | Dependence checked |
|---|---|
| [02 Two §§2–7](https://github.com/Drefetr/open-math-agents/blob/f49dc0e4b2eeabeb8659fb96eb4e11c87e9f1237/RamseyRelative/Parallel/02-resilient/Two.md) | Refund count and quotient. Its two-release cycle and three-path argument do not imply the new arbitrary-$k$ device. |
| [03 README](https://github.com/Drefetr/open-math-agents/blob/69264e76f81e0ce51ddb8a8604ac2be58bed93cb/RamseyRelative/Parallel/03-frontier/README.md) | Connected support and blocked lower completion. Hybrid needs two separate active tops and movable-anchor exclusion. |
| [10 README](https://github.com/Drefetr/open-math-agents/blob/d8d38a180ba66ceec495bfb402b9f3c55756da1d/RamseyRelative/Parallel/10-audit/README.md) and [OneContact](https://github.com/Drefetr/open-math-agents/blob/d8d38a180ba66ceec495bfb402b9f3c55756da1d/RamseyRelative/Parallel/10-audit/OneContact.md) | Protected path slots, sampling, senders and original pools in the lift. |
| [08 README](https://github.com/Drefetr/open-math-agents/blob/dd0059c3ada9317763f59f975de792e24661c448/RamseyRelative/Parallel/08-batch/README.md) | Separate neutral construction in Batches §3. |

**Independent finite evidence.** [audit.py](audit.py) has all inputs
inline and imports no project code. [Checks.txt](Checks.txt) is its
actual output. The most vulnerable part is summing rival costs when
a receiving copy already has local pressure. The check uses an
induced grid on the charge strips at the real modulus 1009, recording
three varying coordinates and suppressing 1007 shared zero summands.
The main sum is $x+y$, rivals $x+z,y+z$. Both possible rival step
increments occur. In each strip graph remove forbidden endpoints,
construct a matching and exhibit an independent set of size equal
to the number of remaining vertices minus the matching size. The
two certificates verify the exact optimum directly, without cyclic
dynamic programming or a solver.

* There are 1,408 strip checks, covering all 11 independent local
  packet masks, four trigger states, eight incoming masks, two
  offsets and both the original and shortened contact rules.
* For three rivals and three nonreserved copies there are 343
  nonempty-list systems, 247 admitting injections. Testing all
  $11^3$ local mask tuples on those, in both versions with a
  separate trigger copy, gives 657,514 comparisons. The negative
  control with lists $\{0\},\{0\},\{1\}$ loses just two holes for
  three rivals on these strips. The first two intervals are nested on one line,
  so one hole can pay both. This illustrates the need for disjointness in the proof. Home
  contacts of the rivals are omitted, so it is no counterexample
  to the device.
* The shortened slot test enumerates alternative counts per cell
  for $k=1,2,3$, paying both row and column conflicts and subtracting
  duplicated same-cell pairs. At fixed vacancy count the worst case
  vacates the heaviest rows. It also checks all spoiled-cell sets
  of the allowed size through $k=4$ and the trigger disabling rule.
  The site test checks 1,055 rank and mask combinations for the
  fixed upper and full repair rows.

**Replay and Lean.** Python 3.12.16 with assertions enabled reproduced
[Controls.txt](Controls.txt) and the 21-script [Replay.txt](Replay.txt)
byte for byte, including the 104-test verification. All 48 pinned
agent blobs passed `stage.py --verify-only`. The connector overlay
included the base files needed for these runs. I also reran 11 and
S separately with pinned Lean 4.34.1 WASM. Both logs matched exactly.
[Lean.txt](Lean.txt) includes the expected two binder errors in
the isolated negative control, the patched Capacity build and
the staged Candidates import change from Std to Init. The four
Budget declarations report only `propext`, `Classical.choice` and
`Quot.sound`. The flip implication is used after fixing independent
anchor rows. No native 4.33.1 build or Lean proof of the probabilistic
families, repairs or new strengthenings is claimed.

From a checkout of this branch with the pinned objects fetched, use
the following commands. The normal Git staging command below obtains
the entire older base. Keep S itself in the synthesis checkout.
For the last commands use the verified compiler assets described in
[11's reproduction notes](https://github.com/Drefetr/open-math-agents/blob/ec9b64e9a31d416ab6b52807d5f125047a6f5e44/RamseyRelative/Parallel/11-lean/README.md).

~~~sh
set -eu
S="$PWD/RamseyRelative/Parallel/12-synthesis"
R="$PWD/RamseyRelative/Parallel/22-referee"
tmp=$(mktemp -d)
python3 -B "$R/audit.py" > "$tmp/checks"
diff -u "$R/Checks.txt" "$tmp/checks"
(
  cd "$S"
  for a in device hybrid batches; do
    echo "python3 -B $a.py"
    python3 -B "$a.py"
  done
) > "$tmp/controls"
diff -u "$R/Controls.txt" "$tmp/controls"
git fetch origin 'refs/heads/research/rr-*:refs/remotes/origin/research/rr-*'
python3 -B "$S/stage.py" "$tmp/overlay"
rr="$tmp/overlay/RamseyRelative"
python3 -B "$S/replay.py" "$rr" > "$tmp/python"
diff -u "$R/Replay.txt" "$tmp/python"
bash "$rr/Parallel/11-lean/replay.sh" wasm34 "$W34" > "$tmp/lean11"
diff -u "$rr/Parallel/11-lean/Checks.txt" "$tmp/lean11"
bash "$S/lean-check.sh" "$rr" wasm34 "$W34" > "$tmp/lean"
diff -u "$R/Lean.txt" "$tmp/lean"
~~~

**Outstanding implication.** These witnesses rule out every fixed
anchor-loss budget for the nine specified edges. They admit free
rows and full debt recovery. The proof gives no universal repair
with unrestricted rows under just the four outside hypotheses,
no obstruction to arbitrary order-$N+1$ comparison, and no general
order-$N+d$ theorem for all walks.
