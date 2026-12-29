# Exact prices at t and a repeated-anchor obstruction

**Restricting the contacts of $t$ to the actual row $E$ can have arbitrarily large cost.** For every positive integer $k$ there is a finite K₄-free host, all labels terminal, with the alternating root, one good signing, and both exteriors connected. Off each shore on each sign there is a bipartite top transversal and no independent one. After deleting $xv$ and fixing the original ordered anchors, **on each of the eight orders**
$$
  \min |T|=1,\qquad \min_{T\subseteq E}|T|=2k .
$$
The other four rows are free. Thus the same two minima hold after optimizing over the orders. [Amplify.md](Amplify.md) proves this using a checked seed, an eleven-vertex calculation and a paper construction with sparse triangle-free connections. The proof gives finite existence for each $k$. The explicit JSON below already separates one from two **on every order**.

Two other distinctions occur on genuine hosts.

* On [eight](inputs/eight.json) the minimum bipartite outside support has size two. On **all eight orders**, repeated-anchor class 7 needs support size **three**. Fixing even the unique minimum support would reject every order.
* On [pack](inputs/pack.json), repeating the row of link 2 on sign 0 is **impossible for every outside support and colouring**. Free class 7 and all eight other independence-three types succeed on the same exterior. The other seven repeated-anchor orders succeed. Reversing the failing order instead forces nonempty $T$ for the deletion.

**First open implication.** If some order of a signing has a five-row repair, must some order have one with $|T|\le1$ when $T$ can use any exterior label? The new lower bounds beyond one use $T\subseteq E$. Neither an obstruction to all five rows nor failure of all eight repeated-anchor orders is proved. The examples concern one signing each. They make no assertion over every signing, every live route or a critical remainder. There is no saturation or criticality assumption, new Lean result, or change to a numerical endpoint.

## 1. Setting and exact tests

Use [Split](../../Alternating/Split.md), [Seven §1](../../Private/Seven.md) and the [synthesis](../24-synthesis/README.md). Mark edges in triangles in the entire ambient graph before restricting to $F$ of size $N$. A safe set contains neither a bare edge nor a triangle. Require safe cap $C\ge4$, K₄-freeness, and one signing of precisely the surviving marked edges splitting every terminal triangle. Retain the bare edges and one sign to get $H$. Its independent sets are safe. The root has just one bare terminal neighbour $p$ and four further neighbours forming the alternating square. Remove those six labels to get $P$ and on this sign put $J=H[P]$. The root gives $\alpha(J)\le C-1$. Use all independent sets of sizes $C-1,C-2,C-3$ as tops, nears and lowers in this $J$. No trace is transferred between signs.

The shores have rows $A,A'$ and $D,D'$, indexed with matching $AD',A'D$. The old link rows hit every top and each shore union hits every near by the safe insertions with the root. Nears missing $A\cup D$ or $A'\cup D'$ hit $E=N_H(p)\cap P$ by adding the two links and $p$ otherwise. All these claims are checked from the input. The outside domain for the first shore is $Z=P-(A\cup A')$. Keys are sign/shore/order, using the shore of the smallest link first, then increasing and decreasing label order for $x,z$. The same convention puts the first link at the two repeated sites.

Use independent exterior rows disjoint along site edges in a triangle-free site graph. These are exactly the conditions excluding new triangles. With independent site part $I$, the maximum possible size is
$$
 |I|+\alpha\big(J[P-\bigcup_{i\in I}R_i]\big).
$$
Thus for independence at most four on the sites, the tests are exactly hits on tops for pairs, nears for triples and lowers for four-sets. The other masks are automatic. Every success gives a triangle-free graph on $N+1$ vertices with $J$ induced, using only output independence. No edited row inherits a hit.

The direct graph in order $xyzuvwt$ has edges $xy,yz,xv,zv,yt,uv,vw,wt,tu$. Delete only $xv$ and use $(A,Y,A',U,V,W,T)$. In particular $xvt$ is independent and $V$ must avoid $A'$ since $zv$ remains. Repeated class 7 uses sites $1,2,3,u,v,r_0,s_0$ with all edges from $123$ to $uv$ and $1r_0,2s_0,r_0s_0$. Use $(A,A,A',Y,V,R,S_0)$. Both $Y,V$ are free independent subsets of $Z$, jointly hitting tops by the pair $uv$. They may duplicate an isolate. Both $R,S_0$ are off $A$ and are independent and disjoint from one another. In particular each must hit every near missed by $Y\cup V$ by the triples $uvr_0,uvs_0$. The search uses **all** independent masks.

## 2. The 920-label host and the exact two contacts

[construct.py](construct.py) gives the construction from the 60-label seed of 14. [eight.json](inputs/eight.json) specifies the final graph directly. The root is 0 and $p=1$. Write $i=0,1,2,3$ for link $2+i$, with mate $i^*=i\mathbin{\mathrm{xor}}1$. Its signed exterior row is $L_i^s$. Put
$$
 c_i=60+11i,\quad G_i=[c_i,c_i+10],\quad B_i=\{c_i+2,c_i+5\}.
$$
Intervals are inclusive. On either sign $E$ is the disjoint union of the four $B_i$, all bare contacts. For the order with $z$ at $i$ and $x$ at $i^*$, **a prescribed $T\subseteq E$ is feasible exactly when it contains $B_i$**.

| Link at $z$ | Required pair in $E$ | A working unrestricted singleton |
|---|---|---|
| 2 | 62, 65 | 149 |
| 3 | 73, 76 | 248 |
| 4 | 84, 87 | 347 |
| 5 | 95, 98 | 446 |

### Lower bound

Here are the finite premises checked by [check.py](check.py) on each sign $s$. Write $A=L_{i^*}^s$, $A'=L_i^s$. Define
$$
 F_i=(L_i^0\cap L_i^1)-G_i,\qquad M_b=L_i^b-L_i^{1-b},\qquad
 D_b=[104+10i+5b,108+10i+5b].
$$
The other sign only supplies labels. For each $b=0,1$ and each of the eleven independent four-sets $S$ in $J[G_i]$ the set
$$
 F_i\cup M_b\cup D_{1-b}\cup S
$$
is an actual near in the current deck. These 22 nears miss $A$, both labels 144 and 145, and $E-B_i$. All of $D_{1-s}$ is joined to $D_s\cup M_{1-s}$ in $J$. Also $A'\cap G_i=\{c_i\}$.

Given any independent $V$ off $A'$, the first three parts can avoid $V$. Take $b=s$ if $V$ misses $D_{1-s}$. Otherwise take $b=1-s$, using the complete join. For the fourth part use local labels 0 through 10 on $G_i$. There are 76 independent subsets avoiding 0. For each of these there is a disjoint four-set in **each** of the two lists below, in integer bitmask notation.

| Additional point to avoid | Four-set masks |
|---|---|
| 2 | 337, 354, 432, 1545 |
| 5 | 337, 1038, 1545, 1668 |

The checker directly enumerates the 1,024 subsets off 0 and checks the table in every actual gadget. Consequently if $T$ takes at most one member of $B_i$ and no points outside $E$, some near misses $A\cup V\cup T$. This violates $xvt$ regardless of $Y,U,W$. In particular even unrestricted $T$ cannot be empty.

### Attainment and other tests

Write $Q_j(c;i)=\{146+99a+11c+j:0\le a<4,\ a\ne i\}$ and $Q_j=\{146+99a+j:0\le a<4\}$. For both solutions use $Y=\varnothing$, $U=W=Q_0\cup Q_1\cup Q_2$.

* Use $V=Q_3(0;i)$ and $T=\{149+99i\}$.
* Use $V=Q_3(i\bmod2;i)\cup\{c_i+3,c_i+6\}$ and $T=B_i$. With exactly the same other rows $T=E$ is legal, so every intermediate superset works by monotonicity.

The actual masks of each formula are replayed separately from the generated witnesses. On each sign the seven rows $Q_0,\ldots,Q_6$ in order work on the free direct graph and each of the nine catalogue representatives. The row $U$ hits all three ranks, and a perfect matching on the old six boundary labels limits their contribution to three. Thus adding a vertex with neighbourhood $U$ extends the unchanged whole side. This is also checked by a separate test of an independent transversal of **all** old independent $C$-sets.

### Why outside support three is sharp on every order

The edge 144–145 hits all tops and lies outside both shores. On each shore there are tops projecting separately to its two singleton endpoints, forcing both into every support. This proves the outside assertions and uniqueness at size two. If link $i$ is repeated, each of $R,S_0$ must avoid $L_i^s$ and hit all nears missing the support. The 22 nears above avoid 144 and 145. The same argument with $V$ replaced by $R$ and no extra contact makes this impossible. This lower bound holds for **any** colouring of the minimum support.

For size three repeat $L_i^s$ and put its mate third. The checked remaining rows are
$$
 Y=\{144,106+10i\},\quad V=\{145\},\quad
 R=Q_0(0;i)\cup\{110+10i\},\quad
 S_0=Q_1(0;i)\cup\{111+10i\}.
$$
Thus passing from the outside problem to packing can require enlarging the support even on the best order.

### An elementary infinite extension

The suffix from 146 has 72 independent classes of identical neighbours and no ambient marked edges. Their quotient has independence 18, certified below. Add $q\ge0$ false twins to **each** class, retaining the complete joins. No new triangle occurs. Every safe set uses at most 18 classes, giving cap $221+18q$ at order $920+72q$. All seed tops use 198 suffix vertices, so use exactly 18 classes and lift by all new labels in them. The root attains the cap. For the singleton outside projections, the used classes are all contacts of that shore, so the same two singleton projections remain. Every new top restricts to an old top since at most $18q$ points can be new.

Each of the 22 nears at $i$ uses exactly the suffix of $L_i^s$, the two nine-class pools of that link. Hence they lift with all added labels there forbidden to $V$ (or to the packing row off the repeated link). Both lower bounds persist. All successful assignments carry over by keeping the old contacts and enlarging the fixed anchors as prescribed. Deleting the added labels loses at most $18q$ from an independent set. Connectivity persists. This extension keeps the restricted minimum two. [Amplify.md](Amplify.md) instead makes it unbounded.

## 3. A genuine failure with all outside colourings quantified

[pack.json](inputs/pack.json) modifies the connected pair seed of 21. [controls.py](controls.py) gives the exact edge and sign changes. The main change makes 11 compatible with both of the old obstruction nears in sign 0. Extra edges are needed to bring the ambient cap back to 50. All markings and the full cap were recomputed. Use sign 0, order `0/0/0`, repeating the row $A$ of label 2 with label 3 at the third site. Put
$$
\begin{aligned}
 A&=\{6,7,8,9,26,27,28,29,30,32,34,41\}\cup[60,86],\\
 h&=11,\qquad L=[87,94]\cup\{158\},\quad M=[95,102]\cup\{157\}.
\end{aligned}
$$
Both $A\cup\{h\}\cup L$ and $A\cup\{h\}\cup M$ are tops and meet $A'$ exactly in $h$. Every edge across $L,M$ belongs to $J$. Thus a row off $A$ meeting both tops has to contain $h$. The outside pair 157–158 hits all tops on both signs and is off every shore. No independent outside hit exists here by these two tops, or elsewhere by singleton projections.

Since $Y,V$ lie off $A\cup A'$, neither can hit both displayed tops. The independent pair $uv$ forces the two rows to hit different tops. By the four independent pairs between $u,v$ and $r_0,s_0$, each of $R,S_0$ must now hit both. Both must contain $h$, contradicting $r_0s_0$. This proof allows all supports, flips and duplicated isolates. In contrast the free graph in precisely this class succeeds. Removing $h$ from the two tops gives nears, so on the **reverse** order `0/0/1`, $xvt$ forces nonempty $T$ even for free $Y$. The witness for `E1` uses $T=\{60\}$. The two obstructions concern different orders.

### Exact costs of relaxing just one anchor row

Keep both copies of $A$ and allow the third row $B$ to change arbitrarily. Its minimum symmetric difference from $A'$ is **three**. Retaining $h$ keeps $Y,V$ off $h$ and gives the same contradiction. After dropping $h$, $B$ must hit at least one of the two tops, since otherwise pairs $3r_0,3s_0$ force $h$ twice. This requires an addition from $L\cup M$. Triple $123$ also obliges $B$ to meet both nears
$$
 \{11\}\cup[35,40]\cup[47,59]\cup[130,156]\cup\{e\},\quad e=157,158.
$$
They avoid $A$, meet $A'$ only in 11, and their common part misses $L\cup M$. Thus at least two additions are needed. Equality uses
$$
 B=(A'-\{11\})\cup\{7,35\},\quad (Y,V,R,S_0)=(\{11,157\},\{11\},\{158\},\{38,87\}).
$$
This actually duplicates an isolate.

Changing one repeated copy instead costs **one**. For every $w\in A$, use $A-\{w\},A,A'$ first. For $w=6$ take the last four rows $\{158\},\{157\},\{6\},\{11,35\}$. Otherwise take $\{158\},\{38,157\},\{w,157\},\{11\}$. The latter works even when both copies lose $w$. Removing 6 from both fails on pair $12$ since adjoining 6 to the near with $e=157$ gives a top meeting $A$ only in 6. All 39 single and 38 double positive assignments are checked on the full lists.

### Persistence at larger orders

For any $q\ge0$ add $q$ false twins of 157 and $q$ of 158, keeping the two classes completely joined. All original edges at these two vertices are bare. The operation creates no triangles. At most $q$ new labels lie in a safe set or in a side-independent set. Each old top contains 157 or 158 and can add all new labels of that type. With the root this attains cap $50+q$ at order $160+2q$. The extended $L,M$ remain complete to each other, and the other outside singleton projections become opposite complete classes. Every new top contains an old top. Thus the outside assertions, the repeated failure, the reverse-order obstruction and all successful tests persist with both exteriors connected.

## 4. Smaller contact example and finite domain

[two.json](inputs/two.json) removes the old edge 1–60 of the pair seed and adds eleven labels, including a bridge 159–162. Now $p$ has just **two** bare exterior contacts, $E=\{163,166\}$. Both are necessary if $T\subseteq E$ on order `0/0/1`. On that order the unrestricted singleton witness has $(Y,U,V,W,T)=(\{157,160,165\},\{6,51\},\{11,53,157\},\{6,28\},\{7\})$. The reversed order already succeeds with $Y=T=\varnothing$. This smaller example illustrates the distinction between one order and a signing-wide optimum.

All three new hosts have both exteriors connected and all labels terminal. Each indicated cap is attained by a top plus the root. The tested domain is exactly the following eight inputs, with **one** signing each. The table gives successes out of eight ordered tests. For these data `empty` and `zero` happen to agree, as do `E` and `five`. The columns are independent decisions.

| Input | $N$ | $C$ | Outside premises | $Y=T=\varnothing$ | $T=\varnothing$ | $T$ size ≤1 | $T\subseteq E$, at most one | $T\subseteq E$ | Five free | Repeat |
|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|
| edge | 62 | 23 | yes | 8 | 8 | 8 | 8 | 8 | 8 | 8 |
| cycle5 | 85 | 28 | fails all four bipartite tests | 8 | 8 | 8 | 8 | 8 | 8 | 0 |
| overlap | 73 | 23 | yes | 8 | 8 | 8 | 8 | 8 | 8 | 8 |
| pair | 160 | 50 | yes | 7 | 7 | 8 | 8 | 8 | 8 | 8 |
| pair2 | 164 | 52 | yes | 7 | 7 | 8 | 8 | 8 | 8 | 8 |
| eight | 920 | 221 | yes | 0 | 0 | 8 | 0 | 8 | 8 | 8 |
| pack | 160 | 50 | yes | 7 | 7 | 8 | 8 | 8 | 8 | 7 |
| two | 171 | 54 | yes | 7 | 7 | 8 | 7 | 8 | 8 | 8 |

All eight hosts pass free direct, each of the nine free types, and unchanged whole-side extension on both signs. There are 720 decisions in this version, 642 positive, 78 negative, zero unknown, including two extra bound-two tests per order for eight and two. Among the 56 eligible orders all have an unrestricted singleton or empty solution. No unsampled-host classification is intended.

[Controls.txt](Controls.txt) includes regeneration of the five earlier proof files, their original verifier and an exact transcript match to [Cross.txt](../24-synthesis/Cross.txt) replaying [CrossProofs.json](../24-synthesis/CrossProofs.json). This covers the 32 accepted fixed-colouring positives and the two ordered empty failures on pair and pair2 at `0/0/1`. The 60-label base in that separate cross-check is only a construction input and ineligible control. [Replay.txt](Replay.txt) gives the new hosts, all ranks, mixed counts, exact witnesses checked by formula and corruption results. [Amplify.txt](Amplify.txt) is the separate eleven-label enumeration.

## 5. Proof format and independent replay

Standard-library Python 3.10+, tested with CPython 3.12.16. The three new inputs are self-contained. They use 21's fields `n,cap,root,terminal,edges,sign`, with zero-based original labels, unordered edge pairs and triples of two labels and a sign bit. Integer masks use bit $v$ for label $v$. Use arbitrary-precision integers.

[host.py](host.py), [search.py](search.py) and [verify.py](verify.py) extend the [pinned 21 programs](https://github.com/Drefetr/open-math-agents/tree/50414e359ec3c5f801335f228e443a14757b42da/RamseyRelative/Parallel/21-search). The common host validator marks using full ambient common neighbourhoods. An edge in such a neighbourhood detects a K₄. It checks sign coverage and all surviving triangles, the root, both sides and the old rank bounds. To exclude safe sets of size $C+1$, including a vertex makes the two remaining labels in each incident triangle a forbidden pair. Exclusion just removes the vertex. Bare edges are initial conflicts. A disjoint matching of conflicts costs one omitted point per pair. This binary recursion is exhaustive. The earlier controls include a triangle marked only through an omitted label.

[proofs](proofs/) uses `{"format":"rr33-v1","bound":null,"tests":{...}}` or a nonnegative integer bound. The verifier rebuilds all required keys. Direct, whole and the nine types use sign/mode. Outside `ind,bip` use sign/shore/mode. Ordered tests use sign/shore/order/mode. In transcript order the modes are

| Key | Constraint |
|---|---|
| `empty` | $Y=T=\varnothing$ |
| `zero` | $T=\varnothing$, $Y$ free |
| `one` | $T$ size at most one |
| `E1` | $T\subseteq E$ of size at most one |
| `E` | $T\subseteq E$ of any size |
| `five` | All five free |
| `repeat` | Class 7, three prescribed rows, other four completely free |
| `price,priceE` | Optional bound on $T$ in $P,E$ respectively |

A positive `rows` array follows §1, with numeric order 0–6 for the nine types. The generator branches on a legal membership in an unmet requirement. A preliminary search using just $xvt$ can prove impossibility. A positive or inconclusive preliminary result always proceeds to the full test. A filled budget makes all further memberships at $t$ unavailable. A positive certificate must satisfy the bound, row domains, fixed rows, triangle conditions and every trace. For a negative `no` tree the verifier checks both children of each `[row,label,include,exclude]` split. Each leaf `[siteMask,traceMask]` must specify a genuine independent mask and trace of the required rank, with no existing hit or legal further hit under the branch decisions and price. Following any supposed solution reaches a contradiction. For outside or whole tests there is just one demand selecting all rows at the corresponding rank. An `unknown` result is `?` and cannot pass the recorded suites. A cutoff, interruption, invalid input or failed accelerator check supplies no negative conclusion.

The verifier imports no search decisions. It uses a separate trace enumerator, generates the nine graph orbits by extension and permutation, regenerates independent masks by combinations, and checks hits by direct intersection. No solver verdict is accepted. The full suite also rejects omission of a whole ordered block, an overflowing $T$, a singleton outside $E$, a missed trace and a premature negative leaf. The controls explicitly distinguish an unknown.

### Verifying the large input

The 920-label case uses [grouped.py](grouped.py) in the validator and verifier and [group_search.py](group_search.py) for the generator's independent ranks. Both check the twin and join properties on the supplied graph. The former uses a fixed partition and binary support enumeration with a greedy clique bound. The latter groups equal rows, enumerates maximal independent supports by pivoting on the complement and takes their large subsets. The accelerator is specific to this class structure at order 920 and ranks at least 218. A failed premise stops the run.

* All ambient triangles are in the 146-label prefix. The remaining 774 labels are in 72 independent classes of size ten or eleven with complete or empty joins. Each class is joined to its link, and each link receives exactly two pools of nine classes. The first four pools start at $146+99i$ and the last four at $542,636,731,825$.
* The class graph has no independent 19-set. It has six independent 18-sets and 891 independent 17-sets. With at most sixteen classes even the full prefix bound 40 gives at most $216$. For seventeen, fix that support, omit all its prefix neighbours and allow the entire supported suffix. The remaining prefix is checked to fall short of rank 218 in every case.
* For each size-18 support, enumerate the compatible prefix sets by size. Combine each with every suffix subset of the required residual size meeting every supported class, equivalently enumerate omissions. Empty and partial classes are handled by the actual domain. Prefix upper bounds and all pruning tests use the appropriate conflicts, including ambient triangles for the safe cap. Thus the process regenerates complete labelled ranks even when all but one point of a class are selected.

### Commands and provenance

Work was isolated at refreshed source `research/rr-24-synthesis`, commit `11e151991283a453d6fa95bc38288f297f328b7a`, identical to the supplied reference. The target `research/rr-33-search` was absent. Earlier inputs were read separately and checked against [Sources.json](../24-synthesis/Sources.json). The other reports used were [15](https://github.com/Drefetr/open-math-agents/tree/6ffb64189c5b13884111468b3f4497d4f8a77c31/RamseyRelative/Parallel/15-three), [16](https://github.com/Drefetr/open-math-agents/tree/e1f3fba8e3c91aa84a618134f9ce1eb226429aa3/RamseyRelative/Parallel/16-edge) and [17](https://github.com/Drefetr/open-math-agents/tree/e018e9ce30eaae382636da1aa6ee270a8fc7ea22/RamseyRelative/Parallel/17-topology).

From this directory the new decisions need no historical checkout. The scripts write temporary outputs outside the checkout. Some runs take several minutes, especially the uncompressed 171-label input.

~~~sh
set -eu
tmp=$(mktemp -d)
python3 -B check.py --only eight
python3 -B check.py > "$tmp/replay"
diff -u Replay.txt "$tmp/replay"
python3 -B amplify.py > "$tmp/local"
diff -u Amplify.txt "$tmp/local"
python3 -B search.py inputs/eight.json --bound 2 --nodes 20000 > "$tmp/cert"
cmp proofs/eight.json "$tmp/cert"
python3 -B verify.py inputs/eight.json "$tmp/cert"
sh reproduce.sh
~~~

For the earlier controls use the two pinned Git objects below, or pass an existing [stage.py](../24-synthesis/stage.py) overlay's `RamseyRelative/Parallel` directory directly. This second mode reproduces [Controls.txt](Controls.txt), then regenerates and compares the five new-format control certificates. The old files stay untouched.

~~~sh
set -eu
root=$(git rev-parse --show-toplevel)
tmp=$(mktemp -d)
a=6bd3994f5518cca5f34205db44e5f6a140adb749
b=50414e359ec3c5f801335f228e443a14757b42da
git -C "$root" fetch origin "$a" "$b"
git -C "$root" archive "$a" RamseyRelative/Parallel/14-fourrows/base.json > "$tmp/base.tar"
git -C "$root" archive "$b" RamseyRelative/Parallel/21-search > "$tmp/prior.tar"
tar -xf "$tmp/base.tar" -C "$tmp"
tar -xf "$tmp/prior.tar" -C "$tmp"
sh reproduce.sh "$tmp/RamseyRelative/Parallel"
~~~

`--nodes 0` removes the search node limit. The short preliminary tree has its own ceiling of 10,000 nodes and cannot reject by timeout. The optional `--bound k` recomputes both price tests at $k$. Use an attaining witness and the refutation below it to claim a minimum.
