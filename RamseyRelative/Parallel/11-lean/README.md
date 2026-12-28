# Direct capacity obstruction

For one exterior $J$ and **the current anchors** $X,X'$, set
$Z=P\setminus(X\cup X')$ and $m=C-3$. Every direct extension produces a
bipartite set $L\subseteq Z$ meeting every independent $(C-1)$-set in
$J[P]$, with
$$
                 |L|+1\le 2m.
$$
Consequently a lower bound $2m$ for all such supports excludes **every**
choice of the remaining five rows. This includes edited anchors when the
lower bound holds on their new outside region.

The Lean proofs are in `Erdos151.RamseyRelative.Direct`. The main entry
points are [no_extension and witness_obstruction](Obstruction.lean).
[Checks.txt](Checks.txt) gives precise signatures and axiom reports.
[Std.txt](Std.txt) records the second build.

## Scope and interfaces

The refreshed head of `research/ramsey-relative-recurrence` was
`abf2f98c4966e44b27619648dad3607abbbc4330`. GitHub compared it to the
reference as identical, zero changed files. Work used a separate partial
checkout on `research/rr-11-lean` via the GitHub connector after Git
transport failed TLS verification. All additions are local to
`RamseyRelative/Parallel/11-lean/`. No endpoint imports them.

The setting is [Split](../../Alternating/Split.md),
[Seven §1](../../Private/Seven.md) and the
[component obstruction](../../Components/README.md). Fix one sign and
one shore at a time. In the intended application $C\ge4$, $J$ is the
triangle-free exterior on the $N-6$ common labels $P$, and its independence
number is at most $C-1$. The proof only needs the following data.

* [FiniteCount](FiniteCount.lean) takes a finite ambient type with a
  duplicate-free exhaustive list `d : Enumeration α`. Predicates represent
  subsets. Summing their zero-one indicators gives `d.card`.
  `Enumeration.counts` proves fresh insertion, `mono` proves monotonicity,
  `union_le` proves subadditivity even with overlap and `card_sum` counts
  both parts of a disjoint sum. No cardinality rule is postulated.
* [SevenSites](SevenSites.lean) defines `graph J R` on the disjoint sum of
  the seven sites and the ambient type, restricted to `region P`. Its site
  edges are $xy,yz,xv,zv,yt,uv,vw,wt,tu$. The exterior adjacency is
  definitionally $J$ and the incidences are the predicates $R(s)$.
  `Extension d J P C X X'` asks for some $R$ with $R(x)=X$, $R(z)=X'$,
  all rows in $P$, no triangle on the region and independence cap $C$
  there. It places no old incidence conditions on the other rows.
* `Fits` comprises row containment, `Legal` (independence and disjointness
  along edges) and `Occupation`. For **every** independent site set $S$
  and independent $I\subseteq P$ avoiding all its rows, the latter says
  $|S|+|I|\le C$. By `independent_iff` these are exactly the two parts
  of independent sets in the graph. The sum formula gives `cap_iff`.
  Under row containment, `triangle_iff` identifies graph triangle-freeness
  with exterior triangle-freeness and `Legal`. Thus for a triangle-free
  exterior this test is exact, even if old anchor hits have been lost.

No comparison of the two signs, ambient safety after rewiring, joint near
test, or absence of independent outside transversals is used. Neither the
existence of a bipartite support nor a separate exterior rank bound is
needed for the main implication. The degree-four site already forces
$C\ge4$ whenever a fit exists.

## Proof

1. The neighbours of each site $s$ are independent. Their rows are
   disjoint from $R(s)$, which itself is independent.
   `row_neighbours_independent` proves independence of this combined set
   in the graph. `row_degree` gives $|R(s)|+\deg(s)\le C$. In particular
   $N(y)=\{x,z,t\}$ and $N(v)=\{x,z,u,w\}$ give
   $|Y|\le C-3$ and $|V|\le C-4$.
2. The independent pair $y,v$ would extend a missed top to size $C+1$.
   Both rows avoid $X$ and $X'$. The partition $Y,V\setminus Y$ proves
   bipartiteness even if $Y,V$ overlap. Hence `rows_support` gives an
   actual support $Y\cup V$ and `support_bound` gives the strict size
   inequality. `no_fit` contradicts the predicate `Large`, which demands
   at least $2(C-3)$ points in every such support. `no_extension`
   transfers the contradiction to the graph.
3. For `witness_obstruction`, supply two families of actual independent
   $(C-1)$-sets in $P$. For each $q\in Q$ the first has a witness whose
   intersection with $Z$ is contained in $\{q\}$. For each $b\in B$ the
   second has one whose intersection with $Z$ is contained in
   $\{b\}\cup\mathrm{Excluded}(J,Q)$. Here an excluded point sees both
   ends of an odd walk on $Q$. First `force_points` puts $Q$ in any
   support. Then `odd_colours` and `blocked_points_avoided` rule out
   every excluded point. A second use of `force_points` puts $B$ in the
   same support. `large_of_witnesses` only needs
   $2(C-3)\le |Q\cup B|$. The two families need not be disjoint.
4. [LowerTrace](LowerTrace.lean) also closes the original
   `Components.lower_obstruction` argument. For $C=k+3$ this proof
   additionally assumes `Capped J d.card k Z`, pins on $Q$ and the second
   family on a whole set $L$ of size $2k$. The independent four-set
   $x,z,u,w$ forces $U\cup W$ to hit every independent $k$-set in $Z$.
   This union avoids $V$, contradicting the missed trace supplied by the
   repaired lemma. The degree proof above dispenses with this extra cap.
5. [Deletion](Deletion.lean) defines `Edit` as keeping both rows or
   deleting one existing incidence on either side. A deletion at a
   shared label leaves $Z$ unchanged. An exclusive deletion at $a$
   enlarges it by at most $a$. Thus `no_single_deletion` requires
   `Large` on $Z$ and separately on $Z\cup\{a\}$ for each exclusive
   label. The witnesses for different regions may differ.

## Residual question

This is a deterministic conditional proof. It constructs no signed host
and supplies no planted tops or probabilistic separation estimates.
Application to all four orientations requires checking the hypotheses
independently in the respective signs and outside regions. In particular
the old lower bound alone gives no bound on supports using a newly
released label. [Obstruction §7](../../Components/Obstruction.md)
describes a successful single release in its example. No unconditional
resilience claim or numerical endpoint follows here.

## What was checked

The original [Capacity](../../Components/Capacity.lean) fails in
`odd_colours` because induction fixes the starting vertex `a`.
At 31:2 Lean expects four names for `edge` and receives five. At 39:2
it expects nine for `step` and receives ten. [Capacity.patch](Capacity.patch)
removes exactly the redundant `a` in those two branches. The statement
and proof steps are unchanged. The negative control in [Checks.txt](Checks.txt)
uses a copy called `Original.lean`. Only the repaired module feeds the proofs.

| Build | Actual outcome |
| --- | --- |
| Native Lean 4.33.1, the version in the [root README](../../../README.md) | Unavailable here. `bash replay.sh native` exited 127 with `lean: command not found`. No installed Elan or Lake. The allowed GitHub connector could retrieve repository assets, but the pinned release archive was unavailable. |
| Lean 4.34.1 WASM, commit `5045d0056413266e57c625dcd7c365b10e377c52` | Exit 0, `PASS wasm34`. Ten separate modules, including a fresh import in [Audit](Audit.lean). This distribution ships Init. The staged Candidates changes only `import Std` to `import Init`. |
| Lean 4.33.0-pre WASM, commit `62b6a2291302d4bbeace37642a066b7510d0145c` | Exit 0, `PASS wasm33`. Unchanged Candidates with `import Std`. This browser build loads only exported declarations, so the replay concatenates the sources in dependency order, removing subsequent imports. Its private names have a `_private.Full.0.` prefix. |

These are Lean elaboration and kernel checks on the stated WASM builds.
There was no native 4.33.1 replay or independent external kernel run.
All 45 `#check` and `#print axioms` pairs in the audit are recorded.
On the separate-module run, three declarations use no axioms, seven use
only `propext`, one uses `propext` and `Quot.sound`, and 34 use
`propext`, `Classical.choice` and `Quot.sound`. No additional axioms
or solver verdicts enter the proof. Both transcripts include SHA-256
digests before and after staging and the upstream axiom reports.
No finite search or numerical cap estimates were used.

## Reproduction

Run from repository root with Bash, GNU patch and sha256sum. The native
path uses the project version, keeps `import Std` and builds separate
modules. [replay.sh](replay.sh) sets `LEAN_PATH` to a fresh temporary
directory, applies the patch there and runs `lean -o "$m.olean" "$m.lean"`
for each staged module. It removes the build directory on exit.

~~~sh
elan toolchain install leanprover/lean4:v4.33.1
bash RamseyRelative/Parallel/11-lean/replay.sh native
~~~

The two commands below reproduce the completed runs with local copies
of the pinned compiler assets. On Linux x86-64 the runs used Python
3.12.16, Node 24.24.0, Bubblewrap 0.12.0 and libseccomp.so.2.
[wasm.py](wasm.py) verifies the inputs and launches the compilers in
temporary mount namespaces with sockets disabled. [wasm33.cjs](wasm33.cjs)
provides the Node filesystem mounts and sets the JS worker pool to two
for the older compiler. The proof sources and runtime binaries are separate.

* `W34` is the checkout root of
  [seo-rii/wasm-llvm at dc55944](https://github.com/seo-rii/wasm-llvm/tree/dc5594411413b5a0c5886a2b43a9ecbfdbef0251).
  It needs `artifacts/lean-browser/` and
  `producer/lean-browser/scripts/run-lean.mjs`.
* `W33` is the checkout root of
  [live-codes/browser-lean at a8aed09](https://github.com/live-codes/browser-lean/tree/a8aed095534e67061e2626b94e8e69193099091d).
  It needs `public/lean-wasm/{lean.js,lean.wasm.gz,core-layer.json,core-lib/}`,
  `public/lean-mathlib/real-analysis-layer.json` and packs
  `artifacts-045.pack` through `artifacts-051.pack` in that last directory.
  Only Init and Std records are extracted.

~~~sh
script=RamseyRelative/Parallel/11-lean/replay.sh
bash "$script" wasm34 "$W34"
bash "$script" wasm33 "$W33"
~~~

The first uses `-j1 -o /src/$m.olean /src/$m.lean` on each module.
The second uses `--threads=1 -R /work -o /work/Full.olean /work/Full.lean`.
The WASM version probes check the printed version string because the
4.34.1 version-only process can exit 54. All positive compilation steps
require exit zero and nonempty object files.
