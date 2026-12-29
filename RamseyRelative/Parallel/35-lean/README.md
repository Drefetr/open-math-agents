# Five free rows after deleting $xv$

**The five-row test is exact on one finite exterior with ordered anchors.**
[FiveRows.lean](FiveRows.lean) proves `five_rows_iff` for the actual graph.
[Last.lean](Last.lean) reduces completion of fixed preliminary rows to one
independent transversal problem, retaining empty projections.
[Reduction.lean](Reduction.lean) reduces the choice further to at most
$C-4$ points outside the first anchor. At $C=4$ an empty projection is
the only obstruction after the preliminary tests. At $C=5$ two nonempty
projections can force adjacent points. Both assertions are proved in Lean.

**First unresolved implication.** Even with the four bipartite outside
transversals and four independent blockages, can one choose a sign, shore,
anchor order and passing preliminary rows for which the projected family
has an independent transversal? Nothing here guarantees that choice.
A failure for fixed preliminary rows need not persist when those rows
change. Failure on one order would still leave seven orders of the same
signing. There is no conclusion about all signings or live deletion routes.

## 1. Statement and scope

Work in `Erdos151.RamseyRelative.Repair` with the finite predicate model of
[11](https://github.com/Drefetr/open-math-agents/tree/ec9b64e9a31d416ab6b52807d5f125047a6f5e44/RamseyRelative/Parallel/11-lean)
and the graph and rank lemmas of
[23](https://github.com/Drefetr/open-math-agents/tree/d088ac2f4782c3dd9467429fe48c237daf92fa74/RamseyRelative/Parallel/23-lean).

* `d : Direct.Enumeration α` exhausts the ambient labels without repetition.
  All exterior sets are predicates, counted by `d.card`.
* `Exterior d J P C` requires $C\ge4$, symmetry, looplessness and triangle
  freedom on $P$, and independence number at most $C-1$ there.
* `Anchors d J P C X X'` requires independent $X,X'\subseteq P$ each
  hitting every top, and $X\cup X'$ hitting every near. Tops, nears and
  lowers are **all** independent subsets of $P$ of sizes $C-1,C-2,C-3$
  respectively. A rank may have no traces.

In the application of [Split](../../Alternating/Split.md) and
[Seven §1](../../Private/Seven.md), fix one sign of a good terminal signing,
one shore and one ordering of that shore. The original rows give the
anchor guarantees. The statements here take those guarantees as inputs.
No saturation, outside hypothesis, criticality or hypothesis on the row
of $p$ enters the equivalence. No trace is passed between sides.
Edited rows receive no inherited hits.

The only site edges of `Link false` are $xy,yz,zv,yt,uv,vw,wt,tu$.
[FreeRows.lean](FreeRows.lean) puts $(X,Y,X',U,V,W,T)$ at
$(x,y,z,u,v,w,t)$ via `freeRows X X' Y U V W T`.
`Works false` requires containment of all seven rows, triangle freedom and
independence cap $C$ on the sum graph restricted to the sites and $P$.
By 23's `simple_on`, `exterior_iff` and `region_card` the graph is simple
on this region and keeps $J[P]$ induced. Its order is $|P|+7=N+1$ when
$|P|=N-6$. No safety claim is made after rewiring.

Put $Z=P\setminus(X\cup X')$, $K=U\cup W$ and $R=P\setminus(X'\cup K)$.
For arbitrary predicates $Y,U,V,W,T$, `five_rows_iff` states

$$
\mathrm{Works}(X,Y,X',U,V,W,T)
\iff \mathrm{Preliminary}(X,X',Y,U,W,T)
\land \mathrm{LastRow}(X,X',Y,U,V,W,T).
$$

| Test | Exact requirements |
|---|---|
| Preliminary legality | $Y,U,W,T$ are independent in $P$, $Y\subseteq Z$, and $T\cap(K\cup Y)=\varnothing$ |
| Preliminary tops | $U$ and $W$ each hit all tops missing $Y$. The union $K$ hits all tops |
| Preliminary nears | $K$ hits each near missing $X$ **or** missing $X'$ **or** missing $Y$ |
| Preliminary lowers | $K$ hits each lower contained in $Z$ |
| Last legality | $V$ is an independent subset of $R$ |
| Last tops | $V$ hits each top missing $Y$ **or** missing $T$ |
| Last nears | $V$ hits each near missing $X\cup T$ |

Here missing a set means being disjoint from it. The two disjunctions
are inclusive. Missing $X\cup T$ requires missing both rows.
$U,W$ may coincide and $V$ may overlap $X,Y,T$.

## 2. Proof of the graph equivalence

Apply 23's `triangle_iff` with `link_triangle false`. The three domain
conditions on $Y,T,V$ account for $xy,yz$, then $yt,tu,wt$, then
$zv,uv,vw$. This checks both directions of every retained adjacency.
By `cap_iff`, an independent site set $S$ and an independent exterior
part avoiding its rows must have combined size at most $C$.
`forced_hit` gives necessity by attaching a missed trace. For sufficiency
`cap_hits_iff` converts exact-rank hits back to that cap, using rank
extraction even for oversized exterior parts.

| Independent sets of sites | Source of the hit |
|---|---|
| Empty or singleton | Exterior cap |
| Pairs with $x$ or $z$, including $xv$ | Individual anchors |
| $yu,yw,uw$ | Preliminary tops |
| $yv,vt$ | Last tops |
| $xzu,xzw,xzt$ | Joint anchor near hit |
| $xuw,zuw,yuw$ | The three alternatives for preliminary nears |
| $xvt$ | Last nears |
| $xzuw$ | Preliminary lowers outside both anchors |

The imported `masks` lemma gives the possible sizes and distinguished
positions. Its pair and triple alternatives for prescribed empty rows
need refinement. For example, in a triple containing $x,v$ the remaining
site must be $t$. An independent triple containing $u,w$ has a third site
in $x,z,y$. The local `pair_cases` and `triple_cases` prove these
refinements from adjacency and the exact size. No new graph model or
external mask table is used.

At $Y=T=\varnothing$, `empty_rows_iff` identifies the row function with
23's `rows` and composes with `deleted_xv_iff`. This gives exactly `Tests`
and the lower hit in $Z$. The separate theorem `trim_t` replaces $T$ by
$T\setminus V$ in any successful graph. Every newly activated demand
already meets $V$ in a removed point. Hence `disjoint_vt_iff` permits
imposing disjointness when quantifying over $T$, with $Y,U,V,W$ unchanged.

## 3. Exact completion and certificates

For fixed preliminary rows, form the image family

$$
\begin{aligned}
\mathcal F={}&\{I\cap R : I\text{ top},\ I\cap Y=\varnothing
                              \text{ or } I\cap T=\varnothing\}\\
 &\cup\{I\cap R : I\text{ near},\ I\cap(X\cup T)=\varnothing\}.
\end{aligned}
$$

`Required` applies the filters **before** projection. `Demands` includes
each resulting intersection even if empty. Since $V\subseteq R$, a hit
on $I$ is a hit on $I\cap R$ and conversely. Thus `last_row_iff` is
pointwise in $V$, and `exists_last_row_iff` equates graph completion
under `Preliminary` with existence of an independent transversal in $R$.
An empty family permits $V=\varnothing$. An empty member precludes every
$V$ by `empty_projection_blocks`.

`exists_five_rows_iff` quantifies over all five free rows and moves the
choice of $V$ after the preliminary tests. `free_realizable_iff` starts
instead with any row function whose only prescriptions are $L(x)=X$ and
$L(z)=X'$. Evaluating the other five rows gives the witnesses.

**Fewer choices.** For any independent $L\subseteq R\setminus X$, a
lower subset of $L$ would lie in $Z$ and miss $K$. By `outside_bound`,
$|L|<C-3$. In `small_choice_iff` choose such an $L$ of size at most $C-4$
and test the single completion

$$
 L\cup\{i\in R\cap X : \forall j\in L,\ \neg J(i,j)\}.
$$

It is independent by symmetry and independence of $X$. Any successful
$V$ is contained in the completion for $L=V\setminus X$. Enlarging $V$
within the legal domain preserves every hit. At $C=4$ even a singleton
of $R\setminus X$ is impossible. Hence $R\subseteq X$ and one may take
$V=R$ exactly when no demand is empty (`four_iff_no_empty`).

**Negative certificates.** [Branches.lean](Branches.lean) gives an
inductive Lean proposition `Refutes J R F`. Name an outstanding demand $D$.
For each loopless $q\in D\cap R$, the child removes $q$ and all its
neighbours from $R$ and drops every demand containing $q$. A node with
no available $q$ closes immediately. In `split_iff` removing a selected
$q$ from a transversal gives a child transversal, and inserting it back
reverses the construction. Induction proves soundness. For completeness,
failure implies an outstanding demand since otherwise the empty set
works. Every child fails and its domain has strictly smaller cardinality.
This proves `refutes_iff` by finite induction. These are proofs about
certificates, with no search engine or assumed search output.

`no_last_row_iff` applies the certificate exactly to fixed preliminary
rows. `no_five_rows_iff` requires a certificate for **every** passing
preliminary choice on the chosen order. The concrete certificate below
only addresses one such choice.

## 4. Centre compression

[Centre.lean](Centre.lean) and `centre_works_iff` in
[Applications.lean](Applications.lean) formalize
[16, Pivot §1](https://github.com/Drefetr/open-math-agents/blob/e1f3fba8e3c91aa84a618134f9ce1eb226429aa3/RamseyRelative/Parallel/16-edge/Pivot.md).
Take $q\in Z$, $q\notin Y_0\cup W_0$, $U=N_J(q)\cap P$,
$Y=\{q\}\cup Y_0$, $W=\{q\}\cup W_0$. The exact remaining legality is
that $Y_0,W_0,T,V$ are independent subsets of $P\setminus N_J[q]$,
$Y_0\subseteq Z$, $T$ avoids $W_0\cup Y_0$ and $V$ avoids $X'\cup W_0$.

| Trace family | Required hit |
|---|---|
| All tops | $Y_0\cup W_0$ |
| Tops omitting $q$ | $Y_0\cup V$ |
| All tops and all nears missing $X$ | $V\cup T$ |

The last line tests **every** top. Deleting $q$ from a top containing it
leaves a near avoiding $N_J[q]$, so the $yuw$ test forces the first line
even on these tops. Conversely a trace missing $K$ can gain $q$. A near
missing one anchor then contradicts its top hit, and a lower in $Z$
contradicts the joint near hit. A near missing $Y$ instead contradicts the
first line, which excludes the centre from both rows. The two remaining
lines give $yv$ and $vt,xvt$.

`centre_pre_of_transversal` also proves the local first step of 16’s Pivot §2.
Given an independent top transversal $L$ disjoint from $X$ and
$q\in L\setminus X'$, use $Y_0=L\setminus(X'\cup\{q\})$,
$W_0=X'\setminus N_J(q)$ and $T=\varnothing$. A top through $q$ meets
$W_0$ by the second anchor. On other tops use a point of $L$, which lies
in $Y_0$ or $W_0$ by independence. This produces preliminary rows only.
The ambient two-sign argument supplying such an $L$ is outside this proof.

## 5. Kernel-checked controls

These are abstract finite exteriors. They do not assert the existence of
ambient signed hosts. Each negative statement is a Lean proof from the
displayed inputs, independent of search choices.

[RowExamples.lean](RowExamples.lean) uses the edgeless graph on
$P=\{a,b,c\}$ with $C=4$. Write $ab$ for $\{a,b\}$ and similarly for
the other rows. The table gives the order $(X,Y,X',U,V,W,T)$.
A star in the $V$ column quantifies over every last row.

| $X$ | $Y$ | $X'$ | $U$ | $V$ | $W$ | $T$ | Result |
|---|---|---|---|---|---|---|---|
| $ab$ | $c$ | $a$ | $bc$ | $\varnothing$ | $bc$ | $a$ | Success with empty family and empty domain |
| $ab$ | $c$ | $a$ | $bc$ | $*$ | $bc$ | $\varnothing$ | Top misses $T$ alone and projects to the empty set |
| $ab$ | $\varnothing$ | $a$ | $bc$ | $*$ | $bc$ | $a$ | Top misses $Y$ alone and projects to the empty set |
| $a$ | $c$ | $b$ | $bc$ | $*$ | $bc$ | $\varnothing$ | $R=\{a\}$ meets the top, but the near $bc$ projects to the empty set |
| $ab$ | $\varnothing$ | $b$ | $bc$ | $a$ | $bc$ | $a$ | Success with $V=T\subseteq X$ and $U=W$ |
| $ab$ | $\varnothing$ | $b$ | $bc$ | $a$ | $bc$ | $\varnothing$ | Success after trimming $T$ |
| $ab$ | $c$ | $a$ | $c$ | $*$ | $c$ | $a$ | The near $ab$ meets both anchors but misses $Y$ and $K$, failing $yuw$ |

`RowExamples.successes`, `empty_demands`, `failures` and `near_trigger`
in [Applications.lean](Applications.lean) check the graph conclusions or
the explicit projections. The direct proofs `or_gaps` and `near_gap`
also check the preliminary rows before excluding the last row.

[Conflict.lean](Conflict.lean) takes $C=5$ and $P=\{a,b,c,d,e\}$ with
sole edge $ab$. Let $X=U=\{c\}$, $X'=\{d\}$, $W=\{e\}$ and
$Y=T=\varnothing$. All preliminary tests pass and $R=\{a,b\}$.
The two tops $P\setminus\{b\}$ and $P\setminus\{a\}$ project to the
two singletons. A near missing $c$ needs one endpoint as well, since
only $d,e$ remain away from the edge. Every demand is nonempty.
`Conflict.certificate` branches on $\{a\}$. The forced point removes
$b$ and leaves $\{b\}$ outstanding. `Conflict.separation` combines the
verified inputs, nonemptiness and the graph-level impossibility.
This is the first possible cap for this phenomenon under the stated
abstract hypotheses. The example has no implication for different
preliminary rows on that order.

## 6. Provenance and reproduction

The refreshed branch `research/rr-24-synthesis` was
[11e151991283a453d6fa95bc38288f297f328b7a](https://github.com/Drefetr/open-math-agents/commit/11e151991283a453d6fa95bc38288f297f328b7a),
identical to the reference. The target `research/rr-35-lean` was absent.
After an initial Git TLS error the GitHub connector verified the source
and target. An isolated clone used the matching local synthesis object.
With the environment CA bundle, Git also confirmed the branch heads.
A rate-limited fetch was unnecessary once the pinned report objects
were available locally. All 37 report blobs were checked against the
two synthesis ledgers. Only `RamseyRelative/Parallel/35-lean/` is added.

| Input | Exact commit | Use |
|---|---|---|
| 11 | `ec9b64e9a31d416ab6b52807d5f125047a6f5e44` | Finite counts, sites, obstruction and documented patch |
| 16 | `e1f3fba8e3c91aa84a618134f9ce1eb226429aa3` | Paper criterion and centre argument, no build dependency |
| 23 | `d088ac2f4782c3dd9467429fe48c237daf92fa74` | Imports, original input hashes, staged hashes and prior audit |

Use Bash, Git, GNU patch, sha256sum, Python 3 and the native Lean 4.33.1
release including `leanchecker`. From a checkout of this branch in the
fork, fetch missing objects and run the following commands. If a ref
has moved, fetch the listed SHA instead.

```bash
set -euo pipefail
git fetch origin research/rr-11-lean research/rr-23-lean research/rr-24-synthesis
here=RamseyRelative/Parallel/35-lean
out=$(mktemp -d)
bash "$here/replay.sh" negative > "$out/negative"
diff -u "$here/Negative.txt" "$out/negative"
bash "$here/replay.sh" native > "$out/native"
diff -u "$here/Native.txt" "$out/native"
```

[replay.sh](replay.sh) reads the named Git objects with `git show`. It
checks 23's unchanged eight input hashes, including the original Capacity
and both unused WASM helpers, and applies 11's patch only in the temporary
positive build. The patch removes the redundant fixed binder in the
`edge` and `step` alternatives of `odd_colours`. The separate negative
run renames the unpatched copy to `Original.lean` and requires the two
specific arity errors. [Negative.txt](Negative.txt) matches 23 byte for
byte. No shared source or numerical endpoint imports the new modules.

**Native results.** Linux x86-64 Lean 4.33.1, release commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The positive build kept
`import Std`. [Staged.sha256](Staged.sha256) lists the source bytes for
all 23 modules after staging. The first 13 digests and the old audit
output match 23's pinned native transcript. [Audit35.lean](Audit35.lean)
imports that audit and the other nine new modules transitively.
[Native.txt](Native.txt) records the new signatures and axiom reports.

| Check | Result |
|---|---|
| Separate Lean compilations | 13 inherited and 10 new modules passed |
| Signature and axiom checks | 32 inherited and 43 new passed |
| New axiom reports | `conflicting_singletons` uses none. The other 42 use only `propext`, `Classical.choice` and `Quot.sound` |
| Bundled kernel replay | All 23 modules against their imports, then `leanchecker -v --fresh Audit35` with transitive imports |

The first attempt to replay all modules concurrently was killed. The
script runs the module checks serially to limit memory. The fresh check
starts from an empty environment. Both checks use Lean's own kernel.
No external verifier, WASM build or solver is needed for these results.
