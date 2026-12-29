# Exact positive repair after deleting $xv$

[Criterion.lean](Criterion.lean) proves both equivalences of
[Batches §5](../12-synthesis/Batches.md) on **one fixed finite exterior**.
[Shore.lean](Shore.lean) supplies the explicit two-edit repair with the original
anchors. Its seven sites have independence number exactly three.
[Star.lean](Star.lean) separates the two tests on an abstract exterior, even
after quantifying over all three variable rows.

## Statements and hypotheses

Use the namespace `Erdos151.RamseyRelative.Repair`. Precise Lean signatures and
axiom reports are in [Native.txt](Native.txt). The interface uses 11's
`Direct.Enumeration` of a finite ambient label type and predicates on that type.
Only the region $P$ is used. A hit at rank $k$ means meeting **every**
independent $k$-subset of the specified region. Empty lists of traces are allowed.

* `Exterior d J P C` requires $C\ge4$, symmetry and looplessness on $P$,
  triangle-freeness there and $\alpha(J[P])\le C-1$.
* `Anchors d J P C X X'` requires $X,X'\subseteq P$ independent, each hitting
  the tops of size $C-1$, with $X\cup X'$ hitting the nears of size $C-2$.
  These hypotheses concern the actual rows at $x,z$. If an anchor changes, its
  tests must hold for the new row.
* `rows X X' U V W` puts $(X,\varnothing,X',U,V,W,\varnothing)$ at
  $(x,y,z,u,v,w,t)$. All three parameters range independently over predicates.
  In particular $U,W$ may overlap or coincide.
* `Works e d J P C R` includes containment of every row in $P$,
  triangle-freeness and independence cap $C$ on the actual sum graph
  restricted to the sites and $P$. The site edges are $xy,yz,zv,yt,uv,vw,wt,tu$,
  plus $xu$ exactly when `e = true`. The definition is independent of
  the old nine-edge relation. `link_edits` proves the comparison.

Write $Z=P\setminus(X\cup X')$. The common condition `Tests` says that
$U,V,W\subseteq P$ are independent top transversals,
$V\cap(X'\cup U\cup W)=\varnothing$, and both $X\cup V$ and $U\cup W$
hit all nears. Under `Exterior` and `Anchors`, the following tests are
necessary and sufficient for `Works` for **each** $U,V,W$.

| Theorem | Site edits | Requirement in addition to `Tests` |
| --- | --- | --- |
| `deleted_xv_iff` | Delete $xv$ | $U\cup W$ hits every independent $(C-3)$-set in $Z$ |
| `inserted_xu_iff` | Delete $xv$, insert $xu$ | $X\cap U=\varnothing$ |

`realizable_iff` starts with an arbitrary row function satisfying the four
prescriptions and `Works`. It gives the equivalent existential statement over
$U,V,W$ and the corresponding row tests. The forward witnesses are the rows
at $u,v,w$. The reverse witness is `rows X X' U V W`.

## Proof

[Join.lean](Join.lean) adapts the finite split of 11 to any site relation $B$.
An independent set consists exactly of an independent site set $S$ and an
independent $I\subseteq P$ avoiding the rows indexed by $S$. The two orders
add by `Enumeration.card_sum`. Thus `cap_iff` quantifies over all such
$S,I$ and requires $|S|+|I|\le C$. Under row containment and site
triangle-freeness, `triangle_iff` reduces triangle-freeness to the exterior
test, row independence and disjointness across site edges. The two mixed
triangle types give the last two conditions in both directions.

`simple_on` proves symmetry and looplessness on the region.
`exterior_iff` gives the induced copy of $J[P]$ by the right injection.
`region_card` gives $|P|+7$, hence $N+1$ when the exterior has order $N-6$.

[Rank.lean](Rank.lean) extracts a subset of any smaller prescribed rank.
Starting at the empty subset, add a fresh label. If none exists, monotonicity
bounds the original cardinality by the current one. The fresh insertion
identity increases the count by exactly one. Consequently `hits_iff` turns
an exact-rank hit into a strict bound on all independent sets missing that
row. For arbitrary $B$, [Variants.lean](Variants.lean) proves `cap_hits_iff`.
For each independent $S$ the union of its rows must hit rank
$\max(0,C+1-|S|)$ in $P$. A site set already exceeding the cap would have
to hit the empty set.

For necessity, attach a missed trace to the sites in the following table.
Each violation would give $C+1$ independent vertices.

| Sites | Forced hits |
| --- | --- |
| $yu,yv,yw$ | Individual top hits by $U,V,W$ |
| $xvt,yuw$ | Near hits by $X\cup V,U\cup W$ |
| $xzuw$ when $xu$ is absent | Lower hits by $U\cup W$ outside the anchors |

The only edges with two potentially nonempty rows are $zv,uv,vw$ and the
optional $xu$. This gives exactly the stated disjointness conditions.
For sufficiency, the exterior bound handles zero or one site. Every independent
pair contains a site with a top test since $yt$ is an edge. Every independent
triple contains $xz$, $xv$ or $uw$, giving a near test. The only possible
four-set is $xzuw$, which forces the exterior part into $Z$. Inserting $xu$
removes that set and keeps $xzt$. In particular no lower test is needed
after both edits.

## The disjoint shore

Suppose $D,D'\subseteq P$ are disjoint independent top transversals.
The retained matching gives $X\cap D'=X'\cap D=\varnothing$.
Assume the **missing** pairs $X\cup D$ and $X'\cup D'$ each meet all nears.
Then `disjoint_shore` uses

$$
V=D,\qquad U=D',\qquad W=X',\qquad Y=T=\varnothing.
$$

The matching at $X'$ and disjointness of $D,D'$ give the separation for $V$.
The other retained edge gives $X\cap U=\varnothing$. The two missing-pair
tests supply exactly the two near hits. The conclusion includes the order
and exact site rank. No joint near test on $D,D'$ is needed. With just the
deletion, `disjoint_shore_deleted_iff` proves that **these same rows** work
exactly when $D'$ hits all lower traces in $Z$, since $W=X'$ misses $Z$.

These inputs are the local tests from [Split](../../Alternating/Split.md),
[Seven §1](../../Private/Seven.md) and
[05 §3](https://github.com/Drefetr/open-math-agents/blob/d94f64daa44176a1e20a841d37a1109aca40dbdd/RamseyRelative/Parallel/05-free/README.md).
The application treats missing-pair near coverage as an explicit premise.
The cap on the original signed side alone does not supply the premise by
the same-shore argument.

## Kernel-checked finite evidence

[Masks.lean](Masks.lean) uses seven Boolean coordinates in site order and
tests every ordered pair against the actual edited adjacency.
`allowed_iff` identifies the Boolean test with independence.
`mask_table` and `mask_counts` check both switches over all $2^7$ masks by
kernel reduction. `masks` converts arbitrary site predicates to these bits,
including the cardinality identity. The independent masks are as follows.

| Size | After deleting $xv$ | Also inserting $xu$ |
| --- | --- | --- |
| 0, 1 | Empty set and all seven singles | Same |
| 2 | $xz,xu,xv,xw,xt,yu,yv,yw,zu,zw,zt,uw,vt$ | Remove $xu$ |
| 3 | $xzu,xzw,xzt,xuw,xvt,yuw,zuw$ | Remove $xzu,xuw$ |
| 4 | $xzuw$ | None |
| Total | 29 | 25 |

`deleted_rank` and `inserted_rank` include attaining witnesses.
`two_edits_needed` proves the site-edit lower bound for every triangle-free
site graph of independence at most three. Some new edge must break the old
independent four-set. Every old nonedge between distinct sites has an old
common neighbour, so some old edge must be lost as well.

**An abstract separation.** For $C=4$ take the star with centre $o$ and
leaves $a,b,c$. Set $X=\{a\}$, $X'=\{a,b\}$, $D=\{c\}$, $D'=\{b\}$.
The unique top consists of the leaves. The nears are all leaf pairs.
`Star.separation` checks both shore tests, the matching and the missing pairs.
The two-edit witness above works. With only the deletion and $Y=T=\varnothing$,
**every** choice of $U,V,W$ fails. Each independent top transversal contains a
leaf, hence omits $o$. The lower singleton $\{o\}$ in $Z$ defeats $U\cup W$.

`Star.free_rows` verifies a one-edit repair on exactly the same exterior
and anchors when the empty-row restriction is lifted.

| $X$ | $Y$ | $X'$ | $U$ | $V$ | $W$ | $T$ |
| --- | --- | --- | --- | --- | --- | --- |
| $\{a\}$ | $\{c\}$ | $\{a,b\}$ | $\{o\}$ | $\varnothing$ | $\{a,c\}$ | $\{b\}$ |

Here $xzuw$ covers the exterior. Each leaf pair leaves at most two
independent sites available, and the leaf triple leaves only the adjacent
sites $u,v$ available. The proof checks the mixed triangle conditions as well.

## Scope and outstanding implication

All results concern a single exterior. They require no signing, saturation,
outside hypothesis, criticality or leaf at $p$. The construction keeps $J$
induced and checks independence in the output graph. It makes no safety
claim after rewiring and transfers no trace between signs.

The star has the independent outside transversal $\{c\}$ for $X,X'$ and
is only an abstract example. It leaves open here whether every genuine
signed host in the four-orientation residual case admits the three
transversals on at least one orientation. The criteria do not construct
those witnesses from the outside bipartite hypotheses. No probabilistic
host argument, numerical endpoint or universal statement over signings or
live routes is included.

## Provenance and Lean checks

The refreshed `research/rr-12-synthesis` head was
[`c2abbfcc9dec9371162213c0e5f47e5d15284953`](https://github.com/Drefetr/open-math-agents/commit/c2abbfcc9dec9371162213c0e5f47e5d15284953).
It matched the reference exactly, with zero changed files. The target branch
`research/rr-23-lean` was absent. Initial Git TLS verification failed.
The GitHub connector supplied the pinned files, which were checked against
their blob IDs. Using the environment CA bundle restored Git transport.
The isolated sparse checkout at the same SHA and the two fetched reports
matched those files byte for byte. Only `RamseyRelative/Parallel/23-lean/`
is added. No endpoint imports these modules.

[replay.sh](replay.sh) stages the synthesis copies of `DegreeThree/Candidates.lean`
and `Components/Capacity.lean` with 11's files read by `git show` at
[`ec9b64e9a31d416ab6b52807d5f125047a6f5e44`](https://github.com/Drefetr/open-math-agents/tree/ec9b64e9a31d416ab6b52807d5f125047a6f5e44/RamseyRelative/Parallel/11-lean).
It verifies [Inputs.sha256](Inputs.sha256) and prints the staged SHA-256 hashes.
Only the temporary positive build applies 11's `Capacity.patch`. This removes
one redundant fixed binder `a` in each of the `edge` and `step` induction
branches of `odd_colours`. [Negative.txt](Negative.txt) records the primary
diagnostics at lines 31 and 39 from an isolated native run on the unchanged
file named `Original.lean`. Its build directory is discarded.

The positive module order is `Candidates`, `Capacity`, `FiniteCount`,
`SevenSites`, `Obstruction`, `Join`, `Rank`, `Masks`, `Criterion`, `Shore`,
`Variants`, `Star`, `Audit`. All three clean builds passed. Each checks all
32 exported theorems with [Audit.lean](Audit.lean). The script requires
nonempty object files and rejects missing or unexpected axiom reports.

| Transcript | Compiler and exact build |
| --- | --- |
| [Native.txt](Native.txt) | Project Lean 4.33.1, Linux x86-64, `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Separate modules with the original `import Std`. The bundled `leanchecker` replays all 13 modules against their imports. |
| [Wasm34.txt](Wasm34.txt) | Lean 4.34.1 WASM, `5045d0056413266e57c625dcd7c365b10e377c52`. Separate modules. The staged first line of `Candidates.lean` changes from `import Std` to `import Init` for this distribution. |
| [Wasm33.txt](Wasm33.txt) | Lean 4.33.0-pre WASM, `62b6a2291302d4bbeace37642a066b7510d0145c`. This runner imports only exported names. `Full.lean` concatenates the same sequence in order, retaining `import Std` and removing subsequent imports. Axiom reports carry the private module prefix. |

In the native audit five declarations use no axioms, five use `propext` alone,
three use `propext` and `Quot.sound`, and nineteen use these two and
`Classical.choice`. No extra axiom, solver verdict or native decision
procedure enters the proof. The replay uses Lean's own kernel.

## Reproduction

Use Bash, Git, GNU patch, sha256sum, Python 3 and Lean 4.33.1 on the path.
The tested [Linux release archive](https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst)
had SHA-256 `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`,
verified against the release digest. An Elan installation of the same
toolchain also supplies the required commands.

From the repository root on this branch, fetch the separate 11 commit.
The build uses a fresh temporary directory with `LEAN_PATH` restricted to it.

```sh
set -eu
git fetch origin research/rr-11-lean
here=RamseyRelative/Parallel/23-lean
out=$(mktemp -d)
bash "$here/replay.sh" native > "$out/native"
diff -u "$here/Native.txt" "$out/native"
bash "$here/replay.sh" negative > "$out/negative"
diff -u "$here/Negative.txt" "$out/negative"
```

A further native run of `leanchecker -v --fresh Audit` on the same module
sources, checked against all 13 staged hashes, replayed the transitive
imports including `Std` from an empty environment. It printed
`replaying Audit with --fresh` and exited zero. To request this additional
check in the staged build, use `FRESH=1 bash "$here/replay.sh" native`.

For the optional WASM replays, use the assets listed in
[11's reproduction notes](https://github.com/Drefetr/open-math-agents/blob/ec9b64e9a31d416ab6b52807d5f125047a6f5e44/RamseyRelative/Parallel/11-lean/README.md).
The checks used Python 3.12.16, Node 24.24.0, Bubblewrap 0.12.0 and
libseccomp.so.2. Set `W34` to
[wasm-llvm at dc55944](https://github.com/seo-rii/wasm-llvm/tree/dc5594411413b5a0c5886a2b43a9ecbfdbef0251)
and `W33` to
[browser-lean at a8aed09](https://github.com/live-codes/browser-lean/tree/a8aed095534e67061e2626b94e8e69193099091d).
The staged runner checks the compiler and library inputs before use.

```sh
bash "$here/replay.sh" wasm34 "$W34" > "$out/wasm34"
diff -u "$here/Wasm34.txt" "$out/wasm34"
bash "$here/replay.sh" wasm33 "$W33" > "$out/wasm33"
diff -u "$here/Wasm33.txt" "$out/wasm33"
```
