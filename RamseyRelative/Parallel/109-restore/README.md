# 109 · Restoring groups on an actual remainder

**Lean proves [94 §5](../94-synthesis/Bridge.md) for every listed full-row construction, including rows containing edges.** It also counts the exact change in unordered marks and pays five marks for each surplus vertex when trimming. All local declarations are in `Erdos151.Restore109`. The unrestricted comparison remains open.

## Statement

Let $G$ be finite, simple and $K_4$-free. Write $\mu$ for the number of unordered edges in triangles. A safe set has no bare edge and no triangle. Work on a predicate $R$ with the induced edges of $G$ and witnesses restricted to $R$. Suppose its intrinsic safe cap is $q$. Choose distinct roots $v_i$ forming an intrinsically safe set $P$ in $R$. Keep $T\subseteq R\setminus P$ with each member adjacent to at most one root, and put $X=R\setminus(T\cup P)$. Thus $X$ may strictly contain the mandatory shared contacts. Write $U_i=N_G(v_i)\cap T$ and let $\sigma$ count pairs $(i,x)$ with $x$ nonisolated in $G[U_i]$.

Take a triangle-free site graph on $t+g$ vertices, $t=|P|$. Each site has no owner or has owner $i$. There are $h+1$ sites per owner and no edges between sites with the same owner. Every independent site set $B$ must satisfy $|B|\le h+|\mathrm{used}(B)|$, where a group is used if a site with that owner belongs to $B$. The following parameters are checked.

| $h$ | $t$ | $g$ | Profile theorem |
|---|---|---|---|
| 1 | any | $t+2$ | `twinProfile` |
| 2 | 3 | 10 | `threeProfile` |
| 2 | 4 | 12 | `fourProfile` |
| 2 | any, used for $t\ge5$ | $2t+3$ | `cyclicProfile` |

Define $D$ to count the original marked edges **except** the following disjoint classes.

* Edges in $T$ with a common neighbour in $T\cup P$.
* Spokes $v_i x$ for the $\sigma$ active pairs above.

In Lean $D$ is `Rows.lost`. In particular $D\ge m_0$, the count meeting $V(G)\setminus R$. This can also charge an edge inside $T$ whose last witness was deleted. The construction $J$ is $K_4$-free and satisfies

$$
 S(J)\le q+h,\qquad |J|+|X|=|R|+g,\qquad
 \mu(J)+D=\mu(G)+h\sigma.
$$

Only the clique conclusion uses $K_4$ exclusion. Even finiteness is unnecessary for `Rows.restore_groups`.

**Example of the extra marks.** Let $G=R$ be the union of the triangles $v_1v_2z$, $v_3v_4w$ and $v_1xy$, with all eight labels distinct. Take the four roots $v_i$. They are safe and $X=\{z,w\}$ is mandatory. For $T=\{x,y\}$ the edge $xy$ survives marked and $\sigma=2$. Then $m_0=0$, $D=6$ and $\mu(G)=9$. The four-group construction gives $\mu(J)=7$ since $xy$ has three site witnesses and six marked spokes. This illustrates strict descent with a nonindependent row even when the exterior estimate alone is inconclusive. It is an example of the graph identity only.

### Consequences at a first failure

Use the actual extremal function `Gap.M` from the pinned development. Take $n=|G|=M(C)+1$, $L=n-|R|$, $q=C-j$, $h\le j\le C$ and $b=L+|X|$. In a least failure one has $C\ge12$ by the paper inputs of 94. The Lean implications below use only their stated numerical hypotheses.

* For $h<j$, comparison at smaller caps gives $b\ge1+\Delta_{j-h}(C)+g$ by `Rows.smaller_bound`. It only bounds the order of the **constructed** graph at its new cap. It supplies no graph on the labels of $R$.
* For $h=j$ use minimum marks at order $n$ and cap $C$. If $b\le g$, then
  $$
    \boxed{D+5(g-b)\le h\sigma}
  $$
  by `Rows.surplus_test`. In particular $h\sigma<m_0$ gives $b\ge1+g$, which is (4) at equal cap. Even $h\sigma<D$ suffices. The elementary version `Rows.equal_test` needs no Ramsey order equation and charges $D$ alone. Neither secondary bare-edge optimization is used.
* For two returned ranks at $C\ge4$, the one-rank graph forces $b\ge t+7$ by the proved four-point gap. With $L=9$ this means $|X|\ge t-2$. For four roots, $|X|=2$ forces $D+5\le2\sigma$, and $|X|=3$ forces $D\le2\sigma$. Thus $2\sigma<m_0$ forces at least four extra deletions. For three returned ranks at loss fourteen, `three_shared` gives at least three **actual shared contacts** for every safe four-set by taking exactly the mandatory $X$. No five-point one-rank or nine-point two-rank Ramsey gain is assumed.

The predicates `Smaller` and `Minimum` state just the universal order bound and the lower bound on the marks of competitors, respectively. The applications take a first failure with cap $C$. Where a remainder cap is supplied directly, the implication can dispense with a separate proof of $S(G)\le C$. The 78 return adapters use this host cap to obtain the remainder cap.

## Proof and Lean map

1. **Actual graph.** [SiteBase109.lean](SiteBase109.lean) and [Restore109.lean](Restore109.lean) use `Return78.Graph`, `SafeIn` and `MarkedIn` directly. `Rows.J` is on the sum of the subtype of $T$ and the site type. It retains both internal graphs. A site owned by $i$ sees all of $U_i$, an unowned one sees no old vertex. Two adjacent sites have disjoint rows, and the site graph has no triangle. Hence their edge is bare. A clique of four with one site would have three mutually adjacent old points in one row, forming a clique of four with its root. A clique of four with two or more sites contains a triangle through a site edge. The remaining case lies in $G$.
2. **Restoration.** If a surviving old edge is marked by a site, its owner supplies a witness in $R$. An old witness also lies in $R$. A marked spoke can only be witnessed by another old point of that row, and every such point works. Thus in any safe selection we can restore one root per used group without introducing a bare edge. A triangle with one restored root and two old points would already occur at the selected copy. Two restored roots have no common retained neighbour. Three roots are safe by hypothesis, as is the old part. This proves `Rows.restore_groups` simultaneously for all used groups. The selected sites are independent because site edges are bare. The disjoint union of selected old points and restored roots has size at most $q$, so the profile gives the cap. Counting the summands of $J$ gives the order.
3. **Sites.** In [Sites109.lean](Sites109.lean) the two shores each consist of one empty site and one copy of every group. All cross pairs except group mates are edges. A selection confined to one shore has the desired bound. If both shores occur, every cross pair must be mates, so there are at most two selected sites of one group. For four groups the adjacency and profile come directly from `Shared93.link` and `Shared93.profile`. The shape, separation and multiplicities are rechecked in the kernel. [Three109.lean](Three109.lean) restricts to the first thirteen sites and the first three groups. [Cyclic109.lean](Cyclic109.lean) uses three empty sites with edge $01$, each seeing its matching index in every triple. Match earlier triples to later triples by adding one modulo three. A triangle on triples would equate two shifts to one. An empty site sees only its index, and two empty sites share no copy. The matchings imply $n_i+n_j\le3$ for occupancies of distinct groups, and $n_i+w\le3$ for $w\le2$ selected empty sites. If some group contributes at least two, all others contribute at most one, and the exceptional group together with the empty sites contributes at most three. Otherwise the profile is immediate.
4. **Exact marks.** [Fibres109.lean](Fibres109.lean), [Unordered109.lean](Unordered109.lean) and [Marks109.lean](Marks109.lean) count ordered pairs by injections and disjoint unions. Orienting towards the later label gives half as many unordered edges for a symmetric irreflexive predicate. Each group has a copy, so the first class excluded from $D$ is exactly the set of marked old pairs of $J$. Each of the $\sigma$ original spokes is marked in $G$ by an old point of its row and yields exactly $h+1$ marked copies. The two orientations, the old pairs and the two directions of the spokes are counted explicitly. No other new marks are possible. Subtract the one original spoke per pair to get `Rows.mark_identity`.
5. **Trimming.** [Trim109.lean](Trim109.lean) maps each surviving witness into the larger graph, so intrinsic cap and mark count cannot increase on restriction. [Compare109.lean](Compare109.lean) gives (4). For the stronger [Surplus109.lean](Surplus109.lean) bound, consider any cap-$C$ graph of order greater than $M(C)$. If each vertex has at most four marked neighbours, greedily colour the marked graph with five colours. Keep bare edges and those marked edges whose colours are consecutive on a pentagon. A triangle in the original graph has three distinct colours. The pentagon and its complement are triangle-free, so each triangle loses at least one edge and retains at least one. The retained graph is triangle-free and every independent set in it is safe in the input, contradicting the definition of $M$. Thus some vertex has at least five distinct marked neighbours. Delete it, recompute markings and repeat while the order exceeds $M(C)+1$. Each deletion removes at least five unordered marks. Apply minimality only to the final trimmed graph and substitute the exact mark identity. This argument constructs the needed colour test under a degree bound. It assumes no signing.
6. **Obtaining the cap.** [FromReturn109.lean](FromReturn109.lean) adds the cardinality of the disjoint returned set to each intrinsic selection using `hits_returns` or `ordered_returns`. Alternatively, if a selection is too large, extract exactly $C+1-|D_0|$ of its points for the centre set $D_0$. With paid centre edges and the indicated bare exclusions and link covers, `Tips79.return_record` gives a record of size exactly $C+1$ avoiding the joint hit. This proves `record_cap` and the marked-edge version `pair_rem_cap`. The two covers are taken on the same post-hit domain. [Apply109.lean](Apply109.lean) composes that version directly with both profiles in `pair_obstruction`. For a marked edge and four roots it requires $b\ge11$ and, if $b\le12$, $D+5(12-b)\le2\sigma$. No transfer of extremizers, signing deletion, or separator is used.

## First unresolved implication and hand-off to 111

There is no proof here that every spanning minimum-marked failure supplies an edge, joint hit, covers and roots that **violate** these inequalities. For 111, use `pair_obstruction` on the actual post-cover predicate. Start with `canonical` for the minimum shared-contact deletion, then vary $T$ if helpful. Recompute $D$ and $\sigma$ for each choice. At $b=11$ a strict contradiction needs only $2\sigma<D+5$. At $b=12$ it needs $2\sigma<D$. The returned set, surviving witnesses and marks must belong to the same construction. These tests are necessary conditions and do not certify existence of a failure.

## Pins, checks and reproduction

The source and isolated checkout use `research/rr-94-synthesis` at `87c8681278f2e15bf684953322c1deff75651eba`, tree `05d868069cad3235d1ec9783d77e9770db1e0292`. The initial connector refresh matched that pin. The source was checked again before publication. No later source content enters this build.

| Input | Pin |
|---|---|
| Lean 4.33.1 | `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| 78 Return and Ordered | `c916d9f8913a85ffe64ab36710e451eb3e782f6a` |
| 79 Tips79 | `eff1dafaa2dd77c9d8a6ee60eccccbe398d8df10` |
| 83 Deficit83, reading only | `c30c53012ec90dea256fc8fc9713293cc11dc0eb` |
| 93 Shared93 | `fcb01ea387cb964319f4c494297b63a7122797f7` |

[Inputs.sha256](Inputs.sha256) lists the source hashes in build order. The first 42 are the inherited Audit69 list, including 48's Four. The last four are the imports from 78, 79 and 93. The temporary Capacity patch and the 47, 68 and 69 manifests are checked as in [94](../94-synthesis/lean.py). The recursive stage verifies the pinned branch histories. No module from 91 enters this directory. The local import closure uses only Lean and Std in addition to the pinned project files. The replay verifies the mathlib revision and clean tracked files, then isolates the local module path.

**Lean evidence.** [Lean.txt](Lean.txt) records the signatures and axiom lists of all 46 public theorems across 13 new modules. [replay.py](replay.py) compiles the 46 input modules and the local sources with warnings as errors, checks the report inventory and allowed axioms, runs individual `leanchecker` checks and replays the aggregate with `--fresh`. The permitted list is `propext`, `Classical.choice`, `Quot.sound`. The restoration lemma and clique and edge arguments report no axioms. All finite Lean decisions are kernel checked.

**Finite controls.** [control.py](control.py) reconstructs the matchings of 93 §1 apart from the Lean table and compares every row. It tests all site subsets on 13 and 16 sites directly, plus the twin and cyclic constructions through five groups. It checks the pentagon colour rule and the shift. On all 958 labelled $K_4$-free hosts of order five it varies the induced domain, the safe root set in label order, and all admissible extra deletions. In 761,920 such choices the resulting 1,538,705 site outputs satisfy the exact mark identity and exterior lower bound. Of the choices, 28,890 have adjacent roots and 7,680 have both positive exterior count and positive $\sigma$. Isolated padding in this control is only for counting marks. [Controls.txt](Controls.txt) reports these counts. These checks supply no premise to Lean.

**Run from the repository root** with the histories used by [94's staging script](../94-synthesis/stage.py) available, Python 3.12, Git, Bash, GNU patch, coreutils and the pinned Lean on PATH. Use a clean mathlib checkout as in [94 Checks](../94-synthesis/Checks.md). The 109 build does not require its module cache.

~~~bash
git fetch --no-tags origin 'refs/heads/research/rr-*:refs/remotes/origin/research/rr-*'
s=RamseyRelative/Parallel/109-restore
bash "$s/replay.sh" /path/to/clean/mathlib
~~~

The script works in temporary directories and compares the staging summary, controls and Lean log to the recorded transcripts. A different platform may change the toolchain banner.
