# Erdős 151 at order 67

See also the [two-stage argument and rank audit](Order67G11Stages.md) and the [proofs through twenty-three high vertices](Order67G11BeyondFourteen.md#twenty-three-highs) and the [twenty-four-high extension](Order67G11TwentyFour.md).

## The thirteen-high theorem

Let G be a K₄-free graph on 67 vertices. A bare edge belongs to no triangle. A high vertex has at least six incident bare edges. A safe set spans no triangle and contains no bare edge of G.

**If G has at most thirteen high vertices, it has a safe set of size at least fourteen.** Its complement meets every maximal clique of size at least two, so the clique transversal number is at most 53. The same proof framework gives both conclusions with fourteen high vertices. Neither proof needs a bound on the ordinary independence number.

Import [Order67G11](Order67G11.lean) and open `Erdos151.Order67`. For a checkout of the frozen fourteen-high proof alone, import `Order67G11Thirteen` or `Order67G11Ceilings` directly. The two declarations in [Order67G11Thirteen](Order67G11Thirteen.lean) have the following types.

```lean
safe_fourteen_of_at_most_thirteen_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    ∃ T, 14 ≤ T.card ∧ Safe G T

transversal_of_at_most_thirteen_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    G.cliqueTransversalNumber ≤ 53
```

Replace `thirteen` with `fourteen` for the second pair. There are no outstanding weighted bounds, catalogue assumptions, numerical axioms, or rank exclusions in these four types. The result concerns graphs satisfying the stated high-count restriction. The unrestricted conjecture is a separate problem.

## How the graph argument reaches the arithmetic

### Inherited edges and a single family of choices

In a labelled graph write e for the total number of edges, B for the forbidden edges and M for the other (marked) edges. Initially the forbidden edges are exactly the bare edges. The potential is

```text
P_j = 100e − jM = (100 − j)e + jB.
```

Restrict both graphs together. Prune marked edges that have lost their triangle witnesses. No triangle is destroyed by this pruning. It preserves the safe sets and the forbidden degrees, and each pruned edge decreases the potential by 100 − j. The bare edges in the pruned graph are precisely the inherited forbidden edges. [Transport](Order67G11Transport.lean) proves the potential comparison for the embedding back into the parent. [Table.Sound](Order67G11Table.lean) consequently quantifies over arbitrary finite labelled graphs, including unpruned deletion children.

Assume all safe sets have size at most s. Each neighbourhood is safe, so each vertex has degree d ≤ s. At a root v write b for its bare degree, h = d − b for its marked degree, i = [b ≥ 6] and t for the number of high bare neighbours. Use [SharedRoot](Order67Generalisation12SharedRoot.lean) to extend the graph induced by the marked neighbours to a maximal triangle-free graph F. Choose a maximum independent set A of F and retain its image I in the graph. Put k = |I|. All subsequent sums use these same choices, including the count y of roots retaining v. Thus ∑y = ∑k. A root of marked degree zero retains the empty set. Marked degree one is impossible by the triangle witness of its incident marked edge.

Delete v and its neighbours outside I. The child has order q = n − 1 − d + k, safe cap s − 1 and at most H − i − t highs if the parent has at most H. The record includes both inequalities for the link profile (m, w*), writing w for the number of edges in F − A.

```text
m ≤ e(F)            w + m ≤ e(F) + w*
```

In particular one may compare a·w − c·e(F) with a·w* − c·m for 0 ≤ a ≤ c. The direct proof below uses the additional [tail bound](Order67G11CoreTail.lean) obtained from the degrees in F. Put δ = 1 + ⌊(h − 2)/k⌋ when h ≥ 2. Then w ≤ W = ⌊(k(h − k) − kδ)/2⌋, with W = 0 for h = 0. This avoids assuming w ≤ w* in isolation. No enumeration of isomorphism classes of links is required.

Given a predecessor lower bound Fᵤ(q) for Pᵤ, the [deletion inequality](Order67G11Deletion.lean) and the [root sums](Order67G11RootSums.lean) give ∑L ≥ 0 for

```text
L = (n − 2d + 2y)(100d − u h) − 2Fᵤ(q) + 2(100 − u)(W − k).
```

### Proving the lower-order bounds

[Rows](Order67G11Rows.lean) separates the cases according to whether the marked graph admits a two-colouring of its edges with no monochromatic triangle.

* In the colourable case, form two triangle-free comparison graphs by adjoining each colour class separately to the forbidden graph. Independent sets in each comparison are safe. If T is the proved triangle-free edge floor at this order and independence cap and B₀ bounds B, [the comparison](Order67G11Colour.lean) gives 2T ≤ ⌊ns/2⌋ + B₀ and Pⱼ ≥ 100T + (100 − 2j) max(0,T − B₀) for j ≤ 50. The triangle-free bounds themselves follow from closed-neighbourhood deletion.
* Otherwise a minimal obstruction has at least fifteen active vertices of marked degree at least eight, including one of degree at least nine. This excludes the branch at s = 8. For larger s the [dual inequality](Order67G11Dual.lean) combines the deletion sum, contact lower bound, incidence balance and this population bound. The [finite test](Order67G11Check.lean) is affine in y, so its two endpoint checks suffice. Summing yields a lower bound on twice a nonnegative multiple of Pⱼ. A strictly positive lower bound with multiplier zero excludes the order.

[Bounds](Order67G11Bounds.lean) applies these arguments inductively to the [checked data](Order67G11Data.lean) with H = 14 and forbidden degree at most 13. Below the first listed order the potential is nonnegative. Exclusion of the next order extends to all larger orders by restriction.

| Safe cap | Weight j | Priced orders | First excluded order |
|---:|---:|---:|---:|
| 8 | 50 | 14–34 | 35 |
| 9 | 45 | 17–40 | 41 |
| 10 | 42 | 28–47 | 48 |
| 11 | 39 | 40–54 | 55 |
| 12 | 31 and 37 | 53–60 | 61 |

At weight 31 the eight final prices in order are **19204, 20573, 21778, 23003, 24256, 25583, 27064, 28705**. The last six imply row D of the earlier [conditional checkpoint](Order67ThirteenHighRound4Checkpoint.md). [Ceilings](Order67G11Ceilings.lean) also proves `G11.wide_weighted`, `G11.ceiling52` and `G11.ceiling59` for the earlier degree-ten family. The direct endpoint allows bare degrees up to thirteen. It uses the whole 53–60 table and has no need for the older, larger individual price targets or the order-59 ceiling.

### The order-67 contradiction

Write ℓ for [the strengthened contact floor](Order67G11StrongContact.lean) at the root. The [pointwise bound](Order67G11Pointwise.lean) gives ℓ ≤ 2(4(b−t)+12t+11h). With p = t(t − 1 + 2i), the [clipped charges](Order67G11Clipped.lean) and incidence discrepancy are

```text
C = 2((d−1)b + h(h−1)/2 − m − p) − ℓ
D = 2(t(b−1) − p) + i(22h − ℓ)
E = t − ib.
```

If H is the actual number of highs, ∑C and ∑D are each at least −4H(H−1), and ∑E = 0. [Top](Order67G11Top.lean) uses the same retained family for all these terms and for L. [The kernel checks](Order67G11TopData.lean) bound the score L + αC + βD + γE + η(k−y) at every feasible root. The last column maximizes (67−H)·low + H·high + 4H(H−1)(α+β) over the stated range of H.

| Cutoff | u | (α, β, γ, η) | Low upper bound | High upper bound | Global upper bound |
|---:|---:|---|---:|---:|---:|
| 13 | 31 | (444, 318, 503, 2104) | −8125 | −6763 | −51181 |
| 14 | 37 | (460, 370, 360, 2000) | −9066 | −9379 | −7564 |

The sum with the contact allowance added must be nonnegative. Both upper bounds are negative, contradicting safe cap thirteen. The transversal conclusion follows by `exists_safe_iff_transversal_le`.

## Frozen verification through fourteen highs

Proof revision **`b647b9b89019bf3accd7facd36241f80182e0bd0`** passed a clean project rebuild with Lean 4.33.1. [The archive](Order67G11ThirteenVerification.tar.gz) includes the full module logs, the four generated OMAReductions sources, the manifest and the independent arithmetic replay logs. The audit driver reports **116 imported project and reduction modules, 3,617 constants**. The driver itself is the 117th compiled module. It checks transitive dependencies of every declaration in those modules, including private ones. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The four endpoint reports list exactly those three.

The build uses the installed Lean and Lake library objects, including formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. It does not audit unrelated conjecture statements in those libraries. No conjectural declaration occurs in the checked dependency closure. The independent Python replay checks the arithmetic. Lean proves that the rows apply to the graphs in the theorem.

| File | SHA-256 |
|---|---|
| Archive | `3ad56cdba448952d7133762d3425e69004e32e90e2db0dc813dd3d12377966c2` |
| manifest.json | `dc8fbbe4069eb69e3758e3ec6a48eb6ffc86c5b770cb4e590ae8d1d7885eecee` |
| logs/Order67G11Audit.log | `ebe4a12c2301302da3d5a86138e71233325b79fb959d3c208e6989b130cd1483` |

### Reproduction

Use a Git checkout of `research/order67-ten-high` with the current verification scripts and history reaching the frozen proof commits. A shallow clone may omit the commits the checker reads. Keep the scripts at the current branch version while checking an older proof.

The first check needs only Git and Python. It checks the archive digest before opening it, compares project sources and replay inputs with the pinned Git tree, checks every archived log and the printed endpoint types, and reruns the arithmetic. Use the published SHA-256 for the particular archive being checked. This verifies the stored record. A new Lean compilation is a separate step.

```powershell
python -B Order67G11Evidence.py --archive Order67G11ThirteenVerification.tar.gz --sha256 3ad56cdba448952d7133762d3425e69004e32e90e2db0dc813dd3d12377966c2 --replay
```

For a new build, use Lean 4.33.1 and the pinned [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) checkout. Its Lake manifest pins mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. With Elan available, the following prepares a separate library checkout in a new directory and gets the path to the matching compiler.

```powershell
git clone https://github.com/google-deepmind/formal-conjectures.git .local/g11-library
Push-Location .local/g11-library
git checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
lake build FormalConjectures/ErdosProblems/151.lean
$compiler = elan which lean
Pop-Location
```

Append `--formal .local/g11-library --lean "$compiler"` to each rebuild command if using that checkout. The defaults use `open-math-agents/.oma/formal-conjectures` and the toolchain in `open-math-agents/.oma/toolchain`. The four generated reduction sources are in each verification archive. The remaining project sources are read from Git.

Start with an empty output directory for an independent build. During an interrupted build, `--resume` checks project source and dependency keys, object hashes and logs. The external key records the compiler version, formal-conjectures revision, and the hashes of the official problem and Mathlib root objects. Other installed library objects are trusted. Use a fresh output directory if any external dependency changed.

```powershell
New-Item -ItemType Directory -Force .local/g11-record
tar -xzf Order67G11ThirteenVerification.tar.gz -C .local/g11-record
python -B Order67G11Rebuild.py --revision b647b9b89019bf3accd7facd36241f80182e0bd0 --target Order67G11Audit --out .local/g11-recheck --reductions .local/g11-record
python -B Order67G11Evidence.py --build .local/g11-recheck --archive .local/g11-recheck.tar.gz --replay
```

The manifest records the actual object and log hashes from the run. Paths and compiler diagnostics may vary across machines. The pinned source, theorem types, audit coverage and allowed axioms are the relevant comparisons.
