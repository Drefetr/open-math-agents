# Two sites at cap C − 3

[Guard §2](../../JointRepair/Guard.md) supplies the application. Import `PaidRows` for both arms or `TwoReturn` for the transfer alone. Both use namespace `Erdos151.TwoReturn`. Source branch `research/rr-joint-repair` was refreshed at `6c673c32fa0c636a110600bbd9a2e112e86d5bea`. The assignment starts at that commit.

## From the mixed rows to the contradiction

Import `PaidRows` and use `Erdos151.TwoReturn.mixed_rows_contradiction`.

```lean
mixed_rows_contradiction free nd hub ux yv lw ten left right uy xl vw
  ei ej ek et ni nj nk large row capG allV ram order gap smaller
```

The predicates I, J and K denote the paid rows of ux, yv and lw, respectively. Assume six distinct roots adjacent to the hub, the three paid edges and ambient returns on the individual row complements. The active uy tip must be outside I and J, the xl tip outside I and K, and the vw tip outside J and K. The witnesses may differ. Give duplicate-free enumerations of the three rows and their union, row sizes 10, 9, 9, and the [MixedRows §1](../../JointRepair/MixedRows.md) lower bound `large` of 19 on the **three-row** union. The proof constructs the two-nine union list by filtering the full union.

**Inactivity of yl.** Suppose a tip of yl lies outside J and K. It may belong to I. The two-point return test `Paid.force` gives l ∈ J and y ∈ K. The vw tip similarly gives w ∈ J and v ∈ K. The hub is a tip of every paid edge and belongs to every row. Two applications of the list counting lemma now give

| Intersection | Five distinct members | Consequence |
| --- | --- | --- |
| J ∩ K | hub, v, w, y, l | size of J ∪ K plus 5 is at most 18 |
| I ∩ (J ∪ K) | hub, u, x, y, l | size of I ∪ J ∪ K plus 5 is at most 10 plus the size of J ∪ K |

The second row follows by reciprocal membership at uy and xl. Each count merges two lists, so a label in all three rows correctly contributes twice. Lean proves the sum as `mixed_double_bound` for arbitrary row lengths. At 10, 9, 9 it gives at most 18 labels, contradicting `large`. Thus `mixed_yl_inactive` rules out the whole exterior crossing without assuming the two-nine union size or the shape of the triple intersection.

The combined theorem passes this result to `nines_one_site_contradiction`. It uses the same K₄ exclusion, either-arm admissible row on the complement of J ∪ K, cap, full vertex enumeration, order, gap and smaller-cap comparison as below. Closure remains separate.

## One site gives the union lower bound

Import `PaidRows` and use `Erdos151.TwoReturn.nines_one_site_contradiction` to start without a numerical union bound.

```lean
nines_one_site_contradiction free nd hub yv lw left right uy xl vw yl
  ej ek eu nj nk row capG allV ram order gap smaller
```

The inputs are those of `nines_gap_contradiction` below with `big` removed and the following crossing condition supplied.

```lean
yl : ∀ z, ¬ J z → ¬ K z → ¬ Triangle G s.y s.l z
```

This is the part of [MixedRows §1](../../JointRepair/MixedRows.md) saying that yl is inactive in the two-nine test. It allows an edge yl with no exterior tip. Existence of the displayed vw tip alone gives no uniqueness proof here. The argument uses neither an overlap bound nor the conclusion of `of_nines` to establish the lower bound.

1. The hub makes the four roots safe. Edges yw and lv would give root triangles with v and w respectively. The individual paid returns rule out exterior tips of yv and lw, bare spokes, and triangles with just one paid root and two exterior vertices. With yl inactive, only vw needs a guard.
2. `one_site_return` adds one vertex adjacent to the exterior tips of vw. These tips are independent by K₄ exclusion, so site spokes are bare. The induced domain `oneDomain` retains only the false label of the two Boolean labels. This lets both transfers use exactly the same smaller-cap comparison. The proof projects an arbitrary safe list and restores y,l,v when the site is absent. When present, the site excludes all vw tips and w returns too. Thus the graph has order |D| + 1, is K₄-free and has safe cap at most C − 3.
3. `exterior_partition` gives |D| + |J ∪ K| = n for the full exterior. Applying the order comparison gives |D| + 1 ≤ M(C − 3). With n = M(C) + 1 and the given gap, `one_site_union_lower` proves

$$
|J \cup K| \ge M(C)-M(C-3)+2 = \Delta_3(C)+2 \ge 15.
$$

The lower bound uses no nine-row lengths, admissible row or closure. The combined theorem then passes the bound to `nines_gap_contradiction`. It still requires one admissible row on either arm for the two-site step.

## Starting from two paid nine-rows

Import `PaidRows` and use `Erdos151.TwoReturn.nines_gap_contradiction`. This theorem concludes `False` in one call.

```lean
nines_gap_contradiction free nd hub yv lw left right uy xl vw
  ej ek eu nj nk big row capG allV ram order gap smaller
```

* Give a K₄-free graph with six distinct neighbours of the hub, edges yv and lw, and ambient paid returns for yv on the complement of J and lw on the complement of K. Supply a uy tip outside J, an xl tip outside K and a vw tip outside both.
* Enumerate J, K and their union without duplicates. The two lengths are nine and `big` requires union length at least 15. For a known equality `fifteen`, use `(by omega)`.
* Supply one admissible row on either arm, using the domain `fun z => ¬ J z ∧ ¬ K z`. Use `.inl ⟨_,hu⟩` for u or `.inr ⟨_,hx⟩` for x. Closure is independent of this theorem.
* Give the ambient cap, full vertex enumeration, order function, first-failure order, three-step gap and smaller-cap comparison as below.

The proof obtains `PaidRows` from `of_nines`. The hub and the two endpoints v,w are distinct shared labels, so the union length plus three is at most 9 + 9. Together with `big` this gives equality at 15. The theorem then applies `paid_row_gap_contradiction` on the full common exterior. The caller need not supply the overlap, a separate exterior enumeration or any `Ordinary` hypotheses.

## From the fifteen-label union to the contradiction

Use `Erdos151.TwoReturn.paid_row_gap_contradiction` from `PaidRows` at first-failure order. The call is

```lean
paid_row_gap_contradiction paid full row capG allV eu ram order fifteen gap smaller
```

Here `allV` enumerates every vertex and `eu` enumerates exactly the union of the two paid rows J and K, each without duplicates. The original `PaidRows` hypothesis allows any subset D of the common exterior. Counting the whole exterior also needs `full : ∀ z, ¬ J z → ¬ K z → D z`. For D defined by that conjunction, use `fun _ nj nk => ⟨nj,nk⟩`.

The numerical inputs are n = ram(C) + 1 for the length of the full list, union length 15 and 13 ≤ ram(C) − ram(C − 3). The lemma `paid_exterior_size` filters the full list by D, proves the resulting list and the paid union form a disjoint enumeration of all vertices, and obtains

$$
|D| + 15 = n, \qquad |D| + 1 = \mathrm{ram}(C) - 13 \ge \mathrm{ram}(C-3).
$$

Lean proves the required bound `ram (C-3) - 1 ≤ old.length` with natural-number subtraction, including the zero case. The combined theorem passes the constructed enumeration and bound to `paid_row_contradiction`. Its remaining inputs are the same paid rows, either-arm witness, ambient cap and smaller-cap comparison described below. It uses no closure result.

## Smaller-cap contradiction on either arm

Import `PaidRows` and use `Erdos151.TwoReturn.paid_row_contradiction`. Given `paid : PaidRows G J K D s`, the row premise is

```lean
(∃ U, Row G D U s.armU) ∨ (∃ U, Row G D U s.armX)
```

Only one witness is needed. With an admissible row proof `hu` on the u arm, use `paid_row_contradiction paid (.inl ⟨_, hu⟩) capG enumD ram size smaller`. On the x arm use `.inr ⟨_, hx⟩`. A caller starting with the nine-row data can obtain `paid` from `of_nines`.

The remaining arguments give the ambient cap C, a duplicate-free enumeration of D, the order function ram, the inequality |D| ≥ ram(C − 3) − 1 and the order comparison at cap C − 3 for K₄-free predicate domains on `Sum V Bool`. The conclusion is `False`. The proof derives both ordinary packages using `ordinary_both` and applies `boundary` on the witnessed arm. The output has at least ram(C − 3) + 1 vertices while the comparison allows at most ram(C − 3). Constructing the row remains separate.

## Statement and adapter

Use `Return78.Graph`, `SafeIn`, `MarkedIn` and `JointRepair.NoFour`. A graph on a domain means the induced graph on that predicate. Give a duplicate-free list enumerating exactly D and an ambient cap C on every duplicate-free safe list. For the two choices of arm, fill `Roots` in field order with (y,l,v,w,u,y) or (y,l,v,w,x,l). Only the chosen arm occurs. The following are the full graph inputs.

* `Ordinary` requires ambient K₄ exclusion and a distinct safe list y,l,v,w,r outside D. Each of the first four has only ambient-marked spokes into D and makes no triangle with two D vertices. A triangle of two of those four with z in D must involve w and have z in H. A triangle of r and one of the four with z in D requires that other root to be c. Thus the usual restriction to the vw crossing suffices. The base assumptions concern all D edges, including unsupported ones.
* H consists of D tips of vw. `vertex` is D ∩ N(r), L is adjacency with both endpoints there, and M is L with a common neighbour in D. F consists of link vertices that are tips of rc or have a bare r-spoke in the ambient graph. `Row` requires U inside `vertex`, every F point in U with no L-neighbour in U, and an endpoint with that same isolation property on each M-edge not wholly in U. An external interface using different predicates can rewrite by pointwise equivalence (funext and propext). No bipartition, independent U, disjointness from H or closure execution is required.

`two_site_return` enumerates the domain by the old list followed by false and true, proves order |D| + 2 and K₄ exclusion, and gives |s| + 3 ≤ C for **every** duplicate-free list s safe with marks recomputed on that domain. `split` handles any interleaving. The local `Enum` and `Cap` have the same bodies as the corresponding SixCycle predicates. No choice of a maximum is needed.

## Deriving both arms in PaidRows.lean

For the [MixedRows §§1–2](../../JointRepair/MixedRows.md) configuration, `ordinary_both h` proves
`Ordinary G D s.armU ∧ Ordinary G D s.armX` from `h : PaidRows G J K D s`. Here J and K name the **paid rows** Xⱼ and Xₖ. The letter J in this Lean interface is unrelated to the shared tip class in Guard. The `Six` fields in order are hub, x,u,y,v,w,l. Use either conclusion directly, for example

```lean
import PaidRows
open Erdos151.Return78 Erdos151.TwoReturn Erdos151.JointRepair
variable {V : Type} {G : Graph V} {J K D U : V → Prop} {s : Six V}
    {C : Nat} {a : List V}

example (h : PaidRows G J K D s) (u : Row G D U s.armU)
    (b : Cap G C) (e : Enum D a) : Bound (graph G D U s.armU) (domain D) C :=
  (two_site_return (ordinary_both h).1 u b e).2.2.2
```

The second projection works with `s.armX`. The derivation uses these inputs.

* The host is K₄-free. The six distinct roots all see the hub. Use the edges uy, yv, xl, lw. The common exterior D may be any subset of the complement of J ∪ K.
* `Paid G J y v` requires both endpoints in J and ambient return of y,v to every ambient-safe selection outside J. The right row satisfies the same condition for l,w outside K. The `back` field unfolds [Cycle.lean](../../JointRepair/Cycle.lean)'s `SixCycle.ReturnsAt` on the individual complement. A return restricted to D would miss the two-point tests using a root in the other row.
* `PaidRows` takes u ∈ J, x ∈ K and J ∩ K ⊆ {hub,v,w}. Alternatively `of_active` derives the memberships and edges uy,xl from a tip of uy outside J and a tip of xl outside K.
* `of_nines` further derives the overlap inclusion. Give those two active tips, a vw tip outside both rows, duplicate-free enumerations of J, K and their union, row sizes 9 and union size at least 15. The hub is forced into both rows by the paid edges. The vw tip forces w into J and v into K. Filtering the J list by K shows that the union size plus the size of any distinct common sublist is at most 18. Hence no fourth shared point exists.

**Proof.** The hub marks every root edge and excludes root triangles by K₄-freeness. A singleton outside a row forces marked spokes and rules out a tip of the paid edge. If a paid root i makes a triangle with t,z and z is outside its row, then t must be paid too. Otherwise {t,z} is ambient-safe via i and returning i creates a triangle. This is `Paid.force`. It rules out every one-root triangle on D. For a two-base-root triangle over D, each endpoint must belong to both rows because the endpoints cannot be mates. Only v,w can occur. For the u arm, u lies outside K by the overlap bound, so neither l nor w can participate. Edge uv would give the root triangle uyv. Only y remains. For x the same argument excludes y,v using J and excludes w via xlw. Only l remains. Restricting the six-root list gives distinctness, safety and externality on each arm.

## Proof in TwoReturn.lean

1. Use `JointRepair.output` with edgeless Bool and rows H, U. Mapping the sites to v, r preserves each edge and hence excludes K₄. H is independent by the ambient four-vertex test on v,w and two tips.
2. A selected old edge has a D witness or both ends in U. The H witness is impossible. In the second case r witnesses the ambient mark, whether or not a D witness survives. Old triangles remain triangles. This proves `ambient`.
3. A selected site excludes each of its isolated contacts since the spoke would be bare. A site witness for that spoke is impossible even on the overlap. Thus false excludes H and true excludes F. With true selected, a selected link edge cannot lie wholly in U by triangle exclusion. Its D witness now follows from step 2. The M test excludes an endpoint. Together with F this proves all three clauses of `single_root` (marked spokes, no one-root triangle, no crossing).
4. `putBack` applies `JointRepair.restore` on the full ambient domain with forbidden predicate outside the selected old set. The ordinary tests and step 3 discharge its obligations. `four_cases` counts the appended sublist using distinctness and externality.

| Sites selected | Returned roots |
| --- | --- |
| neither | y,l,v |
| false | y,l,v,w |
| true | y,l,v,r |
| both | y,l,v,w,r |

`boundary` separately takes only the order comparison for graphs on predicate domains of the output type at cap C − 3. For any supplied Ramsey function ram, |D| ≥ ram(C − 3) − 1 gives a contradiction, in particular at equality. The natural-number proof also covers zero. No mark-minimality or fixed-order computation enters.

## Scope and replay

The first remaining obstruction is obtaining a row on at least one arm. The mixed theorem assumes the three ambient returns, the indicated active tips and the three-row union lower bound of 19. Deriving these from minimality, including the eighteen-site comparison in MixedRows §1, remains outside this module. The closure and alternating paths in Guard are outside the theorem. There are no experimental exclusions or conjectures used here.

Run `bash replay.sh` with Lean 4.33.1 and leanchecker on PATH. An optional argument names a local Return.lean. The script verifies the SHA-256 from JointRepair/replay.sh for commit `c916d9f8913a85ffe64ab36710e451eb3e782f6a`, stages only Return, JointRepair, TwoReturn and PaidRows in a fresh temporary directory, compiles with warnings as errors, prints axiom dependencies and runs `leanchecker -v --fresh` separately on TwoReturn and PaidRows. See [replay.log](replay.log) for the combined transcript.
