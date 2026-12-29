import ReturnThree
import DegreeBound
import FourDegrees

/-! Consequences of the three-step increment. The construction itself
is only imported by Audit69, where the gap parameter is discharged. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration)
open Erdos151.RamseyRelative.Components (BothRows)

variable {p q C j n r : Nat} {α : Type} {d : Enumeration α}
  {G H Q : α → α → Prop} {D F X I : α → Prop}

/-- Apply the new step on maxima, then take zero, one or two ordinary steps. -/
theorem iterated_thirteen_of_gap (gap : ∀ q : Nat, 3 ≤ q → M q + 13 ≤ M (q+3))
    (hq : 3 ≤ q) (j : Nat) : M q + 4*j + j/3 ≤ M (q+j) := by
  have blocks (k : Nat) : M q + 13*k ≤ M (q+3*k) := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      have step := gap (q+3*k) (by omega)
      rw [show q+3*Nat.succ k = q+3*k+3 by omega]
      omega
  have bulk := blocks (j/3)
  have tail := iterated_gap (q := q+3*(j/3)) (by omega) (j%3)
  have splitJ := Nat.mod_add_div j 3
  rw [show q+3*(j/3)+j%3 = q+j by omega] at tail
  omega

theorem two_block_triples (gap : ∀ q : Nat, 3 ≤ q → M q + 13 ≤ M (q+3))
    (hp : 1 ≤ p) (pq : p ≤ q) (hq : 3 ≤ q) (j : Nat) :
    M p + M q + p + 1 + 4*j + j/3 ≤ M (p+q+j) := by
  have first := two_block hp pq hq
  have rest := iterated_thirteen_of_gap gap (q := p+q) (by omega) j
  omega

def tripleBudget (C j : Nat) := max (strongBudget C j) (4*j + j/3)

theorem triple_budget_gap (gap : ∀ q : Nat, 3 ≤ q → M q + 13 ≤ M (q+3))
    (room : j+3 ≤ C) : M (C-j) + tripleBudget C j ≤ M C := by
  have old := strong_gap room
  have improved := iterated_thirteen_of_gap gap (q := C-j) (by omega) j
  rw [show C-j+j = C by omega] at improved
  unfold tripleBudget
  omega

theorem triple_repair (gap : ∀ q : Nat, 3 ≤ q → M q + 13 ≤ M (q+3))
    (room : j+3 ≤ C) (old : Realized (C-j) r) (cost : n ≤ r + tripleBudget C j) :
    Realized C n := by
  have bound := realized_iff.mp old
  have jump := triple_budget_gap gap room
  exact realized_iff.mpr (by omega)

/-- The same cover test for an arbitrary number of independent roots. -/
theorem return_budget (gap : ∀ q : Nat, 3 ≤ q → M q + 13 ≤ M (q+3))
    (g : Host G) (s : Side G H F) (cap : ∀ U, Safe G U → d.card U ≤ C)
    (roots : Independent G D) (part : ∀ z, F z ↔ ¬ D z) (cov : RootCover G H D F X)
    (room : d.card D + 3 ≤ C) (cost : d.card D + d.card X ≤ tripleBudget C (d.card D)) :
    Realized C (d.card allV) := by
  obtain ⟨old, count⟩ := return_restriction g s cap roots part cov
  exact triple_repair gap room old (by omega)

theorem triple_closed (gap : ∀ q : Nat, 3 ≤ q → M q + 13 ≤ M (q+3))
    (h : Good d C Q) (ext : d.card allV = M C) (ind : Independent Q I)
    (room : d.card I + 3 ≤ C) : tripleBudget C (d.card I) ≤ d.card (closed Q I) := by
  have loss := closed_cost h ext ind
  have jump := triple_budget_gap gap room
  omega

theorem closed_three (gap : ∀ q : Nat, 3 ≤ q → M q + 13 ≤ M (q+3))
    (h : Good d C Q) (ext : d.card allV = M C) (hC : 6 ≤ C)
    (ind : Independent Q I) (size : d.card I = 3) : 13 ≤ d.card (closed Q I) := by
  have bound := triple_closed gap h ext ind (by omega)
  rw [size, tripleBudget] at bound
  omega

/-- Applying the degree sum form of closed_cost also describes equality. -/
theorem degree_sum_three (gap : ∀ q : Nat, 3 ≤ q → M q + 13 ≤ M (q+3))
    (h : Good d C Q) (ext : d.card allV = M C) (hC : 6 ≤ C)
    (v : Fin 3 → α) (inj : Function.Injective v) (ind : ∀ i j, ¬ Q (v i) (v j)) :
    let s := d.card (Q (v 0)) + d.card (Q (v 1)) + d.card (Q (v 2))
    10 ≤ s ∧ (s = 10 → ∀ i j, i ≠ j → Apart (DegreeThree.Insert (v i) (Q (v i)))
      (DegreeThree.Insert (v j) (Q (v j)))) := by
  have loss := gap (C-3) (by omega)
  rw [show C-3+3 = C by omega] at loss
  have bound := independent_degree_sum h ext (indices 3) v inj ind
  have labels : (indices 3).labels = [0, 1, 2] := by decide
  simp only [card_indices, labels, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at bound
  obtain ⟨lower, tight⟩ := bound
  exact ⟨by omega, fun eq => tight (by omega)⟩

theorem independent_cubic_bound_of_gap (gap : ∀ q : Nat, 3 ≤ q → M q + 13 ≤ M (q+3))
    (h : Good d C Q) (ext : d.card allV = M C) (hC : 6 ≤ C)
    (sub : Inside I (cubic d Q)) (ind : Independent Q I) : d.card I ≤ 2 := by
  apply Nat.le_of_not_gt
  intro many
  obtain ⟨v, inj, mem⟩ := index_set (k := 3) many
  have lb := (degree_sum_three gap h ext hC v inj
    (fun i j => ind _ _ (mem i) (mem j))).1
  have deg (i : Fin 3) : d.card (Q (v i)) = 3 := sub _ (mem i)
  have a := deg 0
  have b := deg 1
  have c := deg 2
  omega

/-- By the two-point closed bound, two cubic labels cannot share a neighbour. -/
theorem cubic_row_bound (h : Good d C Q) (ext : d.card allV = M C)
    (hC : 5 ≤ C) (x : α) : d.card (fun y => cubic d Q y ∧ Q x y) ≤ 1 := by
  apply Nat.le_of_not_gt
  intro many
  obtain ⟨f, inj, mem⟩ := index_set (k := 2) many
  have ne : f 0 ≠ f 1 := fun eq => (show (0 : Fin 2) ≠ 1 by decide) (inj eq)
  have lb := common_neighbour h ext hC ne (h.1.symm _ _ (mem 0).2) (h.1.symm _ _ (mem 1).2)
  have a : d.card (Q (f 0)) = 3 := (mem 0).1
  have b : d.card (Q (f 1)) = 3 := (mem 1).1
  omega

private def occupied (d : Enumeration α) (Q : α → α → Prop) (S : α → Prop) (y : α) :=
  cubic d Q y ∧ closed Q S y

-- Adapt the greedy choice of 59/DegreeBound to arbitrary k.
-- Only the number of blocked cubic labels needs to be carried.
private theorem pack_cubics (h : Good d C Q) (ext : d.card allV = M C) (hC : 5 ≤ C)
    (k : Nat) (many : 2*k ≤ d.card (cubic d Q) + 1) :
    ∃ S, Inside S (cubic d Q) ∧ Independent Q S ∧ d.card S = k ∧
      d.card (occupied d Q S) ≤ 2*k := by
  induction k with
  | zero =>
    let E : α → Prop := fun _ => False
    have eq : occupied d Q E = E := by funext x; simp [occupied, E, closed]
    refine ⟨E, fun _ e => e.elim, fun _ _ e => e.elim, card_empty d, ?_⟩
    rw [eq]
    exact Nat.le_of_eq (card_empty d)
  | succ k ih =>
    obtain ⟨S, sub, ind, size, used⟩ := ih (by omega)
    have fresh : ∃ x, cubic d Q x ∧ ¬ closed Q S x := by
      apply Classical.byContradiction
      intro none
      have ub := d.mono (cubic d Q) (occupied d Q S)
        (fun x cx => ⟨cx, Classical.byContradiction (fun free => none ⟨x, cx, free⟩)⟩)
      omega
    obtain ⟨x, deg, free⟩ := fresh
    let T := DegreeThree.Insert x S
    have ins : Inside T (cubic d Q) := by
      rintro y (rfl|sy)
      · exact deg
      · exact sub y sy
    refine ⟨T, ins, ind_insert h.1.symm x (h.1.irr _) ind
      (fun y sy xy => free (.inr ⟨y, sy, h.1.symm _ _ xy⟩)), ?_, ?_⟩
    · exact (d.counts x S (fun sx => free (.inl sx))).trans (congrArg Nat.succ size)
    · let N := fun y => cubic d Q y ∧ Q x y
      have cover : Inside (occupied d Q T)
          (BothRows (DegreeThree.Insert x N) (occupied d Q S)) := by
        intro y b
        rcases b.2 with (e|sy)|⟨z, (e|sz), zy⟩
        · exact .inl (.inl e)
        · exact .inr ⟨b.1, .inl sy⟩
        · exact .inl (.inr ⟨b.1, e ▸ zy⟩)
        · exact .inr ⟨b.1, .inr ⟨z, sz, zy⟩⟩
      have sum := Nat.le_trans (d.mono _ _ cover) (d.union_le _ _)
      have one := card_insert_le d x N
      have two : d.card N ≤ 1 := cubic_row_bound h ext hC x
      omega

theorem at_most_four_cubic_of_gap (gap : ∀ q : Nat, 3 ≤ q → M q + 13 ≤ M (q+3))
    (h : Good d C Q) (ext : d.card allV = M C) (hC : 6 ≤ C) :
    d.card (cubic d Q) ≤ 4 := by
  apply Nat.le_of_not_gt
  intro many
  obtain ⟨S, sub, ind, size, _⟩ := pack_cubics h ext (by omega) 3 (by omega)
  have ub := independent_cubic_bound_of_gap gap h ext hC sub ind
  omega

/-- At a last step of four, deleting a four-point hit in the preceding
extremizer forces another step of four. The next step back costs at least
five. Degrees in the last conclusion are measured inside the complement. -/
theorem preceding_hit_of_gap (gap : ∀ q : Nat, 3 ≤ q → M q + 13 ≤ M (q+3))
    (hC : 8 ≤ C) (step : M C = M (C-1) + 4)
    (h : Good d (C-1) Q) (ext : d.card allV = M (C-1))
    (size : d.card D = 4) (hit : Hits Q d.card (C-1) allV D) :
    Capped Q d.card (C-2) (fun y => ¬ D y) ∧
    d.card (fun y => ¬ D y) = M (C-2) ∧
    M (C-3) + 5 ≤ M (C-2) ∧ M (C-4) + 10 ≤ M (C-2) ∧
    ∀ x, ¬ D x → 4 ≤ d.card (fun y => ¬ D y ∧ Q x y) := by
  let T := fun y => ¬ D y
  have cap : Capped Q d.card (C-2) T := by
    intro I sub ind
    have loss := hit_loss h.2.2 hit (fun _ _ => trivial) ind (fun x ix => sub x ix)
    omega
  have ub := realized_iff.mp (realized_subset h.1 h.2.1 cap)
  have splitD : d.card D + d.card T = d.card allV := card_comp d D
  have lower := ramsey_gap (q := C-2) (by omega)
  rw [show C-2+1 = C-1 by omega] at lower
  have order : d.card T = M (C-2) := by omega
  have jump := gap (C-3) (by omega)
  rw [show C-3+3 = C by omega] at jump
  have five : M (C-3) + 5 ≤ M (C-2) := by omega
  have large := gap_four hC
  refine ⟨cap, order, five, by omega, ?_⟩
  intro x hx
  let N := fun y => T y ∧ Q x y
  let B := DegreeThree.Insert x N
  let R := fun y => T y ∧ ¬ B y
  have count : d.card B = d.card N + 1 := d.counts x N (fun a => h.1.irr x a.2)
  have residual : Capped Q d.card (C-3) R := by
    intro I sub ind
    have bound := cap (DegreeThree.Insert x I)
      (by rintro y (rfl | hy); exact hx; exact (sub y hy).1)
      (ind_insert h.1.symm x (h.1.irr x) ind
        (fun y hy xy => (sub y hy).2 (.inr ⟨(sub y hy).1, xy⟩)))
    rw [d.counts x I (fun a => (sub x a).2 (.inl rfl))] at bound
    omega
  have rem := realized_iff.mp (realized_subset h.1 h.2.1 residual)
  have cover : d.card T ≤ d.card B + d.card R := by
    refine Nat.le_trans (d.mono T _ ?_) (d.union_le B R)
    intro y hy
    by_cases by' : B y
    · exact .inl by'
    · exact .inr ⟨hy, by'⟩
  change 4 ≤ d.card N
  omega

theorem preceding_incidence (gap : ∀ q : Nat, 3 ≤ q → M q + 13 ≤ M (q+3))
    (hC : 8 ≤ C) (step : M C = M (C-1) + 4)
    (h : Good d (C-1) Q) (ext : d.card allV = M (C-1))
    (size : d.card D = 4) (hit : Hits Q d.card (C-1) allV D) :
    Inside (cubic d Q) D ∧ ∀ x, ¬ D x → d.card (Q x) = 4 → Apart (Q x) D := by
  have lower := (preceding_hit_of_gap gap hC step h ext size hit).2.2.2.2
  constructor
  · intro x cx
    apply Classical.byContradiction
    intro hx
    have lo := lower x hx
    have hi := d.mono (fun y => ¬ D y ∧ Q x y) (Q x) (fun _ a => a.2)
    unfold cubic at cx
    omega
  · intro x hx deg y xy dy
    let N := fun z => ¬ D z ∧ Q x z
    have lo : 4 ≤ d.card N := lower x hx
    have hi := d.mono (DegreeThree.Insert y N) (Q x) (by
      rintro z (rfl|hz)
      · exact xy
      · exact hz.2)
    rw [d.counts y N (fun a => a.1 dy)] at hi
    omega

/-- The closed neighbourhood of any cubic vertex is itself a four-point
hit. Thus all distinct cubic vertices are adjacent in the preceding graph. -/
theorem preceding_cubics (gap : ∀ q : Nat, 3 ≤ q → M q + 13 ≤ M (q+3))
    (hC : 8 ≤ C) (step : M C = M (C-1) + 4)
    (h : Good d (C-1) Q) (ext : d.card allV = M (C-1)) :
    (∀ x y, cubic d Q x → cubic d Q y → x ≠ y → Q x y) ∧ d.card (cubic d Q) ≤ 2 := by
  have clique : ∀ x y, cubic d Q x → cubic d Q y → x ≠ y → Q x y := by
    intro x y cx cy ne
    let D := DegreeThree.Insert x (Q x)
    have size : d.card D = 4 := by
      unfold cubic at cx
      exact (d.counts x (Q x) (h.1.irr x)).trans (congrArg Nat.succ cx)
    have hit : Hits Q d.card (C-1) allV D := by
      intro I _ ind top
      apply Classical.byContradiction
      intro miss
      have add := ind_insert h.1.symm x (h.1.irr x) ind
        (fun z iz xz => miss ⟨z, iz, .inr xz⟩)
      have bound := h.2.2 _ (fun _ _ => trivial) add
      rw [d.counts x I (fun a => miss ⟨x, a, .inl rfl⟩), top] at bound
      omega
    have mem : y = x ∨ Q x y := (preceding_incidence gap hC step h ext size hit).1 y cy
    exact Or.elim mem (fun e => False.elim (ne e.symm)) (fun e => e)
  refine ⟨clique, ?_⟩
  apply Nat.le_of_not_gt
  intro many
  obtain ⟨f, inj, mem⟩ := index_set (k := 3) many
  have edge (i j : Fin 3) (ne : i ≠ j) : Q (f i) (f j) :=
    clique _ _ (mem i) (mem j) (fun eq => ne (inj eq))
  exact h.2.1 (f 0) (f 1) (f 2) trivial trivial trivial (edge 0 1 (by decide))
    (edge 1 2 (by decide)) (edge 2 0 (by decide))

end Erdos151.RamseyRelative.Gap
