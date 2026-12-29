import Circulants
import Budget

/-! Strengthened deletion budgets. The four-point comparison propagates
each explicit order before the two-block comparison is applied. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration weight weight_nil weight_cons)

variable {C j r n : Nat}

/-- Used only at ranks at least four. -/
def seedOrder (j : Nat) := if 8 ≤ j then 35 + 4*(j-8) else 13 + 4*(j-4)

theorem seed_lower (hj : 4 ≤ j) : seedOrder j ≤ M j := by
  unfold seedOrder
  split
  · have lb := iterated_gap (q := 8) (by decide) (j-8)
    rw [show 8+(j-8) = j by omega] at lb
    have := thirtyFive_lower
    omega
  · have lb := iterated_gap (q := 4) (by decide) (j-4)
    rw [show 4+(j-4) = j by omega] at lb
    have := thirteen_lower
    omega

def strongBudget (C j : Nat) :=
  if 4 ≤ j then max (budget C j) (seedOrder j + min j (C-j) + 1) else budget C j

theorem budget_le_strong (C j : Nat) : budget C j ≤ strongBudget C j := by
  unfold strongBudget
  split <;> omega

theorem strong_gap (room : j+3 ≤ C) : M (C-j) + strongBudget C j ≤ M C := by
  have basic := budget_gap room
  unfold strongBudget
  split
  · next large =>
      have extra := merge_credit (by omega) room (seed_lower large)
      omega
  · exact basic

theorem strong_middle (hj : 4 ≤ j) (small : j < 8) (room : j+3 ≤ C) :
    strongBudget C j = 4*j + min j (C-j) - 2 := by
  rw [strongBudget, if_pos hj, seedOrder, if_neg (Nat.not_le.mpr small), budget]
  omega

theorem strong_large (hj : 8 ≤ j) (C : Nat) :
    strongBudget C j = 4*j + min j (C-j) + 4 := by
  rw [strongBudget, if_pos (show 4 ≤ j by omega), seedOrder, if_pos hj, budget]
  omega

theorem strong_four (hC : 8 ≤ C) : strongBudget C 4 = 18 := by
  rw [strong_middle (by decide) (by decide) (by omega)]
  omega

theorem strong_eight (hC : 16 ≤ C) : strongBudget C 8 = 44 := by
  rw [strong_large (by decide)]
  omega

theorem gap_four (hC : 8 ≤ C) : M (C-4) + 18 ≤ M C := by
  rw [← strong_four hC]
  exact strong_gap (by omega)

theorem gap_eight (hC : 16 ≤ C) : M (C-8) + 44 ≤ M C := by
  rw [← strong_eight hC]
  exact strong_gap (by omega)

/-- Any requested order within the budget is realized, including exact payment. -/
theorem strong_repair (room : j+3 ≤ C) (old : Realized (C-j) r)
    (cost : n ≤ r + strongBudget C j) : Realized C n := by
  have := strong_gap room
  have := realized_iff.mp old
  exact realized_iff.mpr (by omega)

variable {α : Type} {d : Enumeration α} {Q : α → α → Prop} {I : α → Prop}

/-- At order M C + 1, missing the budget by just one forces an extremizer
and a missed top for every independent row in the actual smaller graph. -/
theorem one_short (room : j+3 ≤ C) (h : Good d (C-j) Q)
    (loss : d.card allV + (strongBudget C j + 1) = M C + 1) :
    M C = M (C-j) + strongBudget C j ∧ d.card allV = M (C-j) ∧
    ∀ A, Independent Q A → ∃ S, Independent Q S ∧ d.card S = C-j ∧ Apart S A := by
  have le : d.card allV ≤ M (C-j) := realized_iff.mp ⟨_, _, _, h, rfl⟩
  have := strong_gap room
  have ext : d.card allV = M (C-j) := by omega
  refine ⟨by omega, ext, ?_⟩
  intro A row
  obtain ⟨S, _, ind, card, avoid⟩ := missed_top h.1 h.2.1 h.2.2 ext A
    (fun x y ax ay => row x y ax.2 ay.2)
  exact ⟨S, ind, card, avoid⟩

theorem strong_closed (h : Good d C Q) (ext : d.card allV = M C)
    (ind : Independent Q I) (room : d.card I + 3 ≤ C) :
    strongBudget C (d.card I) ≤ d.card (closed Q I) := by
  have := closed_cost h ext ind
  have := strong_gap room
  omega

theorem strong_tight (h : Good d C Q) (ext : d.card allV = M C)
    (ind : Independent Q I) (room : d.card I + 3 ≤ C)
    (tight : d.card (closed Q I) ≤ strongBudget C (d.card I)) :
    M C = M (C - d.card I) + strongBudget C (d.card I) ∧
      d.card (outside Q I) = M (C - d.card I) := by
  have := closed_cost h ext ind
  have := strong_gap room
  have size : d.card (closed Q I) + d.card (outside Q I) = d.card allV :=
    card_comp d (closed Q I)
  omega

theorem strong_missed_top (h : Good d C Q) (ext : d.card allV = M C)
    (ind : Independent Q I) (room : d.card I + 3 ≤ C)
    (tight : d.card (closed Q I) ≤ strongBudget C (d.card I)) (A : α → Prop)
    (row : Independent Q (fun x => outside Q I x ∧ A x)) :
    ∃ S, Inside S (outside Q I) ∧ Independent Q S ∧
      d.card S = C - d.card I ∧ Apart S A :=
  missed_top h.1 h.2.1 (outside_cap h ind) (strong_tight h ext ind room tight).2 A row

end Erdos151.RamseyRelative.Gap
