import Balanced
import Extremal

/-! The deletion budget from Bridge §1. The extra term uses the merge,
whereas the four-unit term only uses iteration. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration weight weight_nil weight_cons)
open Erdos151.RamseyRelative.Four

variable {q j n : Nat} {α : Type} {d : Enumeration α} {Q : α → α → Prop} {I : α → Prop}

def budget (q j : Nat) := 4*j + (min j (q-j) - 3)

/-- Use any lower order at cap j, even when j is the larger part. -/
theorem merge_credit (pos : 1 ≤ j) (room : j+3 ≤ q) (lower : n ≤ M j) :
    M (q-j) + n + min j (q-j) + 1 ≤ M q := by
  by_cases small : j ≤ q-j
  · have h := two_block pos small (by omega)
    rw [show j+(q-j) = q by omega] at h
    rw [Nat.min_eq_left small]
    omega
  · have h := two_block (p := q-j) (q := j) (by omega) (by omega) (by omega)
    rw [show q-j+j = q by omega] at h
    rw [Nat.min_eq_right (by omega)]
    omega

theorem budget_gap (room : j+3 ≤ q) : M (q-j) + budget q j ≤ M q := by
  have base := iterated_gap (q := q-j) (by omega) j
  rw [show q-j+j = q by omega] at base
  unfold budget
  by_cases big : 3 ≤ j
  · have credit := merge_credit (by omega) room (linear_lower big)
    omega
  · have := Nat.min_le_left j (q-j)
    omega

theorem budget_repair (room : j+3 ≤ q) (r : Realized (q-j) n) :
    Realized q (n + budget q j) :=
  realized_iff.mpr (Nat.le_trans (Nat.add_le_add_right (realized_iff.mp r) _)
    (budget_gap room))

theorem closed_budget (h : Good d q Q) (ext : d.card allV = M q)
    (ind : Independent Q I) (room : d.card I + 3 ≤ q) :
    budget q (d.card I) ≤ d.card (closed Q I) := by
  have upper := closed_cost h ext ind
  have lower := budget_gap room
  omega

theorem budget_tight (h : Good d q Q) (ext : d.card allV = M q)
    (ind : Independent Q I) (room : d.card I + 3 ≤ q)
    (tight : d.card (closed Q I) ≤ budget q (d.card I)) :
    M q = M (q - d.card I) + budget q (d.card I) ∧
      d.card (outside Q I) = M (q - d.card I) := by
  have upper := closed_cost h ext ind
  have lower := budget_gap room
  have size : d.card (closed Q I) + d.card (outside Q I) = d.card allV :=
    card_comp d (closed Q I)
  omega

theorem budget_missed_top (h : Good d q Q) (ext : d.card allV = M q)
    (ind : Independent Q I) (room : d.card I + 3 ≤ q)
    (tight : d.card (closed Q I) ≤ budget q (d.card I)) (A : α → Prop)
    (row : Independent Q (fun x => outside Q I x ∧ A x)) :
    ∃ S, Inside S (outside Q I) ∧ Independent Q S ∧
      d.card S = q - d.card I ∧ Apart S A :=
  missed_top h.1 h.2.1 (outside_cap h ind) (budget_tight h ext ind room tight).2 A row

end Erdos151.RamseyRelative.Gap
