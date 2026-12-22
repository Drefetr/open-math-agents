import Order67TwelveHighElevenSupportScreenDataCore
import Mathlib.Tactic.FinCases

/-! Kernel checks for the crossing-shape relabelings. -/
namespace Erdos151.Order67.TwelveHighEleven.SupportScreen

open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedHeavy {small : Bool} {r : Fin 32} (hr : r = 3 ∨ r = 5 ∨ r = 6) :
    checkCrossingChunk small r = true := by
  apply checkCrossingChunk_of_subchunks
  intro s
  rcases hr with rfl | rfl | rfl <;> cases small <;> fin_cases s <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem checkedCrossingChunks : ∀ small r, checkCrossingChunk small r = true := by
  intro small r
  cases small <;> fin_cases r <;>
    first
    | exact checkedHeavy (Or.inl rfl)
    | exact checkedHeavy (Or.inr (Or.inl rfl))
    | exact checkedHeavy (Or.inr (Or.inr rfl))
    | decide +kernel

theorem crossing_shape_coverage (rows : Fin 7 → Nat) (small : Bool)
    (hSorted : Monotone rows) (hRange : ∀ w, rows w < 32)
    (hRow : ∀ w, 2 ≤ (List.finRange 5).countP (fun i => (rows w).testBit i.val) ∧
      (List.finRange 5).countP (fun i => (rows w).testBit i.val) ≤ 3)
    (hCols : ∀ i, (univ.filter fun w => (rows w).testBit i.val = true).card = modeCounts small i) :
    ∃ r < canonicalRows.length, ∃ (p : Equiv.Perm (Fin 5)) (q : Equiv.Perm (Fin 7)),
      ∀ (i : Fin 5) (w : Fin 7), crossBit r i.val w.val = (rows (q w)).testBit (p i).val :=
  crossing_shape_coverage_of_chunks checkedCrossingChunks rows small hSorted hRange hRow hCols

#print axioms crossing_shape_coverage

end Erdos151.Order67.TwelveHighEleven.SupportScreen
