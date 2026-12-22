import Order67ThirteenHighTwelveEightTenComponentCoordinates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Take

/-! Flatten the component coordinates into consecutive integer blocks. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_eight_ten_component_index
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} :
    let P := eightTenHighs G H
    ∃ (k : ℕ) (size : Fin k → ℕ) (cycle : Fin k → Bool),
    ∃ e : (Σ c : Fin k, Fin (size c)) ≃ P,
      (∑ c : Fin k, size c) = P.card ∧
      (∀ c, 0 < size c) ∧ (∀ c, cycle c = true → 4 ≤ size c) ∧
      (∀ c (i j : Fin (size c)), i < j →
        (Bare G (e ⟨c,i⟩).val (e ⟨c,j⟩).val ↔
          j.val = i.val + 1 ∨ (cycle c = true ∧ i.val = 0 ∧ j.val + 1 = size c))) ∧
      (∀ c d (i : Fin (size c)) (j : Fin (size d)), c ≠ d → ¬ Bare G (e ⟨c,i⟩).val (e ⟨d,j⟩).val) := by
  intro P
  let κ := EightTenComponents G H
  let : Fintype κ := Fintype.ofFinite κ
  let b : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  obtain ⟨size,cycle,e,hPos,hLen,hAdj,hSep⟩ := rank_twelve_eight_ten_component_coordinates (G := G) (H := H)
  let f : (Σ c : Fin (Fintype.card κ), Fin (size (b c))) ≃ P := (Equiv.sigmaCongrLeft b).trans e
  have hCard : (∑ c : Fin (Fintype.card κ), size (b c)) = P.card := by
    rw [← Fintype.card_coe, ← Fintype.card_congr f, Fintype.card_sigma]
    simp only [Fintype.card_fin]
  exact ⟨Fintype.card κ, size ∘ b, cycle ∘ b, f, hCard,fun c => hPos (b c),fun c => hLen (b c),
    fun c i j => hAdj (b c) i j, fun c d i j hne => hSep (b c) (b d) i j (fun h => hne (b.injective h))⟩

theorem component_block_offset {k : ℕ} (size : Fin k → ℕ) (cycle : Fin k → Bool)
    (c : Fin k) (i : Fin (size c)) :
    ((finSigmaFinEquiv (n := size) ⟨c,i⟩).val) =
      (((List.ofFn (fun j => (size j,cycle j))).take c.val).map Prod.fst).sum + i.val := by
  rw [finSigmaFinEquiv_apply, ← Fin.ofFn_take_eq_take_ofFn c.isLt.le, List.map_ofFn, List.sum_ofFn]
  rfl

#print axioms rank_twelve_eight_ten_component_index
#print axioms component_block_offset
end Erdos151.Order67.RankTwelveCrossing
