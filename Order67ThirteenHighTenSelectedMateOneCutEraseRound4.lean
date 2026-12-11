import Order67ThirteenHighTenSelectedMateSelectedCutEraseRound4
/-! Single-vertex erasure preserves or removes exactly one contact. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)}
open Classical in
theorem thirteen_ten_erase_one_contact_exact_round4
    {T : Finset (Fin 67)} {p q : Fin 67} (hpT : p ∈ T) :
    bareContacts G (T.erase p) q + (if Bare G q p then 1 else 0) = bareContacts G T q := by
  let P := T.filter (Bare G q)
  have hEq : (T.erase p).filter (Bare G q) = P.erase p := by
    ext a
    simp only [mem_filter,mem_erase,P]
    tauto
  change ((T.erase p).filter (Bare G q)).card + (if Bare G q p then 1 else 0) = P.card
  rw [hEq]
  by_cases hpBare : Bare G q p
  · have hpP : p ∈ P := mem_filter.mpr ⟨hpT,hpBare⟩
    rw [card_erase_of_mem hpP]
    simp only [hpBare,if_true]
    have hh : 0 < P.card := card_pos.mpr ⟨p,hpP⟩
    omega
  · have hpP : p ∉ P := by intro h; exact hpBare (mem_filter.mp h).2
    rw [erase_eq_of_notMem hpP]
    simp [hpBare]

#print axioms thirteen_ten_erase_one_contact_exact_round4
end
end Erdos151.Order67.ElevenHighThirteen
