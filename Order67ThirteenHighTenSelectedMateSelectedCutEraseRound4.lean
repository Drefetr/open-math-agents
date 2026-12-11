import Order67ThirteenHighTenSelectedMateSuccessorRootInsertionRound4
/-! Removing the mark and the distinguished selected high preserves the expected cut contacts. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)}
open Classical in
theorem thirteen_ten_erase_selected_mark_contact_exact_round4
    {T : Finset (Fin 67)} {w y q : Fin 67} (hyT : y ∈ T)
    (hWmiss : ¬ Bare G q w) :
    bareContacts G ((T.erase w).erase y) q + (if Bare G q y then 1 else 0) =
      bareContacts G T q := by
  let P := T.filter (Bare G q)
  have hwP : w ∉ P := by
    intro hw
    exact hWmiss (mem_filter.mp hw).2
  have hEq : ((T.erase w).erase y).filter (Bare G q) = P.erase y := by
    ext a
    simp only [mem_filter,mem_erase,P]
    by_cases haw : a = w
    · subst a
      simp [hWmiss]
    · simp [haw,and_assoc]
  change (((T.erase w).erase y).filter (Bare G q)).card + (if Bare G q y then 1 else 0) = P.card
  rw [hEq]
  by_cases hyBare : Bare G q y
  · have hyP : y ∈ P := mem_filter.mpr ⟨hyT,hyBare⟩
    rw [card_erase_of_mem hyP]
    simp only [hyBare,if_true]
    have hp : 0 < P.card := card_pos.mpr ⟨y,hyP⟩
    omega
  · have hyP : y ∉ P := by intro h; exact hyBare (mem_filter.mp h).2
    rw [erase_eq_of_notMem hyP]
    simp [hyBare]

#print axioms thirteen_ten_erase_selected_mark_contact_exact_round4
end
end Erdos151.Order67.ElevenHighThirteen
