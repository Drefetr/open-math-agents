import Order67ThirteenHighTenSelectedMateDeltaFiveRootSevenSuccessorRound4
/-! Exact contact changes under a one-vertex swap. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {J : Finset (Fin 67)} {b v t : Fin 67}
open Classical in
theorem thirteen_ten_swap_bare_contact_changes_round4
    (hbJ : b ∈ J) (hvJ : v ∉ J) :
    (Bare G t b → (¬ Bare G t v) →
      bareContacts G (insert v (J.erase b)) t + 1 = bareContacts G J t) ∧
    ((¬ Bare G t b) → Bare G t v →
      bareContacts G (insert v (J.erase b)) t = bareContacts G J t + 1) := by
  let P := J.filter (Bare G t)
  constructor
  · intro htb htv
    have hbP : b ∈ P := mem_filter.mpr ⟨ hbJ,htb⟩
    have heq : (insert v (J.erase b)).filter (Bare G t) = P.erase b := by
      ext q
      simp only [mem_filter,mem_insert,mem_erase,P]
      by_cases hqv : q = v
      · subst q; simp [htv]
      · simp [hqv,and_assoc]
    change ((insert v (J.erase b)).filter (Bare G t)).card + 1 = P.card
    rw [heq,card_erase_of_mem hbP]
    have hp : 0 < P.card := card_pos.mpr ⟨ b,hbP⟩
    omega
  · intro htb htv
    have hbP : b ∉ P := fun h => htb (mem_filter.mp h).2
    have hvP : v ∉ P := fun h => hvJ (mem_filter.mp h).1
    have heq : (insert v (J.erase b)).filter (Bare G t) = insert v P := by
      ext q
      simp only [mem_filter,mem_insert,mem_erase,P]
      by_cases hqv : q = v
      · subst q; simp [htv]
      · by_cases hqb : q = b
        · subst q; simp [htb,hqv]
        · simp [hqv,hqb,and_assoc]
    change ((insert v (J.erase b)).filter (Bare G t)).card = P.card + 1
    rw [heq,card_insert_of_notMem hvP]
#print axioms thirteen_ten_swap_bare_contact_changes_round4
end
end Erdos151.Order67.ElevenHighThirteen
