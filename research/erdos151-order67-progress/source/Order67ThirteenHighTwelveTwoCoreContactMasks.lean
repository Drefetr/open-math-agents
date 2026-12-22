import Order67ThirteenHighTwelveIndexedCutSelectedContacts

/-! In a two-core cut, the row masks 0,1,2,3 have degrees 0,1,1,2. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open scoped Classical

theorem two_core_selected_degree (B : SimpleGraph (Fin 2)) (m : Fin 11 → Nat)
    (j : Fin 11) (hb : m j < 4) :
    contacts (indexedCut (by decide : 2+11=13) B m) univ (insideLabel (by decide : 2+11=13) j) =
      if m j = 3 then 2 else if m j = 0 then 0 else 1 := by
  rw [indexed_cut_selected_contacts]
  have hc : m j = 0 ∨ m j = 1 ∨ m j = 2 ∨ m j = 3 := by omega
  rcases hc with h | h | h | h <;> rw [h] <;> decide

theorem two_core_selected_leaf_iff (B : SimpleGraph (Fin 2)) (m : Fin 11 → Nat)
    (j : Fin 11) (hb : m j < 4) :
    contacts (indexedCut (by decide : 2+11=13) B m) univ (insideLabel (by decide : 2+11=13) j) = 1 ↔
      m j = 1 ∨ m j = 2 := by
  rw [two_core_selected_degree B m j hb]
  by_cases h3 : m j = 3 <;> by_cases h0 : m j = 0 <;> simp [h3,h0] <;> omega

theorem two_core_selected_special_iff (B : SimpleGraph (Fin 2)) (m : Fin 11 → Nat)
    (j : Fin 11) (hb : m j < 4) :
    2 ≤ contacts (indexedCut (by decide : 2+11=13) B m) univ (insideLabel (by decide : 2+11=13) j) ↔
      m j = 3 := by
  rw [two_core_selected_degree B m j hb]
  by_cases h3 : m j = 3 <;> by_cases h0 : m j = 0 <;> simp [h3,h0] <;> omega

#print axioms two_core_selected_degree
#print axioms two_core_selected_leaf_iff
#print axioms two_core_selected_special_iff
end Erdos151.Order67.RankTwelveSupport
