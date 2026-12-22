import Order67ThirteenHighTenSelectedMateDeltaFiveSelectedOmittedMarkMateRound4
/-! Two known successor contacts exhaust a vertex with contact cap two. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)}
open Classical in
theorem thirteen_ten_two_contacts_exhaust_successor_round4
    {J : Finset (Fin 67)} {u s p : Fin 67}
    (hsJ : s ∈ J) (hpJ : p ∈ J) (hsp : s ≠ p)
    (hus : Bare G u s) (hup : Bare G u p)
    (hCap : bareContacts G J u ≤ 2) :
    J.filter (Bare G u) = {s,p} := by
  let B := J.filter (Bare G u)
  have hsub : ({s,p} : Finset (Fin 67)) ⊆ B := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact mem_filter.mpr ⟨ hsJ,hus⟩
    · exact mem_filter.mpr ⟨ hpJ,hup⟩
  have hcard : ({s,p} : Finset (Fin 67)).card = 2 := by simp [hsp]
  have hb : B.card ≤ 2 := hCap
  exact (eq_of_subset_of_card_le hsub (by omega)).symm
#print axioms thirteen_ten_two_contacts_exhaust_successor_round4
end
end Erdos151.Order67.ElevenHighThirteen
