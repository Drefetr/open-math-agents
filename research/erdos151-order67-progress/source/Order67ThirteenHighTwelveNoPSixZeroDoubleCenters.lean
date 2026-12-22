import Order67ThirteenHighTwelveNoPSixZeroDoubleTerminal

/-! The high bare row of a double center consists exactly of its two leaves. -/

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_six_zero_double_leaf_center
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hNoException : ∀ x ∈ H, spokes G H x = 8 → bareContacts G H x = 1)
    {p : Fin 67} (hp : p ∈ H) (hp8 : spokes G H p ≠ 8) :
    let U := H.filter fun y => spokes G H y = 8
    bareContacts G U p = 2 →
    bareDegree G p = 9 ∧ spokes G H p = 7 ∧
      H.filter (Bare G p) = U.filter (Bare G p) := by
  intro U hTwo
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < bareContacts G U p by omega)
  obtain ⟨huU,hpu⟩ := mem_filter.mp hu
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  have hup : Bare G u p := ⟨hpu.1.symm,fun ⟨x,hux,hpx⟩ => hpu.2 ⟨x,hpx,hux⟩⟩
  obtain ⟨J,_,hpJ,_,_,_,_,_,_,hGrades,_⟩ :=
    rank_twelve_no_p_six_zero_double_leaf_terminal ctx hH hAlpha hP hCount hNoException huH hu8 hp hp8 hup hTwo
  obtain ⟨hp9,hp7⟩ := hGrades p hpJ
  refine ⟨hp9,hp7,?_⟩
  have hSub : U.filter (Bare G p) ⊆ H.filter (Bare G p) := filter_subset_filter _ (filter_subset _ _)
  have ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
  rw [he] at hc
  have hEq : bareContacts G H p = bareContacts G U p := by omega
  exact (eq_of_subset_of_card_le hSub hEq.le).symm

#print axioms rank_twelve_no_p_six_zero_double_leaf_center
end Erdos151.Order67
