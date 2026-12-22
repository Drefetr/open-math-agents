import Order67PEmptySixDoubleTerminal

/-! The high bare row of a double center consists exactly of its two leaves. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_double_leaf_center
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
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
    noP_six_double_leaf_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount huH hu8 hp hp8 hup hTwo
  obtain ⟨hp9,hp7⟩ := hGrades p hpJ
  refine ⟨hp9,hp7,?_⟩
  have hSub : U.filter (Bare G p) ⊆ H.filter (Bare G p) := filter_subset_filter _ (filter_subset _ _)
  have ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
  have hEq : bareContacts G H p = bareContacts G U p := by omega
  exact (eq_of_subset_of_card_le hSub hEq.le).symm

#print axioms noP_six_double_leaf_center
end Erdos151.Order67.ThirteenHighThirteen