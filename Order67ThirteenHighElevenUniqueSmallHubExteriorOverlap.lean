import Order67ThirteenHighElevenUniqueSmallHubExteriorGeneralContacts
/-! Two independent exterior grade-ten highs share four old bare neighbours. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open Classical in
theorem rank_eleven_unique_small_hub_one_spoke_exterior_tens_overlap
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p x y : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp1 : spokes G H p = 1)
    (hUnique : ∀ z ∈ H, z ≠ p → bareDegree G z ≤ 10)
    (hWind : G.IsIndepSet (H \ insert p (H.filter (Bare G p)) : Finset (Fin 67)))
    (hxW : x ∈ H \ insert p (H.filter (Bare G p))) (hx10 : bareDegree G x = 10)
    (hyW : y ∈ H \ insert p (H.filter (Bare G p))) (hy10 : bareDegree G y = 10) :
    4 ≤ ((H.filter (Bare G x)) ∩ (H.filter (Bare G y))).card := by
  let D := (H.filter (Bare G p)).filter (fun z => spokes G H z ≠ 7)
  let X := H.filter (Bare G x)
  let Y := H.filter (Bare G y)
  obtain ⟨hxSub,hDcap,hx5⟩ := rank_eleven_unique_small_hub_independent_exterior_general_contacts
    c hH hAlpha hpH hp11 (by omega) hUnique hWind hxW
  obtain ⟨hySub,_,hy5⟩ := rank_eleven_unique_small_hub_independent_exterior_general_contacts
    c hH hAlpha hpH hp11 (by omega) hUnique hWind hyW
  change X ⊆ D at hxSub
  change Y ⊆ D at hySub
  change D.card + spokes G H p ≤ 7 at hDcap
  have hX5 : 5 ≤ X.card := by
    obtain ⟨hcut,hrow⟩ := bare_row_cut (G := G) (H := H) x
    rw [hrow] at hcut
    change X.card + spokes G H x = bareDegree G x at hcut
    have := hx5 hx10
    omega
  have hY5 : 5 ≤ Y.card := by
    obtain ⟨hcut,hrow⟩ := bare_row_cut (G := G) (H := H) y
    rw [hrow] at hcut
    change Y.card + spokes G H y = bareDegree G y at hcut
    have := hy5 hy10
    omega
  have hUnion : X ∪ Y ⊆ D := union_subset hxSub hySub
  have hCard := card_le_card hUnion
  have hEq := card_union_add_card_inter X Y
  change 4 ≤ (X ∩ Y).card
  omega
#print axioms rank_eleven_unique_small_hub_one_spoke_exterior_tens_overlap
end Erdos151.Order67
