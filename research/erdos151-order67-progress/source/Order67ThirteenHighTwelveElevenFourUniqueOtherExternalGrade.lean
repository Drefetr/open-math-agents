import Order67ThirteenHighTwelveElevenFourUniqueOldTenGeometry

/-! Every external high other than q has grade at most nine. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_independent)

open Classical in
theorem rank_twelve_eleven_four_unique_hub_other_external_grade_le_nine
    {G : SimpleGraph (Fin 67)} {H T : Finset (Fin 67)} {u q y : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hUnique : ∀ z ∈ H, z ≠ u → bareDegree G z ≤ 10)
    (hT3 : T.card = 3) (hInd : G.IsIndepSet T)
    (hSub : T ⊆ (H \ bareRow G u).erase u)
    (hqT : q ∈ T) (hq10 : bareDegree G q = 10)
    (hy : y ∈ ((H \ bareRow G u).erase u).erase q) : bareDegree G y ≤ 9 := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  have hqW := hSub hqT
  have hyW := mem_of_mem_erase hy
  have hyq := ne_of_mem_erase hy
  have hyH := (mem_sdiff.mp (mem_of_mem_erase hyW)).1
  have hyu := ne_of_mem_erase hyW
  have hyB := (mem_sdiff.mp (mem_of_mem_erase hyW)).2
  have hqProf := rank_twelve_eleven_four_unique_hub_triple_ten_three_old c hH hAlpha hSpokes
    huH hu11 hu4 hUnique hT3 hInd hSub hqT hq10
  have hOld : bareContacts G S y ≤ 2 := by
    by_contra hn
    have hy3 : 3 ≤ bareContacts G (bareRow G u ∩ H) y := by
      change 3 ≤ bareContacts G S y
      omega
    have he := rank_twelve_eleven_four_unique_hub_external_three_old_unique c hH hAlpha hSpokes
      huH hu11 hu4 hUnique hyW hqW hy3 hqProf.1
    exact hyq he
  obtain ⟨ s, hsS, hs10, hs5, hsNotQ, hsAll ⟩ :=
    rank_twelve_eleven_four_unique_hub_old_ten_geometry c hH hAlpha hSpokes
      huH hu11 hu4 hUnique hT3 hInd hSub hqT hq10
  have hWInd : G.IsIndepSet (W.erase q) := by
    intro a ha b hb hab habAdj
    exact bare_row_independent s (hsAll ha) (hsAll hb) hab habAdj
  have hWcontact : bareContacts G W y ≤ 1 := by
    have hs : W.filter (Bare G y) ⊆ ({q} : Finset (Fin 67)) := by
      intro x hx
      have hxW := (mem_filter.mp hx).1
      have hyx := (mem_filter.mp hx).2
      by_cases hxq : x = q
      · simp [hxq]
      · have hxI : x ∈ W.erase q := mem_erase.mpr ⟨ hxq, hxW ⟩
        exact False.elim (hWInd hy hxI hyx.1.ne hyx.1)
    have hh := card_le_card hs
    change bareContacts G W y ≤ ({q} : Finset (Fin 67)).card at hh
    simpa using hh
  have hOutside : bareContacts G (H \ B) y ≤ 1 := by
    have hs : (H \ B).filter (Bare G y) ⊆ W.filter (Bare G y) := by
      intro x hx
      have hxOut := (mem_filter.mp hx).1
      have hyx := (mem_filter.mp hx).2
      have hxu : x ≠ u := by
        intro he
        subst x
        exact hyB (mem_filter.mpr ⟨ mem_univ _, ⟨ hyx.1.symm, fun ⟨ z, huz, hyz ⟩ => hyx.2 ⟨ z, hyz, huz ⟩ ⟩ ⟩)
      exact mem_filter.mpr ⟨ mem_erase.mpr ⟨ hxu, hxOut ⟩, hyx ⟩
    have hh := card_le_card hs
    change bareContacts G (H \ B) y ≤ bareContacts G W y at hh
    omega
  have hp := bareContacts_partition (I := H) (H := B) (G := G) y
  have hOldEq : bareContacts G S y = bareContacts G (H ∩ B) y := by rw [inter_comm H B]
  have hCut := (bare_row_cut (G := G) (H := H) y).1
  have hCut2 := (bare_row_cut (G := G) (H := H) y).2
  have hCap := hUnique y hyH hyu
  by_contra hn
  have hy10 : bareDegree G y = 10 := by omega
  have hs6 := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hyH hy10
  have hn6 : spokes G H y ≠ 6 := fun he =>
    rank_twelve_eleven_four_unique_hub_no_external_ten_six c hH hAlpha hSpokes huH hu11 hu4 hUnique hyW hy10 he
  omega

#print axioms rank_twelve_eleven_four_unique_hub_other_external_grade_le_nine
end Erdos151.Order67
