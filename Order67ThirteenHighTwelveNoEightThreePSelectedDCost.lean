import Order67ThirteenHighTwelveNoEightThreePNoSelectedP

/-! Selecting a six-spoke anchor bounds every selected exterior row by deficit. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_three_p_selected_six_exterior_cost
    {G : SimpleGraph (Fin 67)} {H T I : Finset (Fin 67)} {d x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (hdT : d ∈ T) (hdI : d ∈ I) (hd6 : spokes G H d = 6)
    (hCross : bareContacts G T x = 2)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12) (hxI : x ∈ I) (hxU : x ∈ H \ T) :
    bareContacts G (H \ T) x ≤ 7 - spokes G H x := by
  let S := I ∩ H
  have hdH := hTH hdT
  have hxH := (mem_sdiff.mp hxU).1
  have hxT := (mem_sdiff.mp hxU).2
  have hxd : x ≠ d := by intro he; subst x; exact hxT hdT
  have hdS : d ∈ S := mem_inter.mpr ⟨ hdI, hdH ⟩
  have hxS : x ∈ S := mem_inter.mpr ⟨ hxI, hxH ⟩
  have hSub : ({d,x} : Finset (Fin 67)) ⊆ S := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    . exact hdS
    . exact hxS
  have hPair := sum_le_sum_of_subset_of_nonneg (s := ({d,x} : Finset (Fin 67))) (t := S)
    (f := fun z => 7 - spokes G H z) hSub (by intros; omega)
  simp [Ne.symm hxd] at hPair
  have hDelta := rank_twelve_maximum_selected_deficit_le_two c hH hAlpha hSpokes hI hI12
  change (∑ z ∈ S, (7 - spokes G H z)) ≤ 2 at hDelta
  have hx6 : 6 ≤ spokes G H x := by omega
  have hb := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hxH
  have hb9 : bareDegree G x ≤ 9 := by
    by_contra! h
    have he : bareDegree G x = 10 := by omega
    have hs := rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes hxH he
    omega
  have hPart := bareContacts_partition (G := G) (I := H) (H := T) x
  rw [inter_eq_right.mpr hTH] at hPart
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  have hHigh : bareContacts G H x = (bareRow G x ∩ H).card := by
    unfold bareContacts bareRow
    congr 1
    ext z
    simp only [mem_filter, mem_inter, mem_univ, true_and]
    tauto
  have hs := hSpokes x hxH
  omega

#print axioms rank_twelve_three_p_selected_six_exterior_cost
end Erdos151.Order67
