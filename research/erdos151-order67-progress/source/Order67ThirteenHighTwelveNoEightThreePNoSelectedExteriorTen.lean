import Order67ThirteenHighTwelveNoEightThreePNoSelectedD

/-! With the four anchors omitted, no exterior grade-ten high is selected. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_three_p_no_selected_exterior_ten
    {G : SimpleGraph (Fin 67)} {H T I : Finset (Fin 67)} {u x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (huT : u ∈ T) (huI : u ∉ I)
    (hCross : ∀ z ∈ H \ T, bareContacts G T z = 2)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12) (hTnone : I ∩ T = ∅)
    (hxU : x ∈ H \ T) (hx10 : bareDegree G x = 10) : x ∉ I := by
  intro hxI
  let U := H \ T
  have hxH := (mem_sdiff.mp hxU).1
  have huH := hTH huT
  have hxProfile := rank_twelve_maximum_selected_high_profile c hH hAlpha hSpokes hI hI12
    x (mem_inter.mpr ⟨ hxI, hxH ⟩)
  have hxCap := rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes hxH hx10
  have hx5 : spokes G H x = 5 := by omega
  have hSat := rank_twelve_maximum_five_spoke_saturation c hH hAlpha hSpokes hI hI12 hxH hxI hx5 huH huI
  have hPart := bareContacts_partition (G := G) (I := H) (H := T) x
  rw [inter_eq_right.mpr hTH] at hPart
  change bareContacts G U x + bareContacts G T x = bareContacts G H x at hPart
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  have hHigh : bareContacts G H x = (bareRow G x ∩ H).card := by
    unfold bareContacts bareRow
    congr 1
    ext z
    simp only [mem_filter, mem_inter, mem_univ, true_and]
    tauto
  have hxCross := hCross x hxU
  have hxMany : 3 ≤ bareContacts G U x := by omega
  have hUpos : (U.filter (Bare G x)).Nonempty := card_pos.mp (by change 0 < bareContacts G U x; omega)
  obtain ⟨ y, hy ⟩ := hUpos
  have hyU := (mem_filter.mp hy).1
  have hxy := (mem_filter.mp hy).2
  have hyH := (mem_sdiff.mp hyU).1
  have hyT := (mem_sdiff.mp hyU).2
  have hyI : y ∉ I := by
    intro hyI
    exact (hI hxI hyI hxy.1.ne) hxy.1
  have hyu : y ≠ u := by intro he; subst y; exact hyT huT
  have hLower := hSat.2 y (mem_sdiff.mpr ⟨ hyH, hyI ⟩) hyu
  have hSym : ∀ z w, Bare G z w → Bare G w z := by
    intro z w h
    exact ⟨ h.1.symm, fun ⟨ t, hwt, hzt ⟩ => h.2 ⟨ t, hzt, hwt ⟩ ⟩
  have hDisj : Disjoint T U := by
    apply Finset.disjoint_left.mpr
    intro z hzT hzU
    exact (mem_sdiff.mp hzU).2 hzT
  have hUH : U ⊆ H := sdiff_subset
  have hContacts : (I ∩ H).filter (Bare G y) ⊆ ({x} : Finset (Fin 67)) := by
    intro z hz
    have hzIH := (mem_filter.mp hz).1
    have hzI := (mem_inter.mp hzIH).1
    have hzH := (mem_inter.mp hzIH).2
    have hyz := (mem_filter.mp hz).2
    by_cases hzx : z = x
    . simp [hzx]
    . have hz7 := hSat.1 z (mem_erase.mpr ⟨ hzx, hzIH ⟩)
      have hzT : z ∉ T := by
        intro hzT
        have hzEmpty : z ∈ I ∩ T := mem_inter.mpr ⟨ hzI, hzT ⟩
        rw [hTnone] at hzEmpty
        simpa using hzEmpty
      have hzU : z ∈ U := mem_sdiff.mpr ⟨ hzH, hzT ⟩
      have hNo := rank_twelve_marked_four_seven_spoke_no_internal c hH hAlpha hSpokes
        hTH hUH hDisj (hCross z hzU) hzU hyU hz7
      exact False.elim (hNo (hSym y z hyz))
  have hUpper := card_le_card hContacts
  change bareContacts G (I ∩ H) y ≤ ({x} : Finset (Fin 67)).card at hUpper
  simp only [card_singleton] at hUpper
  omega

#print axioms rank_twelve_three_p_no_selected_exterior_ten
end Erdos151.Order67
