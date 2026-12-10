import Order67ThirteenHighTwelveNoEightThreePASelectedTenMissesA

/-! The singleton exterior high cannot be a selected grade ten. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_three_p_a_singleton_not_selected_ten
    {G : SimpleGraph (Fin 67)} {H T I : Finset (Fin 67)} {a u w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (huT : u ∈ T) (huI : u ∉ I)
    (hwU : w ∈ H \ T) (hwCross : bareContacts G T w = 1)
    (hCross : ∀ z ∈ H \ T, z ≠ w → bareContacts G T z = 2)
    (haFew : bareContacts G (H \ T) a ≤ 2)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12) (hSelected : I ∩ T ⊆ ({a} : Finset (Fin 67)))
    (hw10 : bareDegree G w = 10) : w ∉ I := by
  intro hwI
  let U := H \ T
  let N := U.filter (Bare G w)
  let A := U.filter (Bare G a)
  have hwH := (mem_sdiff.mp hwU).1
  have huH := hTH huT
  have hwProfile := rank_twelve_maximum_selected_high_profile c hH hAlpha hSpokes hI hI12
    w (mem_inter.mpr ⟨ hwI, hwH ⟩)
  have hwCap := rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes hwH hw10
  have hw5 : spokes G H w = 5 := by omega
  have hSat := rank_twelve_maximum_five_spoke_saturation c hH hAlpha hSpokes hI hI12 hwH hwI hw5 huH huI
  have hPart := bareContacts_partition (G := G) (I := H) (H := T) w
  rw [inter_eq_right.mpr hTH] at hPart
  change bareContacts G U w + bareContacts G T w = bareContacts G H w at hPart
  have hCut := (bare_row_cut (G := G) (H := H) w).1
  have hHigh : bareContacts G H w = (bareRow G w ∩ H).card := by
    unfold bareContacts bareRow
    congr 1
    ext z
    simp only [mem_filter, mem_inter, mem_univ, true_and]
    tauto
  have hN4 : 4 ≤ N.card := by change 4 ≤ bareContacts G U w; omega
  have hA2 : A.card ≤ 2 := haFew
  have hNotSub : ¬ N ⊆ A := by
    intro hs
    have hc := card_le_card hs
    omega
  obtain ⟨ y, hyN, hyA ⟩ := not_subset.mp hNotSub
  have hyU := (mem_filter.mp hyN).1
  have hwy := (mem_filter.mp hyN).2
  have hyH := (mem_sdiff.mp hyU).1
  have hyT := (mem_sdiff.mp hyU).2
  have hyI : y ∉ I := by
    intro hyI
    exact (hI hwI hyI hwy.1.ne) hwy.1
  have hyu : y ≠ u := by intro he; subst y; exact hyT huT
  have hLower := hSat.2 y (mem_sdiff.mpr ⟨ hyH, hyI ⟩) hyu
  have hSym : ∀ z t, Bare G z t → Bare G t z := by
    intro z t h
    exact ⟨ h.1.symm, fun ⟨ r, htr, hzr ⟩ => h.2 ⟨ r, hzr, htr ⟩ ⟩
  have hDisj : Disjoint T U := by
    apply Finset.disjoint_left.mpr
    intro z hzT hzU
    exact (mem_sdiff.mp hzU).2 hzT
  have hContacts : (I ∩ H).filter (Bare G y) ⊆ ({w} : Finset (Fin 67)) := by
    intro z hz
    have hzIH := (mem_filter.mp hz).1
    have hzI := (mem_inter.mp hzIH).1
    have hzH := (mem_inter.mp hzIH).2
    have hyz := (mem_filter.mp hz).2
    by_cases hzw : z = w
    . simp [hzw]
    . have hz7 := hSat.1 z (mem_erase.mpr ⟨ hzw, hzIH ⟩)
      by_cases hzT : z ∈ T
      . have hza : z = a := by
          have hh := hSelected (mem_inter.mpr ⟨ hzI, hzT ⟩)
          simpa using hh
        subst z
        exact False.elim (hyA (mem_filter.mpr ⟨ hyU, hSym y a hyz ⟩))
      . have hzU : z ∈ U := mem_sdiff.mpr ⟨ hzH, hzT ⟩
        have hNo := rank_twelve_marked_four_seven_spoke_no_internal c hH hAlpha hSpokes
          hTH (show U ⊆ H from sdiff_subset) hDisj (hCross z hzU hzw) hzU hyU hz7
        exact False.elim (hNo (hSym y z hyz))
  have hUpper := card_le_card hContacts
  change bareContacts G (I ∩ H) y ≤ ({w} : Finset (Fin 67)).card at hUpper
  simp only [card_singleton] at hUpper
  omega

#print axioms rank_twelve_three_p_a_singleton_not_selected_ten
end Erdos151.Order67
