import Order67ThirteenHighTwelveNoEightThreePANoSelectedP

/-! A selected paired degree-ten exterior high cannot see the A anchor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_three_p_a_selected_paired_ten_misses_anchor
    {G : SimpleGraph (Fin 67)} {H T I : Finset (Fin 67)} {a u w x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (haT : a ∈ T) (huT : u ∈ T) (huI : u ∉ I)
    (hwU : w ∈ H \ T) (hwCross : bareContacts G T w = 1)
    (hCross : ∀ z ∈ H \ T, z ≠ w → bareContacts G T z = 2)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12) (hSelected : I ∩ T ⊆ ({a} : Finset (Fin 67)))
    (hxU : x ∈ H \ T) (hxNe : x ≠ w) (hxI : x ∈ I) (hx10 : bareDegree G x = 10) :
    ¬ Bare G x a := by
  intro hxA
  let U := H \ T
  let N := U.filter (Bare G x)
  let W := if w ∈ I then U.filter (Bare G w) else ∅
  have hxH := (mem_sdiff.mp hxU).1
  have huH := hTH huT
  have hxProfile := rank_twelve_maximum_selected_high_profile c hH hAlpha hSpokes hI hI12
    x (mem_inter.mpr ⟨ hxI, hxH ⟩)
  have hxCap := rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes hxH hx10
  have hx5 : spokes G H x = 5 := by omega
  have hSat := rank_twelve_maximum_five_spoke_saturation c hH hAlpha hSpokes hI hI12 hxH hxI hx5 huH huI
  have hSym : ∀ z t, Bare G z t → Bare G t z := by
    intro z t h
    exact ⟨ h.1.symm, fun ⟨ r, htr, hzr ⟩ => h.2 ⟨ r, hzr, htr ⟩ ⟩
  have hW1 : W.card ≤ 1 := by
    by_cases hwI : w ∈ I
    . have hwH := (mem_sdiff.mp hwU).1
      have hw7 := hSat.1 w (mem_erase.mpr ⟨ Ne.symm hxNe, mem_inter.mpr ⟨ hwI, hwH ⟩ ⟩)
      have hc := rank_twelve_three_p_singleton_seven_spoke_internal_le_one c hH hAlpha hSpokes
        hTH hwH hw7 hwCross
      simpa [W, hwI, bareContacts] using hc
    . simp [W, hwI]
  have hPart := bareContacts_partition (G := G) (I := H) (H := T) x
  rw [inter_eq_right.mpr hTH] at hPart
  change bareContacts G U x + bareContacts G T x = bareContacts G H x at hPart
  have hxCross := hCross x hxU hxNe
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  have hHigh : bareContacts G H x = (bareRow G x ∩ H).card := by
    unfold bareContacts bareRow
    congr 1
    ext z
    simp only [mem_filter, mem_inter, mem_univ, true_and]
    tauto
  have hN3 : 3 ≤ N.card := by change 3 ≤ bareContacts G U x; omega
  have hOne : ({w} : Finset (Fin 67)).card = 1 := card_singleton w
  have hUnion := card_union_le W ({w} : Finset (Fin 67))
  have hNotSub : ¬ N ⊆ W ∪ ({w} : Finset (Fin 67)) := by
    intro hs
    have hc := card_le_card hs
    omega
  obtain ⟨ y, hyN, hyNot ⟩ := not_subset.mp hNotSub
  have hyU := (mem_filter.mp hyN).1
  have hxy := (mem_filter.mp hyN).2
  have hyH := (mem_sdiff.mp hyU).1
  have hyT := (mem_sdiff.mp hyU).2
  have hyW : y ∉ W := fun hy => hyNot (mem_union_left _ hy)
  have hyI : y ∉ I := by
    intro hyI
    exact (hI hxI hyI hxy.1.ne) hxy.1
  have hyu : y ≠ u := by intro he; subst y; exact hyT huT
  have hLower := hSat.2 y (mem_sdiff.mpr ⟨ hyH, hyI ⟩) hyu
  have hya : ¬ Bare G a y := by
    intro hay
    exact hxy.2 ⟨ a, hxA.1.symm, hay.1 ⟩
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
      by_cases hzT : z ∈ T
      . have hza : z = a := by
          have hh := hSelected (mem_inter.mpr ⟨ hzI, hzT ⟩)
          simpa using hh
        subst z
        exact False.elim (hya (hSym y a hyz))
      . have hzU : z ∈ U := mem_sdiff.mpr ⟨ hzH, hzT ⟩
        by_cases hzw : z = w
        . subst z
          have hyMem : y ∈ W := by simp [W, hzI, mem_filter, hyU, hSym y w hyz]
          exact False.elim (hyW hyMem)
        . have hNo := rank_twelve_marked_four_seven_spoke_no_internal c hH hAlpha hSpokes
            hTH (show U ⊆ H from sdiff_subset) hDisj (hCross z hzU hzw) hzU hyU hz7
          exact False.elim (hNo (hSym y z hyz))
  have hUpper := card_le_card hContacts
  change bareContacts G (I ∩ H) y ≤ ({x} : Finset (Fin 67)).card at hUpper
  simp only [card_singleton] at hUpper
  omega

#print axioms rank_twelve_three_p_a_selected_paired_ten_misses_anchor
end Erdos151.Order67
