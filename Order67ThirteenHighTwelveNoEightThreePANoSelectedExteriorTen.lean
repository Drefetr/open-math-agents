import Order67ThirteenHighTwelveNoEightThreePASelectedTenForcesSingleton

/-! No exterior grade-ten high is selected in the singleton profile. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_three_p_a_no_selected_exterior_ten
    {G : SimpleGraph (Fin 67)} {H T I : Finset (Fin 67)} {a u w x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (hT4 : T.card = 4) (haT : a ∈ T) (huT : u ∈ T) (huI : u ∉ I)
    (hwU : w ∈ H \ T) (hwCross : bareContacts G T w = 1)
    (hCross : ∀ z ∈ H \ T, z ≠ w → bareContacts G T z = 2)
    (haFew : bareContacts G (H \ T) a ≤ 2)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12) (hSelected : I ∩ T ⊆ ({a} : Finset (Fin 67)))
    (hxU : x ∈ H \ T) (hx10 : bareDegree G x = 10) : x ∉ I := by
  intro hxI
  by_cases hxw : x = w
  . subst x
    exact (rank_twelve_three_p_a_singleton_not_selected_ten c hH hAlpha hSpokes hTH huT huI
      hwU hwCross hCross haFew hI hI12 hSelected hx10) hxI
  . have hxMiss := rank_twelve_three_p_a_selected_paired_ten_misses_anchor c hH hAlpha hSpokes
      hTH haT huT huI hwU hwCross hCross hI hI12 hSelected hxU hxw hxI hx10
    have hForce := rank_twelve_three_p_a_selected_ten_forces_singleton c hH hAlpha hSpokes
      hTH hT4 haT hwU hCross haFew hI hI12 hxU hxw hxI hx10 hxMiss
    have hwI : w ∉ I := by
      intro hwI
      exact (hI hxI hwI hForce.1.1.ne) hForce.1.1
    have hxH := (mem_sdiff.mp hxU).1
    have hwH := (mem_sdiff.mp hwU).1
    have huH := hTH huT
    have hwu : w ≠ u := by intro he; subst w; exact (mem_sdiff.mp hwU).2 huT
    have hxProfile := rank_twelve_maximum_selected_high_profile c hH hAlpha hSpokes hI hI12
      x (mem_inter.mpr ⟨ hxI, hxH ⟩)
    have hxCap := rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes hxH hx10
    have hx5 : spokes G H x = 5 := by omega
    have hSat := rank_twelve_maximum_five_spoke_saturation c hH hAlpha hSpokes hI hI12 hxH hxI hx5 huH huI
    have hLower := hSat.2 w (mem_sdiff.mpr ⟨ hwH, hwI ⟩) hwu
    let U := H \ T
    have hSym : ∀ z t, Bare G z t → Bare G t z := by
      intro z t h
      exact ⟨ h.1.symm, fun ⟨ r, htr, hzr ⟩ => h.2 ⟨ r, hzr, htr ⟩ ⟩
    have hDisj : Disjoint T U := by
      apply Finset.disjoint_left.mpr
      intro z hzT hzU
      exact (mem_sdiff.mp hzU).2 hzT
    have hContacts : (I ∩ H).filter (Bare G w) ⊆ ({x} : Finset (Fin 67)) := by
      intro z hz
      have hzIH := (mem_filter.mp hz).1
      have hzI := (mem_inter.mp hzIH).1
      have hzH := (mem_inter.mp hzIH).2
      have hwz := (mem_filter.mp hz).2
      by_cases hzx : z = x
      . simp [hzx]
      . have hz7 := hSat.1 z (mem_erase.mpr ⟨ hzx, hzIH ⟩)
        by_cases hzT : z ∈ T
        . have hza : z = a := by
            have hh := hSelected (mem_inter.mpr ⟨ hzI, hzT ⟩)
            simpa using hh
          subst z
          exact False.elim (hForce.2 (hSym w a hwz))
        . have hzU : z ∈ U := mem_sdiff.mpr ⟨ hzH, hzT ⟩
          have hzw : z ≠ w := fun he => hwI (he ▸ hzI)
          have hNo := rank_twelve_marked_four_seven_spoke_no_internal c hH hAlpha hSpokes
            hTH (show U ⊆ H from sdiff_subset) hDisj (hCross z hzU hzw) hzU hwU hz7
          exact False.elim (hNo (hSym w z hwz))
    have hUpper := card_le_card hContacts
    change bareContacts G (I ∩ H) w ≤ ({x} : Finset (Fin 67)).card at hUpper
    simp only [card_singleton] at hUpper
    omega

#print axioms rank_twelve_three_p_a_no_selected_exterior_ten
end Erdos151.Order67
