import Order67ThirteenHighTwelveNoEightThreePASingletonCap

/-! No P anchor is selected by a maximum set in the singleton-crossing profile. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_three_p_a_maximum_no_selected_p
    {G : SimpleGraph (Fin 67)} {H T I : Finset (Fin 67)} {a p u w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (haT : a ∈ T) (hpT : p ∈ T) (huT : u ∈ T)
    (hup : u ≠ p) (hu6 : spokes G H u ≤ 6) (hp5 : spokes G H p = 5)
    (hOther : ∀ z ∈ T, z ≠ p → z ≠ a → spokes G H z ≤ 6)
    (hwU : w ∈ H \ T) (hwCross : bareContacts G T w = 1)
    (hCross : ∀ z ∈ H \ T, z ≠ w → bareContacts G T z = 2)
    (hpMany : 5 ≤ bareContacts G (H \ T) p) (haFew : bareContacts G (H \ T) a ≤ 2)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12) : p ∉ I := by
  intro hpI
  let U := H \ T
  let P := U.filter (Bare G p)
  let A := U.filter (Bare G a)
  let W := if w ∈ I then U.filter (Bare G w) else ∅
  have hpH := hTH hpT
  have huH := hTH huT
  have huI := rank_twelve_maximum_five_spoke_omits_other_nonseven c hH hAlpha hSpokes
    hI hI12 hpH hpI hp5 huH hup hu6
  have hSat := rank_twelve_maximum_five_spoke_saturation c hH hAlpha hSpokes
    hI hI12 hpH hpI hp5 huH huI
  have hSym : ∀ x y, Bare G x y → Bare G y x := by
    intro x y h
    exact ⟨ h.1.symm, fun ⟨ z, hyz, hxz ⟩ => h.2 ⟨ z, hxz, hyz ⟩ ⟩
  have hW1 : W.card ≤ 1 := by
    by_cases hwI : w ∈ I
    . have hwNe : w ≠ p := by
        intro he
        subst w
        exact (mem_sdiff.mp hwU).2 hpT
      have hwH := (mem_sdiff.mp hwU).1
      have hw7 := hSat.1 w (mem_erase.mpr ⟨ hwNe, mem_inter.mpr ⟨ hwI, hwH ⟩ ⟩)
      have hc := rank_twelve_three_p_singleton_seven_spoke_internal_le_one c hH hAlpha hSpokes
        hTH hwH hw7 hwCross
      simpa [W, hwI, bareContacts] using hc
    . simp [W, hwI]
  have hA2 : A.card ≤ 2 := haFew
  have hUnion := card_union_le A W
  have hNotSub : ¬ P ⊆ A ∪ W := by
    intro hs
    have hc := card_le_card hs
    have hP5 : 5 ≤ P.card := hpMany
    omega
  obtain ⟨ y, hyP, hyNot ⟩ := not_subset.mp hNotSub
  have hyU := (mem_filter.mp hyP).1
  have hpy := (mem_filter.mp hyP).2
  have hyH := (mem_sdiff.mp hyU).1
  have hyT := (mem_sdiff.mp hyU).2
  have hyA : y ∉ A := fun hy => hyNot (mem_union_left _ hy)
  have hyW : y ∉ W := fun hy => hyNot (mem_union_right _ hy)
  have hyI : y ∉ I := by
    intro hyI
    exact (hI hpI hyI hpy.1.ne) hpy.1
  have hyu : y ≠ u := by intro he; subst y; exact hyT huT
  have hLower := hSat.2 y (mem_sdiff.mpr ⟨ hyH, hyI ⟩) hyu
  have hDisj : Disjoint T U := by
    apply Finset.disjoint_left.mpr
    intro z hzT hzU
    exact (mem_sdiff.mp hzU).2 hzT
  have hUH : U ⊆ H := sdiff_subset
  have hContacts : (I ∩ H).filter (Bare G y) ⊆ ({p} : Finset (Fin 67)) := by
    intro z hz
    have hzIH := (mem_filter.mp hz).1
    have hzI := (mem_inter.mp hzIH).1
    have hzH := (mem_inter.mp hzIH).2
    have hyz := (mem_filter.mp hz).2
    by_cases hzp : z = p
    . simp [hzp]
    . have hz7 := hSat.1 z (mem_erase.mpr ⟨ hzp, hzIH ⟩)
      by_cases hzT : z ∈ T
      . have hza : z = a := by
          by_contra hza
          have hh := hOther z hzT hzp hza
          omega
        subst z
        exact False.elim (hyA (mem_filter.mpr ⟨ hyU, hSym y a hyz ⟩))
      . have hzU : z ∈ U := mem_sdiff.mpr ⟨ hzH, hzT ⟩
        by_cases hzw : z = w
        . subst z
          have hyMem : y ∈ W := by simp [W, hzI, mem_filter, hyU, hSym y w hyz]
          exact False.elim (hyW hyMem)
        . have hNo := rank_twelve_marked_four_seven_spoke_no_internal c hH hAlpha hSpokes
            hTH hUH hDisj (hCross z hzU hzw) hzU hyU hz7
          exact False.elim (hNo (hSym y z hyz))
  have hUpper := card_le_card hContacts
  change bareContacts G (I ∩ H) y ≤ ({p} : Finset (Fin 67)).card at hUpper
  simp only [card_singleton] at hUpper
  omega

#print axioms rank_twelve_three_p_a_maximum_no_selected_p
end Erdos151.Order67
