import Order67ThirteenHighTwelveNoEightThreePMaximumSaturation
import Order67ThirteenHighTwelveNoEightMarkedFourSevenSpoke

/-! A retained local eleven cannot choose a five-spoke anchor of a marked four. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_three_p_maximum_no_five_anchor
    {G : SimpleGraph (Fin 67)} {H T I : Finset (Fin 67)} {u p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (huT : u ∈ T) (hpT : p ∈ T)
    (huNe : u ≠ p) (hu6 : spokes G H u ≤ 6) (hp5 : spokes G H p = 5)
    (hOther : ∀ z ∈ T, z ≠ p → z ≠ u → spokes G H z ≤ 6)
    (hCross : ∀ z ∈ H \ T, bareContacts G T z = 2)
    (hpMany : 1 ≤ bareContacts G (H \ T) p)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12) : p ∉ I := by
  intro hpI
  let U := H \ T
  let P := U.filter (Bare G p)
  have huH := hTH huT
  have hpH := hTH hpT
  have huI := rank_twelve_maximum_five_spoke_omits_other_nonseven c hH hAlpha hSpokes
    hI hI12 hpH hpI hp5 huH huNe hu6
  have hSat := rank_twelve_maximum_five_spoke_saturation c hH hAlpha hSpokes
    hI hI12 hpH hpI hp5 huH huI
  have hPpos : P.Nonempty := card_pos.mp (by change 0 < bareContacts G U p; change 1 ≤ bareContacts G U p at hpMany; omega)
  obtain ⟨ y, hyP ⟩ := hPpos
  have hyU := (mem_filter.mp hyP).1
  have hpy := (mem_filter.mp hyP).2
  have hyH := (mem_sdiff.mp hyU).1
  have hyT := (mem_sdiff.mp hyU).2
  have hyI : y ∉ I := by
    intro hyI
    exact (hI hpI hyI hpy.1.ne) hpy.1
  have hyu : y ≠ u := by
    intro he
    subst y
    exact hyT huT
  have hLower := hSat.2 y (mem_sdiff.mpr ⟨ hyH, hyI ⟩) hyu
  have hSym : ∀ x y, Bare G x y → Bare G y x := by
    intro x y h
    exact ⟨ h.1.symm, fun ⟨ z, hyz, hxz ⟩ => h.2 ⟨ z, hxz, hyz ⟩ ⟩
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
    . simpa [hzp]
    . have hz7 := hSat.1 z (mem_erase.mpr ⟨ hzp, hzIH ⟩)
      by_cases hzT : z ∈ T
      . have hzu : z ≠ u := by intro he; subst z; exact huI hzI
        have hh := hOther z hzT hzp hzu
        omega
      . have hzU : z ∈ U := mem_sdiff.mpr ⟨ hzH, hzT ⟩
        have hNo := rank_twelve_marked_four_seven_spoke_no_internal c hH hAlpha hSpokes
          hTH hUH hDisj (hCross z hzU) hzU hyU hz7
        exact False.elim (hNo (hSym y z hyz))
  have hUpper := card_le_card hContacts
  change bareContacts G (I ∩ H) y ≤ ({p} : Finset (Fin 67)).card at hUpper
  simp only [card_singleton] at hUpper
  omega

#print axioms rank_twelve_three_p_maximum_no_five_anchor
end Erdos151.Order67
