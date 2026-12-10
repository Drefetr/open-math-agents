import Order67ThirteenHighTwelveNoEightMarkedFourSevenSpoke

/-! A five-spoke anchor is omitted by every maximum set in the marked-four profile. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_marked_four_no_selected_five_spoke_anchor
    {G : SimpleGraph (Fin 67)} {H T I : Finset (Fin 67)} {u p a : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (huT : u ∈ T) (hpT : p ∈ T) (haT : a ∈ T)
    (hu4 : spokes G H u ≤ 4) (hp5 : spokes G H p = 5)
    (hOther : ∀ z ∈ T, z ≠ p → z ≠ a → spokes G H z ≤ 6)
    (hCross : ∀ z ∈ H \ T, bareContacts G T z = 2)
    (hpMany : 3 ≤ bareContacts G (H \ T) p) (haFew : bareContacts G (H \ T) a ≤ 2)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12) : p ∉ I := by
  intro hpI
  let U := H \ T
  let P := U.filter (Bare G p)
  let A := U.filter (Bare G a)
  have huH := hTH huT
  have hpH := hTH hpT
  have huI : u ∉ I := by
    intro huI
    have hProfile := rank_twelve_maximum_selected_high_profile c hH hAlpha hSpokes hI hI12 u (mem_inter.mpr ⟨ huI, huH ⟩)
    omega
  have hSat := rank_twelve_maximum_five_spoke_saturation c hH hAlpha hSpokes hI hI12 hpH hpI hp5 huH huI
  have hNotSub : ¬ P ⊆ A := by
    intro hs
    have hc := card_le_card hs
    change bareContacts G U p ≤ bareContacts G U a at hc
    dsimp [U] at hc
    omega
  obtain ⟨ y, hyP, hyA ⟩ := not_subset.mp hNotSub
  have hyU := (mem_filter.mp hyP).1
  have hpy := (mem_filter.mp hyP).2
  have hyH := (mem_sdiff.mp hyU).1
  have hyT := (mem_sdiff.mp hyU).2
  have hay : ¬ Bare G a y := fun h => hyA (mem_filter.mpr ⟨ hyU, h ⟩)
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
      . have hza : z = a := by
          by_contra hza
          have hh := hOther z hzT hzp hza
          omega
        subst z
        exact False.elim (hay (hSym y a hyz))
      . have hzU : z ∈ U := mem_sdiff.mpr ⟨ hzH, hzT ⟩
        have hNo := rank_twelve_marked_four_seven_spoke_no_internal c hH hAlpha hSpokes
          hTH hUH hDisj (hCross z hzU) hzU hyU hz7
        exact False.elim (hNo (hSym y z hyz))
  have hUpper := card_le_card hContacts
  change bareContacts G (I ∩ H) y ≤ ({p} : Finset (Fin 67)).card at hUpper
  simp only [card_singleton] at hUpper
  omega

#print axioms rank_twelve_marked_four_no_selected_five_spoke_anchor
end Erdos151.Order67
