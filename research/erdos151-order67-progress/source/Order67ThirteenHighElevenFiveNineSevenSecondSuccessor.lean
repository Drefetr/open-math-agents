import Order67ThirteenHighElevenFiveNineSevenWidthFour
import Order67ThirteenHighElevenFiveTerminalAtLeastThree

/-! The second enlargement and its maximum-set profile in the (9,7) branch. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open Classical

/-- Starting from the checked nonlocal ten-set successor, the second ordinary
enlargement gives a maximum terminal retaining five spokes and selecting
three or four of the five isolated eight-spoke hubs. -/
theorem rank_eleven_five_eights_nine_seven_second_successor_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) (hp9 : bareDegree G p = 9) (hp7 : spokes G H p = 7) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 11 ∧
      5 ≤ bareContacts G (J \ H) p ∧
      3 ≤ (J ∩ H.filter fun y => spokes G H y = 8).card ∧
      (J ∩ H.filter fun y => spokes G H y = 8).card ≤ 4 := by
  classical
  let U := H.filter fun y => spokes G H y = 8
  obtain ⟨K, hK, hK10, hKRet, hKSelected, hKNotLocal⟩ :=
    rank_eleven_five_eights_nine_seven_ten_successor_not_local
      c hH hAlpha hMany hpH hp9 hp7
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hK hKNotLocal
  have hJ11 : J.card = 11 := by rw [hStep.size, hK10]
  have hChain : EnlargementChain K J 1 := .step hStep.size hStep.lost (.refl J)
  have hBounds := enlargement_chain_bounds hChain
  have hRet : 5 ≤ bareContacts G (J \ H) p := by
    let C := (K \ H).filter (Bare G p)
    have hCcard : C.card = bareContacts G (K \ H) p := by rfl
    have hLoss : (C \ J).card ≤ 1 := by
      have hSub : C \ J ⊆ K \ J := by
        intro x hx
        exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hx).1).1).1,
          (mem_sdiff.mp hx).2⟩
      exact (card_le_card hSub).trans hBounds.2.1
    have hKRet' : 6 ≤ C.card := by simpa [C, bareContacts] using hKRet
    have hRetC : 5 ≤ (C ∩ J).card := by
      have hPart := card_sdiff_add_card_inter C J
      rw [hCcard] at hPart
      omega
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G p) := by
      intro x hx
      have hxC := (mem_inter.mp hx).1
      have hxJ := (mem_inter.mp hx).2
      have hxKH := (mem_filter.mp hxC).1
      have hxLow := (mem_sdiff.mp hxKH).2
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ, hxLow⟩,
        (mem_filter.mp hxC).2⟩
    have h := card_le_card hSub
    change (C ∩ J).card ≤ bareContacts G (J \ H) p at h
    omega
  have hpU : p ∉ U := by
    intro hpU
    have hp8 := (mem_filter.mp hpU).2
    omega
  have hpJ : p ∉ J := by
    intro hpJ
    have hPos : 0 < bareContacts G (J \ H) p := by omega
    have hNon : ((J \ H).filter (Bare G p)).Nonempty := by
      apply card_pos.mp
      simpa [bareContacts] using hPos
    obtain ⟨x, hx⟩ := hNon
    exact (hJ hpJ (mem_sdiff.mp (mem_filter.mp hx).1).1 (mem_filter.mp hx).2.1.ne)
      (mem_filter.mp hx).2.1
  have hSelected : (J ∩ U).card ≤ 4 := by
    have hSub : J ∩ U ⊆ (K ∩ U) ∪ (J \ K) := by
      intro x hx
      by_cases hxK : x ∈ K
      · exact mem_union_left _ (mem_inter.mpr ⟨hxK, (mem_inter.mp hx).2⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hx).1, hxK⟩)
    have hKNew : (J \ K).card ≤ 2 := by simpa using hBounds.2.2
    have hKSelected' : (K ∩ U).card ≤ 2 := by simpa [U] using hKSelected
    calc
      (J ∩ U).card ≤ ((K ∩ U) ∪ (J \ K)).card := card_le_card hSub
      _ ≤ (K ∩ U).card + (J \ K).card := card_union_le _ _
      _ ≤ 4 := by omega
  have hProfile := rank_eleven_five_eights_terminal_contact_profile c hH hAlpha hMany
    hpH hpU hJ hJ11 hpJ
  have hContactPlus : 8 ≤ bareContacts G (J \ H) p + 3 := by omega
  have hEight : 8 ≤ 3 * (J ∩ U).card := hContactPlus.trans hProfile
  have hLower : 3 ≤ (J ∩ U).card := by omega
  refine ⟨J, hJ, hJ11, hRet, ?_, ?_⟩
  · simpa [U] using hLower
  · simpa [U] using hSelected

#print axioms rank_eleven_five_eights_nine_seven_second_successor_profile

end Erdos151.Order67
