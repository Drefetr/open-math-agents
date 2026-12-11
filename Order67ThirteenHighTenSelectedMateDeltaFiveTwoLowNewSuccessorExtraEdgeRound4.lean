import Order67ThirteenHighTenSelectedMateDeltaFiveTwoLowNineMarkPrivateExactRound4
/-! A genuinely new maximum successor must send another edge into the two old lows. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {K J B : Finset (Fin 67)} {z : Fin 67}
open Classical in
theorem thirteen_ten_two_low_new_successor_extra_old_low_edge_round4
    (hAlpha : G.indepNum = 10) (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    (hB : B ⊆ K \ J) (hB2 : B.card = 2) (hz : z ∈ J \ K) :
    ∃ x ∈ (J \ K).erase z, ∃ b ∈ B, G.Adj x b := by
  by_contra! hNo
  let D := (K \ J) \ B
  let P := (J \ K).erase z
  let Q := (K \ D) ∪ P
  have hDB : D ⊆ K := sdiff_subset.trans sdiff_subset
  have hPK : Disjoint (K \ D) P := by
    apply Finset.disjoint_left.mpr
    intro x hxK hxP
    exact (mem_sdiff.mp (mem_of_mem_erase hxP)).2 (mem_sdiff.mp hxK).1
  have hPind : G.IsIndepSet P := hJ.mono (coe_subset.mpr (erase_subset _ _ |>.trans sdiff_subset))
  have hKminus : G.IsIndepSet (↑(K \ D) : Set (Fin 67)) := hK.mono (coe_subset.mpr sdiff_subset)
  have hCross (a : Fin 67) (ha : a ∈ K \ D) (x : Fin 67) (hx : x ∈ P) : ¬ G.Adj a x := by
    have hxJ := (mem_sdiff.mp (mem_of_mem_erase hx)).1
    have haK := (mem_sdiff.mp ha).1
    have haD := (mem_sdiff.mp ha).2
    by_cases haJ : a ∈ J
    · intro hax
      exact hJ haJ hxJ hax.ne hax
    · have haB : a ∈ B := by
        by_contra haB
        exact haD (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨haK,haJ⟩,haB⟩)
      intro hax
      exact hNo x hx a haB hax.symm
  have hQind : G.IsIndepSet Q := by
    intro a ha x hx hne hax
    change a ∈ (K \ D) ∪ P at ha
    change x ∈ (K \ D) ∪ P at hx
    rcases mem_union.mp ha with haK | haP <;> rcases mem_union.mp hx with hxK | hxP
    · exact hKminus haK hxK hne hax
    · exact hCross a haK x hxP hax
    · exact hCross x hxK a haP hax.symm
    · exact hPind haP hxP hne hax
  have hPartK := card_sdiff_add_card_inter K J
  have hPartJ := card_sdiff_add_card_inter J K
  rw [inter_comm J K] at hPartJ
  have hDiff : (J \ K).card = (K \ J).card := by omega
  have hDcard : D.card + B.card = (K \ J).card := by
    have hh := card_sdiff_add_card_inter (K \ J) B
    rw [inter_eq_right.mpr hB] at hh
    exact hh
  have hPcard : P.card + 1 = (J \ K).card := by
    change ((J \ K).erase z).card + 1 = (J \ K).card
    rw [card_erase_of_mem hz]
    have hh : 0 < (J \ K).card := card_pos.mpr ⟨z,hz⟩
    omega
  have hQcard : Q.card = 11 := by
    change ((K \ D) ∪ P).card = 11
    rw [card_union_of_disjoint hPK,card_sdiff_of_subset hDB]
    omega
  have hh := hQind.card_le_indepNum
  rw [hQcard,hAlpha] at hh
  omega
#print axioms thirteen_ten_two_low_new_successor_extra_old_low_edge_round4
end
end Erdos151.Order67.ElevenHighThirteen
