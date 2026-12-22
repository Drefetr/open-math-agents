import Order67ThirteenHighTwelveNoEightNoNineSevenLowCut
import Order67ThirteenHighTwelveNoEightNoNineSevenCompare
import Order67ThirteenHighTwelveNoEightNoALowEightTransfer

/-! Exclude grades at most nine when there is no (9,7) high. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open TwelveHighUpper (low_contacts_drop_at_most_one)

open Classical in
theorem rank_twelve_no_eight_no_nine_seven_low_dominates
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ w ∈ H, spokes G H w ≤ 7) (hB : ∀ w ∈ H, bareDegree G w ≤ 9)
    (hNoA : ∀ w ∈ H, spokes G H w = 7 → bareDegree G w ≤ 8)
    (hvH : v ∈ H) (hv7 : spokes G H v = 7) :
    let C := (lows H).filter (Bare G v)
    ∀ x ∈ lows H \ C, ∃ a ∈ C, G.Adj x a := by
  intro C x hx
  by_contra! hMiss
  let B := insert x C
  have hC7 : C.card = 7 := hv7
  have hBL : B ⊆ lows H := insert_subset (mem_sdiff.mp hx).1 (filter_subset _ _)
  have hB8 : B.card = 8 := by
    change (insert x C).card = 8
    rw [card_insert_of_notMem (mem_sdiff.mp hx).2, hC7]
  have hCInd : G.IsIndepSet C := bareNeighbors_independent G (lows H) v
  have hBInd : G.IsIndepSet B := indep_insert_of_misses hCInd hMiss
  have hRet : 7 ≤ bareContacts G (B \ H) v := by
    have hSub : C ⊆ (B \ H).filter (Bare G v) := by
      intro a ha
      have haB : a ∈ B := mem_insert_of_mem ha
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨haB, (mem_sdiff.mp (hBL haB)).2⟩, (mem_filter.mp ha).2⟩
    exact hC7.symm.le.trans (card_le_card hSub)
  have hRetB : 6 ≤ bareContacts G B v := by
    have hMono := card_le_card (filter_subset_filter (Bare G v) (sdiff_subset : B \ H ⊆ B))
    change bareContacts G (B \ H) v ≤ bareContacts G B v at hMono
    omega
  have hNL := rank_twelve_no_eight_noA_low_eight_not_local ctx hBInd hB8 hBL hvH hRetB
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hBInd hNL
  have hBWidth : (B ∩ H).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨haB, haH⟩ := mem_inter.mp ha
    exact (mem_sdiff.mp (hBL haB)).2 haH
  have hGain := enlargement_chain_high_count (H := H)
    (EnlargementChain.step hStep.size hStep.lost (.refl I))
  have hDrop := low_contacts_drop_at_most_one (H := H) v hStep
  have hSize := hStep.size
  exact rank_twelve_no_eight_no_nine_seven_near_impossible ctx hH hAlpha hSp hB hNoA hvH hv7 hI
    (Or.inl ⟨by omega, by omega, by omega⟩)

open Classical in
theorem rank_twelve_no_eight_grade_nine_or_below_with_no_nine_seven_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ w ∈ H, spokes G H w ≤ 7) (hB : ∀ w ∈ H, bareDegree G w ≤ 9)
    (hNoA : ∀ w ∈ H, spokes G H w = 7 → bareDegree G w ≤ 8) : False := by
  apply rank_twelve_no_eight_no_nine_seven_leaf_rows_impossible ctx hH hAlpha hSp hB hNoA
  intro v hvH hv7
  have hDom := rank_twelve_no_eight_no_nine_seven_low_dominates ctx hH hAlpha hSp hB hNoA hvH hv7
  have hCut := rank_twelve_no_eight_no_nine_seven_low_cut ctx hH hAlpha hSp hB hNoA hvH hv7
  obtain ⟨B, hBInd, _, hB8, hWidth, hRet, hNL⟩ :=
    rank_twelve_no_eight_noA_c7_private_low_eight ctx hH hvH hv7 hDom hCut
  exact rank_twelve_no_eight_no_nine_seven_leaf_maximum ctx hH hAlpha hSp hB hNoA
    hvH hv7 hBInd hNL hB8 hWidth hRet

#print axioms rank_twelve_no_eight_no_nine_seven_low_dominates
#print axioms rank_twelve_no_eight_grade_nine_or_below_with_no_nine_seven_impossible
end Erdos151.Order67
