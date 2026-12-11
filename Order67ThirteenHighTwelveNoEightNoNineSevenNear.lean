import Order67ThirteenHighTwelveNoEightNoNineSevenNoT

/-! Local near-spoke obstructions when grades are at most nine and A is absent. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (low_contacts_drop_at_most_one)

open Classical in
theorem rank_twelve_no_eight_no_nine_seven_local_near_impossible
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ w ∈ H, spokes G H w ≤ 7) (hB : ∀ w ∈ H, bareDegree G w ≤ 9)
    (hNoA : ∀ w ∈ H, spokes G H w = 7 → bareDegree G w ≤ 8)
    (hvH : v ∈ H) (hv7 : spokes G H v = 7)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J)
    (hCases :
      (J.card = 9 ∧ (J ∩ H).card ≤ 2 ∧ 5 ≤ bareContacts G (J \ H) v) ∨
      (J.card = 10 ∧ (J ∩ H).card ≤ 4 ∧ 4 ≤ bareContacts G (J \ H) v) ∨
      (J.card = 11 ∧ (J ∩ H).card ≤ 6 ∧ 3 ≤ bareContacts G (J \ H) v)) : False := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hg := (rank_twelve_no_eight_no_nine_seven_maximum ctx hH hAlpha hSp hB hNoA
    hI.isIndepSet (hI.card_eq.trans hAlpha)).2
  have hvRet : 0 < bareContacts G (J \ H) v := by
    rcases hCases with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ hvRet
  have hCost (w : Fin 67) (hwH : w ∈ H) (hw9 : bareDegree G w = 9) :
      2 ≤ 7 - spokes G H w := by
    have hwSp := hSp w hwH
    by_contra! h
    have hw6 : spokes G H w = 6 := by
      by_contra hh
      have := hNoA w hwH (by omega)
      omega
    exact rank_twelve_no_eight_no_nine_seven_no_nine_six ctx hH hAlpha hSp hB hNoA hwH hw9 hw6
  obtain ⟨hUpper, hBudget⟩ := rank_twelve_no_eight_no_nine_seven_budget ctx hH hSp hB hNoA
    hCost hJ (mem_sdiff.mpr ⟨hvH, hvJ⟩)
  simp [hv7] at hBudget
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ w ∈ J, bareDegree G w) = effective G J + _ at hRaw
  have hEx := single_le_sum (s := univ \ J) (f := fun w => bareContacts G J w - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvJ⟩)
  have hPart := bareContacts_partition (G := G) (I := J) (H := H) v
  have hCount := card_le_card (filter_subset _ (J ∩ H) :
    (J ∩ H).filter (fun w => bareDegree G w = 9) ⊆ J ∩ H)
  rcases hCases with ⟨hJ9, hWide, hRet⟩ | ⟨hJ10, hWide, hRet⟩ | ⟨hJ11, hWide, hRet⟩
  · have hf : 52 ≤ effective G J := effective_floor_at_local_nine ctx.fourFree ctx.no14 hJ hLocal hJ9
    omega
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten ctx.fourFree ctx.no14 hJ hLocal hJ10
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal hJ11
    omega

open Classical in
theorem rank_twelve_no_eight_no_nine_seven_near_impossible
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ w ∈ H, spokes G H w ≤ 7) (hB : ∀ w ∈ H, bareDegree G w ≤ 9)
    (hNoA : ∀ w ∈ H, spokes G H w = 7 → bareDegree G w ≤ 8)
    (hvH : v ∈ H) (hv7 : spokes G H v = 7) (hJ : G.IsIndepSet J)
    (hCases :
      (J.card = 9 ∧ (J ∩ H).card ≤ 2 ∧ 6 ≤ bareContacts G (J \ H) v) ∨
      (J.card = 10 ∧ (J ∩ H).card ≤ 4 ∧ 5 ≤ bareContacts G (J \ H) v) ∨
      (J.card = 11 ∧ (J ∩ H).card ≤ 6 ∧ 4 ≤ bareContacts G (J \ H) v)) : False := by
  have hStepData {I K : Finset (Fin 67)} (hStep : OrdinaryEnlargementStep G I K) :
      K.card = I.card + 1 ∧ (K ∩ H).card ≤ (I ∩ H).card + 2 ∧
        bareContacts G (I \ H) v ≤ bareContacts G (K \ H) v + 1 := by
    have hWidth := enlargement_chain_high_count (H := H)
      (EnlargementChain.step hStep.size hStep.lost (.refl K))
    have hRet := low_contacts_drop_at_most_one (H := H) v hStep
    exact ⟨hStep.size, by omega, by omega⟩
  let hLocalBad := fun {I : Finset (Fin 67)} =>
    rank_twelve_no_eight_no_nine_seven_local_near_impossible (J := I)
      ctx hH hAlpha hSp hB hNoA hvH hv7
  have hEleven {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI11 : I.card = 11)
      (hWidth : (I ∩ H).card ≤ 6) (hRet : 4 ≤ bareContacts G (I \ H) v) : False := by
    by_cases hLocal : OrdinaryLocal G I
    · exact hLocalBad hI hLocal (Or.inr (Or.inr ⟨hI11, hWidth, by omega⟩))
    obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hI hLocal
    obtain ⟨hSize, _, hLow⟩ := hStepData hStep
    have hvK := TwelveHighUpper.omitted_of_positive_low_contacts hK (by omega :
      0 < bareContacts G (K \ H) v)
    have hCap := thirteen_high_twelve_retained_contacts_le_two ctx hH hAlpha hSp hK
      (by omega : K.card = 12) (mem_sdiff.mpr ⟨hvH, hvK⟩)
    omega
  have hTen {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI10 : I.card = 10)
      (hWidth : (I ∩ H).card ≤ 4) (hRet : 5 ≤ bareContacts G (I \ H) v) : False := by
    by_cases hLocal : OrdinaryLocal G I
    · exact hLocalBad hI hLocal (Or.inr (Or.inl ⟨hI10, hWidth, by omega⟩))
    obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hI hLocal
    obtain ⟨hSize, hKWidth, hLow⟩ := hStepData hStep
    exact hEleven hK (by omega) (by omega) (by omega)
  rcases hCases with ⟨hJ9, hWidth, hRet⟩ | ⟨hJ10, hWidth, hRet⟩ | ⟨hJ11, hWidth, hRet⟩
  · by_cases hLocal : OrdinaryLocal G J
    · exact hLocalBad hJ hLocal (Or.inl ⟨hJ9, hWidth, by omega⟩)
    obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hJ hLocal
    obtain ⟨hSize, hKWidth, hLow⟩ := hStepData hStep
    exact hTen hK (by omega) (by omega) (by omega)
  · exact hTen hJ hJ10 hWidth hRet
  · exact hEleven hJ hJ11 hWidth hRet

#print axioms rank_twelve_no_eight_no_nine_seven_local_near_impossible
#print axioms rank_twelve_no_eight_no_nine_seven_near_impossible
end Erdos151.Order67
