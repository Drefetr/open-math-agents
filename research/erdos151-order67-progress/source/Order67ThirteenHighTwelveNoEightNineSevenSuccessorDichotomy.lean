import Order67ThirteenHighTwelveNoEightNineSixPure

/-! Each (9,7) probe reaches either the tight local ten or a six-high eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
theorem rank_twelve_no_eight_nine_seven_successor_dichotomy
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7) :
    (∃ I : Finset (Fin 67), G.IsIndepSet I ∧ OrdinaryLocal G I ∧ I.card = 10 ∧
      (I ∩ H).card = 4 ∧ (bareRow G a ∩ H) ⊆ I ∧
      6 ≤ bareContacts G (I \ H) a ∧ 8 ≤ bareContacts G I a) ∨
    (∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 11 ∧
      (J ∩ H).card = 6 ∧ (bareRow G a ∩ H) ⊆ J ∧
      5 ≤ bareContacts G (J \ H) a ∧ 7 ≤ bareContacts G J a) := by
  let B := bareRow G a
  have haH := haH
  have hB : G.IsIndepSet B := bare_row_independent a
  have hB9 : B.card = 9 := (bare_row_card a).trans ha9
  have haB : a ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hWidth : (B ∩ H).card = 2 := by
    have hc := (bare_row_cut (G := G) (H := H) a).1
    change (B ∩ H).card + spokes G H a = bareDegree G a at hc
    omega
  have hRet : bareContacts G (B \ H) a = 7 := by
    have he : bareContacts G (B \ H) a = spokes G H a := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext z
      simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hAll : bareContacts G B a = 9 := by
    change (B.filter (Bare G a)).card = 9
    have he : B.filter (Bare G a) = B := filter_eq_self.mpr (fun z hz => (mem_filter.mp hz).2)
    rw [he, hB9]
  have hNotLocal : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hFloor : 52 ≤ effective G B := effective_floor_at_local_nine c.fourFree c.no14 hB hLocal hB9
    have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := B) (r := 10)
      (fun z hz => rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes (mem_inter.mp hz).2)
    have hCards := card_sdiff_add_card_inter B H
    have hEx := single_le_sum (s := univ \ B) (f := fun z => bareContacts G B z - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨ mem_univ _, haB ⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hB
    change (∑ z ∈ B, bareDegree G z) = effective G B + _ at hRaw
    omega
  obtain ⟨ I, hI, hStep ⟩ := exists_ordinary_enlargement_step hB hNotLocal
  have hI10 : I.card = 10 := by rw [hStep.size, hB9]
  have hDrop := low_contacts_drop_at_most_one (H := H) a hStep
  have hAllDrop := low_contacts_drop_at_most_one (H := ∅) a hStep
  simp only [sdiff_empty] at hAllDrop
  have hIRet : 6 ≤ bareContacts G (I \ H) a := by omega
  have hIAll : 8 ≤ bareContacts G I a := by omega
  have hChain : EnlargementChain B I 1 := .step hStep.size hStep.lost (.refl I)
  have hIWidth := enlargement_chain_high_count (H := H) hChain
  by_cases hLocal : OrdinaryLocal G I
  . have hFour : (I ∩ H).card = 4 := by
      by_contra hn
      have hh : (I ∩ H).card ≤ 3 := by omega
      exact rank_twelve_no_local_ten_three_highs_six_low_eight_total c hH hAlpha hSpokes
        haH hI hLocal hI10 hh hIRet hIAll
    have hLost : ((B ∩ H) \ I).card = 0 := by omega
    have hKeep : B ∩ H ⊆ I := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost)
    exact Or.inl ⟨ I, hI, hLocal, hI10, hFour, hKeep, hIRet, hIAll ⟩
  . obtain ⟨ J, hJ, hStep2 ⟩ := exists_ordinary_enlargement_step hI hLocal
    have hJ11 : J.card = 11 := by rw [hStep2.size, hI10]
    have hDrop2 := low_contacts_drop_at_most_one (H := H) a hStep2
    have hAllDrop2 := low_contacts_drop_at_most_one (H := ∅) a hStep2
    simp only [sdiff_empty] at hAllDrop2
    have hJRet : 5 ≤ bareContacts G (J \ H) a := by omega
    have hJAll : 7 ≤ bareContacts G J a := by omega
    have hChain2 : EnlargementChain B J 2 := .step hStep.size hStep.lost (.step hStep2.size hStep2.lost (.refl J))
    have hJWidth := enlargement_chain_high_count (H := H) hChain2
    have hSix : (J ∩ H).card = 6 := by
      by_contra hn
      have hh : (J ∩ H).card ≤ 5 := by omega
      exact rank_twelve_no_eleven_five_highs_five_low_seven_total c hH hAlpha hSpokes
        haH hJ hJ11 hh hJRet hJAll
    have hLost : ((B ∩ H) \ J).card = 0 := by omega
    have hKeep : B ∩ H ⊆ J := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost)
    have hJLocal := retained_contacts_local_of_successor_cap haH hJ (k := 2) (by omega)
      (fun K hK hKsize haK => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hK (by omega) haK)
    exact Or.inr ⟨ J, hJ, hJLocal, hJ11, hSix, hKeep, hJRet, hJAll ⟩

#print axioms rank_twelve_no_eight_nine_seven_successor_dichotomy
end Erdos151.Order67
