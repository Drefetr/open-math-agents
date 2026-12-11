import Order67ThirteenHighTwelveNoEightLowTenDPrivateCount

/-! A (9,6) probe reaches a local ten or local eleven retaining low spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
theorem rank_twelve_no_eight_nine_six_successor_with_both_chains
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hdH : d ∈ H) (hd9 : bareDegree G d = 9) (hd6 : spokes G H d = 6)
    (hRowSum : (∑ z ∈ bareRow G d ∩ H, bareDegree G z) ≤ 28) :
    (∃ I : Finset (Fin 67), G.IsIndepSet I ∧ OrdinaryLocal G I ∧ I.card = 10 ∧
      (I ∩ H).card ≤ 5 ∧ 5 ≤ bareContacts G (I \ H) d ∧ 8 ≤ bareContacts G I d ∧
      EnlargementChain (bareRow G d) I 1) ∨
    (∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 11 ∧
      (J ∩ H).card ≤ 7 ∧ 4 ≤ bareContacts G (J \ H) d ∧ 7 ≤ bareContacts G J d ∧ EnlargementChain (bareRow G d) J 2) := by
  let B := bareRow G d
  have hB : G.IsIndepSet B := bare_row_independent d
  have hB9 : B.card = 9 := (bare_row_card d).trans hd9
  have hdB : d ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hWidth : (B ∩ H).card = 3 := by
    have hc := (bare_row_cut (G := G) (H := H) d).1
    change (B ∩ H).card + spokes G H d = bareDegree G d at hc
    omega
  have hRet : bareContacts G (B \ H) d = 6 := by
    have he : bareContacts G (B \ H) d = spokes G H d := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext z
      simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hAll : bareContacts G B d = 9 := by
    change (B.filter (Bare G d)).card = 9
    have he : B.filter (Bare G d) = B := filter_eq_self.mpr (fun z hz => (mem_filter.mp hz).2)
    rw [he, hB9]
  have hNotLocal : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hFloor : 52 ≤ effective G B := effective_floor_at_local_nine c.fourFree c.no14 hB hLocal hB9
    have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := B) (r := 10)
      (fun z hz => rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes (mem_inter.mp hz).2)
    have hCards := card_sdiff_add_card_inter B H
    have hLow := sum_le_sum (s := B \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const, smul_eq_mul] at hLow
    have hPart := sum_sdiff (f := fun x => bareDegree G x) (show B ∩ H ⊆ B from inter_subset_left)
    rw [sdiff_inter_self_left] at hPart
    change (∑ x ∈ B \ H, bareDegree G x) + (∑ x ∈ B ∩ H, bareDegree G x) = _ at hPart
    change (∑ x ∈ B ∩ H, bareDegree G x) ≤ 28 at hRowSum
    have hEx := single_le_sum (s := univ \ B) (f := fun z => bareContacts G B z - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hdB⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hB
    change (∑ z ∈ B, bareDegree G z) = effective G B + _ at hRaw
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hB hNotLocal
  have hI10 : I.card = 10 := by rw [hStep.size, hB9]
  have hDrop := low_contacts_drop_at_most_one (H := H) d hStep
  have hAllDrop := low_contacts_drop_at_most_one (H := ∅) d hStep
  simp only [sdiff_empty] at hAllDrop
  have hChain : EnlargementChain B I 1 := .step hStep.size hStep.lost (.refl I)
  have hIWidth := enlargement_chain_high_count (H := H) hChain
  by_cases hLocal : OrdinaryLocal G I
  . exact Or.inl ⟨I, hI, hLocal, hI10, by omega, by omega, by omega, hChain⟩
  . obtain ⟨J, hJ, hStep2⟩ := exists_ordinary_enlargement_step hI hLocal
    have hJ11 : J.card = 11 := by rw [hStep2.size, hI10]
    have hDrop2 := low_contacts_drop_at_most_one (H := H) d hStep2
    have hAllDrop2 := low_contacts_drop_at_most_one (H := ∅) d hStep2
    simp only [sdiff_empty] at hAllDrop2
    have hChain2 : EnlargementChain B J 2 := .step hStep.size hStep.lost (.step hStep2.size hStep2.lost (.refl J))
    have hJWidth := enlargement_chain_high_count (H := H) hChain2
    have hJLocal := retained_contacts_local_of_successor_cap hdH hJ (k := 2) (by omega)
      (fun K hK hKsize hdK => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hK (by omega) hdK)
    exact Or.inr ⟨J, hJ, hJLocal, hJ11, by omega, by omega, by omega, hChain2⟩

open Classical in
theorem rank_twelve_no_eight_nine_six_successor_with_chain
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hdH : d ∈ H) (hd9 : bareDegree G d = 9) (hd6 : spokes G H d = 6)
    (hRowSum : (∑ z ∈ bareRow G d ∩ H, bareDegree G z) ≤ 28) :
    (∃ I : Finset (Fin 67), G.IsIndepSet I ∧ OrdinaryLocal G I ∧ I.card = 10 ∧
      (I ∩ H).card ≤ 5 ∧ 5 ≤ bareContacts G (I \ H) d ∧ 8 ≤ bareContacts G I d) ∨
    (∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 11 ∧
      (J ∩ H).card ≤ 7 ∧ 4 ≤ bareContacts G (J \ H) d ∧ 7 ≤ bareContacts G J d ∧
      EnlargementChain (bareRow G d) J 2) := by
  rcases rank_twelve_no_eight_nine_six_successor_with_both_chains c hH hAlpha hSpokes
    hdH hd9 hd6 hRowSum with ⟨I, hI, hLocal, hI10, hWidth, hRet, hTotal, _⟩ | h
  · exact Or.inl ⟨I, hI, hLocal, hI10, hWidth, hRet, hTotal⟩
  · exact Or.inr h

#print axioms rank_twelve_no_eight_nine_six_successor_with_both_chains
#print axioms rank_twelve_no_eight_nine_six_successor_with_chain
end Erdos151.Order67
