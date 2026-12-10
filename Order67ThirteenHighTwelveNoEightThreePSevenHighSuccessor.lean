import Order67ThirteenHighTwelveNoEightThreePSixHighKeepOld

/-! A five-spoke grade-ten probe with grade-nine high spokes forces seven highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
theorem rank_twelve_three_p_five_spoke_seven_high_successor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp5 : spokes G H p = 5)
    (hOldGrade : ∀ x ∈ bareRow G p ∩ H, bareDegree G x ≤ 9) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ OrdinaryLocal G I ∧ I.card = 11 ∧
      (I ∩ H).card = 7 ∧ (bareRow G p ∩ H) ⊆ I ∧
      bareContacts G (I \ H) p = 4 ∧ 9 ≤ bareContacts G I p := by
  let B := bareRow G p
  let X := B ∩ H
  let Y := B \ H
  have hB : G.IsIndepSet B := bare_row_independent p
  have hB10 : B.card = 10 := (bare_row_card p).trans hp10
  have hpB : p ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hX5 : X.card = 5 := by
    have hc := (bare_row_cut (G := G) (H := H) p).1
    change X.card + spokes G H p = bareDegree G p at hc
    omega
  have hY5 : Y.card = 5 := by
    have hc := card_sdiff_add_card_inter B H
    change Y.card + X.card = B.card at hc
    omega
  have hOld : bareContacts G Y p = 5 := by
    change (Y.filter (Bare G p)).card = 5
    have he : Y.filter (Bare G p) = Y := filter_eq_self.mpr (fun z hz => (mem_filter.mp (mem_sdiff.mp hz).1).2)
    rw [he, hY5]
  have hAll : bareContacts G B p = 10 := by
    change (B.filter (Bare G p)).card = 10
    have he : B.filter (Bare G p) = B := filter_eq_self.mpr (fun z hz => (mem_filter.mp hz).2)
    rw [he, hB10]
  change (B ∩ H).card = 5 at hX5
  change (B \ H).card = 5 at hY5
  change bareContacts G (B \ H) p = 5 at hOld
  have hX5prime : X.card = 5 := hX5
  have hY5prime : Y.card = 5 := hY5
  have hNotLocal : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hFloor : 63 ≤ effective G B := effective_floor_at_local_ten c.fourFree c.no14 hB hLocal hB10
    have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := B) (r := 9) hOldGrade
    have hCards := card_sdiff_add_card_inter B H
    have hEx := single_le_sum (s := univ \ B) (f := fun z => bareContacts G B z - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨ mem_univ _, hpB ⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hB
    change (∑ z ∈ B, bareDegree G z) = effective G B + _ at hRaw
    change Y.card + X.card = B.card at hCards
    omega
  obtain ⟨ I, hI, hStep ⟩ := exists_ordinary_enlargement_step hB hNotLocal
  have hI11 : I.card = 11 := by rw [hStep.size, hB10]
  have hDrop := low_contacts_drop_at_most_one (H := H) p hStep
  have hAllDrop := low_contacts_drop_at_most_one (H := ∅) p hStep
  simp only [sdiff_empty] at hAllDrop
  have hIRet : 4 ≤ bareContacts G (I \ H) p := by omega
  have hIAll : 9 ≤ bareContacts G I p := by omega
  have hChain : EnlargementChain B I 1 := .step hStep.size hStep.lost (.refl I)
  have hIWidth := enlargement_chain_high_count (H := H) hChain
  change (I ∩ H).card + (X \ I).card ≤ X.card + 2 * 1 at hIWidth
  have hDisj : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro z hzX hzY
    exact (mem_sdiff.mp hzY).2 (mem_inter.mp hzX).2
  have hWidth7 : (I ∩ H).card = 7 := by
    by_contra hn
    have hh : (I ∩ H).card ≤ 6 := by omega
    by_cases hKeep : X ⊆ I
    . have hXsub : X ⊆ I ∩ H := by
        intro z hz
        exact mem_inter.mpr ⟨ hKeep hz, (mem_inter.mp hz).2 ⟩
      exact rank_twelve_no_eight_no_eleven_six_high_keep_five_old c hH hAlpha hSpokes
        hpH hI hI11 hh hIRet hIAll hXsub hX5 hOldGrade
    . have hLostPos : 0 < (X \ I).card := by
        apply card_pos.mpr
        exact nonempty_iff_ne_empty.mpr (fun he => hKeep (sdiff_eq_empty_iff_subset.mp he))
      have hKeepL := enlargement_chain_retains_lows (H := X) (L := Y) hChain
        (show X ⊆ B from inter_subset_left) (show Y ⊆ B from sdiff_subset) hDisj
      have hEq : (Y ∩ I).card = bareContacts G (I \ H) p := by
        unfold bareContacts
        congr 1
        ext z
        simp only [Y, B, bareRow, mem_inter, mem_sdiff, mem_filter, mem_univ, true_and]
        tauto
      have hRet5 : 5 ≤ bareContacts G (I \ H) p := by omega
      exact rank_twelve_no_eight_no_eleven_six_high_five_low_nine_total c hH hAlpha hSpokes
        hpH hI hI11 hh hRet5 hIAll
  have hLostZero : (X \ I).card = 0 := by omega
  have hKeep : X ⊆ I := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLostZero)
  have hCards := card_sdiff_add_card_inter I H
  have hRetEq : bareContacts G (I \ H) p = 4 := by
    have hc := card_le_card (filter_subset (Bare G p) (I \ H))
    change bareContacts G (I \ H) p ≤ (I \ H).card at hc
    omega
  have hLocal := retained_contacts_local_of_successor_cap hpH hI (k := 2) (by omega)
    (fun J hJ hJsize hpJ => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hJ (by omega) hpJ)
  exact ⟨ I, hI, hLocal, hI11, hWidth7, hKeep, hRetEq, hIAll ⟩

#print axioms rank_twelve_three_p_five_spoke_seven_high_successor
end Erdos151.Order67
