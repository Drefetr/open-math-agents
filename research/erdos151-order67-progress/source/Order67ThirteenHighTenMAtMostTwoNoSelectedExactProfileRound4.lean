import Order67ThirteenHighTenMAtMostTwoNoSelectedTwoStepRound4

/-! Exact set profile of the surviving pinned terminal. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_two_step_exact_profile_round4
    {z w : Fin 67} (hz7 : spokes G H z = 7) (hz8 : bareDegree G z = 8)
    (hwH : w ∈ H) (hzw : Bare G z w) (hw8 : bareDegree G w = 8)
    {J : Finset (Fin 67)} (hChain : EnlargementChain (bareRow G z) J 2)
    (hwJ : w ∈ J) (hWidth : (J ∩ H).card = 5)
    (hSum : 42 ≤ ∑ x ∈ J ∩ H, bareDegree G x) :
    (J \ bareRow G z).card = 4 ∧ J \ bareRow G z ⊆ H ∧
    ((J ∩ bareRow G z) \ H).card = 5 ∧ bareContacts G J z = 6 ∧
    34 ≤ ∑ x ∈ J \ bareRow G z, bareDegree G x := by
  let A := bareRow G z
  have hAHigh : A ∩ H = {w} := by
    have hCut := bare_grade_spoke_split (G := G) (H := H) z
    have hEq : (A ∩ H).card = bareContacts G H z := by
      have hs : A ∩ H = H.filter (Bare G z) := by ext a; simp [A, bareRow, and_comm]
      rw [hs]; rfl
    rw [hz8, hz7, ← hEq] at hCut
    have hc : (A ∩ H).card = 1 := by omega
    have hw : w ∈ A ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hzw⟩, hwH⟩
    obtain ⟨a, ha⟩ := card_eq_one.mp hc
    have hwa : w = a := by simpa [ha] using hw
    simpa [hwa] using ha
  have hwA : w ∈ A := (mem_inter.mp (by rw [hAHigh]; simp : w ∈ A ∩ H)).1
  have hJAH : (J ∩ A) ∩ H = {w} := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ A ∩ H := mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).2, (mem_inter.mp hx).2⟩
      simpa [hAHigh] using hx'
    · intro hx
      have hxw : x = w := by simpa using hx
      subst x
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨hwJ, hwA⟩, hwH⟩
  have hNewHigh : (J ∩ H) \ A = J \ A ∩ H := by ext x; simp [and_assoc, and_left_comm, and_comm]
  have hHighPart := card_sdiff_add_card_inter (J ∩ H) A
  have hOldHigh : (J ∩ H) ∩ A = {w} := by rw [inter_assoc, inter_comm H A, ← inter_assoc, hJAH]
  rw [hWidth, hOldHigh] at hHighPart
  have hNewHighCard : ((J \ A) ∩ H).card = 4 := by rw [← hNewHigh]; simp at hHighPart; omega
  have hNewLe : (J \ A).card ≤ 4 := by have h := (enlargement_chain_bounds hChain).2.2; omega
  have hNewSub : J \ A ⊆ H := by
    have hs : (J \ A) ∩ H ⊆ J \ A := inter_subset_left
    have heq : (J \ A) ∩ H = J \ A := eq_of_subset_of_card_le hs (by omega)
    intro x hx; exact (mem_inter.mp (heq ▸ hx)).2
  have hNewCard : (J \ A).card = 4 := by
    have hs := card_le_card (inter_subset_left : (J \ A) ∩ H ⊆ J \ A)
    omega
  have hA8 : A.card = 8 := (TwelveHighUpper.bare_row_card z).trans hz8
  have hJ10 : J.card = 10 := by rw [(enlargement_chain_bounds hChain).1, hA8]
  have hParts := card_sdiff_add_card_inter J A
  have hOldCard : (J ∩ A).card = 6 := by omega
  have hOldLowParts := card_sdiff_add_card_inter (J ∩ A) H
  have hOldLow : ((J ∩ A) \ H).card = 5 := by rw [hJAH] at hOldLowParts; simp at hOldLowParts; omega
  have hContact : bareContacts G J z = 6 := by
    have heq : J.filter (Bare G z) = J ∩ A := by ext x; simp [A, bareRow]
    simpa [bareContacts, heq] using hOldCard
  have hSets : J ∩ H = insert w (J \ A) := by
    ext x
    constructor
    · intro hx
      have hxJ := (mem_inter.mp hx).1
      have hxH := (mem_inter.mp hx).2
      by_cases hxA : x ∈ A
      · have : x ∈ A ∩ H := mem_inter.mpr ⟨hxA, hxH⟩
        have : x = w := by simpa [hAHigh] using this
        simp [this]
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hxJ, hxA⟩)
    · intro hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_inter.mpr ⟨hwJ, hwH⟩
      · exact mem_inter.mpr ⟨(mem_sdiff.mp hx).1, hNewSub hx⟩
  have hwNot : w ∉ J \ A := by
    intro hw
    have hwA : w ∈ A ∩ H := by simpa [hAHigh]
    exact (mem_sdiff.mp hw).2 (mem_inter.mp hwA).1
  rw [hSets, sum_insert hwNot, hw8] at hSum
  refine ⟨hNewCard, hNewSub, hOldLow, hContact, ?_⟩
  change 34 ≤ ∑ x ∈ J \ A, bareDegree G x
  omega
#print axioms thirteen_ten_two_step_exact_profile_round4
end
end Erdos151.Order67.ElevenHighThirteen
