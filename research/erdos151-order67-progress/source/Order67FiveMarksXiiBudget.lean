import Order67BarePacking

/-! Arithmetic extracted from the five-mark XII budget. -/

namespace Erdos151.Order67

/-- Once selected and omitted high counts are recorded explicitly, the
reduced packing inequality yields the additive form of the XII deficit bound. -/
theorem five_marks_xii_budget_arithmetic
    (k m o delta sigma tau : Nat)
    (hOmitted : k + o = m)
    (hTau : tau <= o)
    (hBudget : 84 + 2 * o + sigma + delta <=
      88 + k + tau) :
    2 * m + delta + sigma <= 4 + 3 * k + tau /\ tau <= m - k := by
  omega

/-- At exactly one selected mark, the five-mark budget forces at least three
omitted marks to have a selected-high contact. -/
theorem five_marks_xii_one_mark_tau_ge_three
    (delta sigma tau : Nat)
    (hBudget : delta + sigma + 6 <= 3 + tau) :
    3 <= tau := by
  have h := Nat.zero_le (delta + sigma)
  omega

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- The global XII marked budget for an arbitrary collection of eight-spoke
marks. `tau` counts selected-high contacts from omitted marks, so isolated
marks require no mate choice. -/
theorem twelve_eight_spoke_budget_by_omitted_marks
    {I H M : Finset (Fin n)}
    (hI : G.IsIndepSet I) (hIsize : I.card = 12) (hHsize : H.card = 14)
    (hMsub : M ⊆ H)
    (hLow : ∀ z ∈ I \ H, bareDegree G z ≤ 5)
    (hFloor : 84 ≤ ∑ z ∈ univ \ I, min (bareContacts G I z) 2)
    (hMarkSpokes : ∀ z ∈ I ∩ H, z ∈ M → bareContacts G (univ \ H) z = 8)
    (hNonmarkSpokes : ∀ z ∈ I ∩ H, z ∉ M → bareContacts G (univ \ H) z ≤ 7)
    (hOmittedMarkCap : ∀ z ∈ H \ I, z ∈ M → bareContacts G (I ∩ H) z ≤ 1) :
    let S := I ∩ H
    let W := S \ M
    let k := (S ∩ M).card
    let delta := ∑ z ∈ W, (7 - bareContacts G (univ \ H) z)
    let sigma := ∑ z ∈ H \ (M ∪ S), (2 - bareContacts G S z)
    let tau := ∑ z ∈ M \ I, bareContacts G S z
    2 * M.card + delta + sigma ≤ 4 + 3 * k + tau ∧ tau ≤ M.card - k := by
  classical
  let S := I ∩ H
  let W := S \ M
  let A := S ∩ M
  let k := A.card
  let delta := ∑ z ∈ W, (7 - bareContacts G (univ \ H) z)
  let sigma := ∑ z ∈ H \ (M ∪ S), (2 - bareContacts G S z)
  let B := M \ I
  let tau := ∑ z ∈ B, bareContacts G S z
  let shortage (z : Fin n) := 2 - bareContacts G S z
  let spokes (z : Fin n) := bareContacts G (univ \ H) z
  have hLcard : (I \ H).card + S.card = 12 := by
    simpa [S] using (card_sdiff_add_card_inter I H).trans hIsize
  have hYcard : (H \ I).card + S.card = 14 := by
    simpa [S, inter_comm H I] using (card_sdiff_add_card_inter H I).trans hHsize
  have hPack := bare_packing_marked_cap (M := (∅ : Finset (Fin n))) hI hLow
  simp only [notMem_empty, if_false] at hPack
  rw [bareDegree_sum_eq_effective_add_excess hI] at hPack
  have hBudget : 84 + (∑ z ∈ H \ I, shortage z) ≤
      5 * (I \ H).card + (∑ z ∈ S, spokes z) + 2 * (H \ I).card := by
    dsimp [S, shortage, spokes] at hPack ⊢
    omega
  have hParts : (M \ I) ∪ (H \ (M ∪ S)) = H \ I := by
    ext z
    simp only [mem_union, mem_sdiff, mem_inter, S]
    constructor
    · rintro (⟨hm, hni⟩ | ⟨hh, hnot⟩)
      · exact ⟨hMsub hm, hni⟩
      · refine ⟨hh, ?_⟩
        intro hi
        exact (not_or.mp hnot).2 ⟨hi, hh⟩
    · rintro ⟨hh, hni⟩
      by_cases hm : z ∈ M
      · exact Or.inl ⟨hm, hni⟩
      · exact Or.inr ⟨hh, not_or.mpr ⟨hm, fun hs => hni hs.1⟩⟩
  have hDisj : Disjoint B (H \ (M ∪ S)) := by
    apply Finset.disjoint_left.mpr
    intro z hzB hzC
    exact (mem_sdiff.mp hzC).2 (Finset.mem_union_left _ (mem_sdiff.mp hzB).1)
  have hShortSplit :
      (∑ z ∈ H \ I, shortage z) = (∑ z ∈ B, shortage z) + sigma := by
    rw [← hParts, sum_union hDisj]
  have hMarkIdentity : (∑ z ∈ B, shortage z) + tau = 2 * B.card := by
    have hPoint : ∀ z ∈ B, shortage z + bareContacts G S z = 2 := by
      intro z hz
      have hzY : z ∈ H \ I := by
        exact mem_sdiff.mpr ⟨hMsub (mem_sdiff.mp hz).1, (mem_sdiff.mp hz).2⟩
      have hzM := (mem_sdiff.mp hz).1
      have hCap := hOmittedMarkCap z hzY hzM
      dsimp [shortage]
      exact Nat.sub_add_cancel (Nat.le_trans hCap (by decide))
    rw [← sum_add_distrib]
    calc
      _ = ∑ _z ∈ B, (2 : Nat) := by
        apply sum_congr rfl
        intro z hz
        exact hPoint z hz
      _ = _ := by simp [Nat.mul_comm]
  have hBOcard : B.card + k = M.card := by
    have h := card_sdiff_add_card_inter M I
    rw [inter_comm M I] at h
    have hA : A.card = (I ∩ M).card := by
      apply congrArg Finset.card
      ext z
      simp only [mem_inter, A, S]
      constructor
      · rintro ⟨⟨hi, hh⟩, hm⟩
        exact ⟨hi, hm⟩
      · rintro ⟨hi, hm⟩
        exact ⟨⟨hi, hMsub hm⟩, hm⟩
    rw [← hA] at h
    dsimp [k]
    omega
  have hSelectedSplit : A ∪ W = S := by
    ext z
    simp only [mem_union, mem_inter, mem_sdiff, A, W]
    tauto
  have hAWdisj : Disjoint A W := by
    apply Finset.disjoint_left.mpr
    intro z hzA hzW
    exact (mem_sdiff.mp hzW).2 (mem_inter.mp hzA).2
  have hMarkSpokes : (∑ z ∈ A, spokes z) = 8 * k := by
    calc
      _ = ∑ _z ∈ A, (8 : Nat) := by
        apply sum_congr rfl
        intro z hz
        have hzS := (mem_inter.mp hz).1
        have hzM := (mem_inter.mp hz).2
        simp only [spokes]
        rw [hMarkSpokes z hzS hzM]
      _ = _ := by simp [k, Nat.mul_comm]
  have hNonmarkSpokes :
      (∑ z ∈ W, spokes z) + delta = 7 * W.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _z ∈ W, (7 : Nat) := by
        apply sum_congr rfl
        intro z hz
        have hzS := (mem_sdiff.mp hz).1
        have hzM := (mem_sdiff.mp hz).2
        have h := hNonmarkSpokes z hzS hzM
        dsimp [spokes, delta]
        omega
      _ = _ := by simp [Nat.mul_comm]
  have hSelectedSpokes :
      (∑ z ∈ S, spokes z) + delta = 8 * k + 7 * W.card := by
    rw [← hSelectedSplit, sum_union hAWdisj]
    dsimp [delta]
    omega
  have hKW : k + W.card = S.card := by
    have h := card_sdiff_add_card_inter S M
    change (S \ M).card + (S ∩ M).card = S.card at h
    dsimp [k, A, W]
    omega
  have hBudgetSplit :
      84 + (∑ z ∈ B, shortage z) + sigma ≤
        5 * (I \ H).card + 2 * (H \ I).card + (∑ z ∈ S, spokes z) := by
    rw [hShortSplit] at hBudget
    omega
  have hCounts :
      5 * (I \ H).card + 2 * (H \ I).card + 8 * k + 7 * W.card = 88 + k := by
    have hLow' : (I \ H).card + k + W.card = 12 := by omega
    have hHigh' : (H \ I).card + k + W.card = 14 := by omega
    omega
  have hArithmetic :
      84 + 2 * B.card + sigma + delta ≤
        88 + k + tau := by
    omega
  have hTauLe : tau ≤ B.card := by
    dsimp [tau]
    calc
      _ ≤ ∑ _z ∈ B, (1 : Nat) := by
        apply sum_le_sum
        intro z hz
        have hzY : z ∈ H \ I := by
          exact mem_sdiff.mpr ⟨hMsub (mem_sdiff.mp hz).1, (mem_sdiff.mp hz).2⟩
        exact hOmittedMarkCap z hzY (mem_sdiff.mp hz).1
      _ = _ := by simp
  have hBOcard' : k + B.card = M.card := by omega
  have hArith := five_marks_xii_budget_arithmetic k M.card B.card delta sigma tau
    hBOcard' hTauLe hArithmetic
  change 2 * M.card + delta + sigma ≤ 4 + 3 * k + tau ∧ tau ≤ M.card - k
  exact hArith

/-- Five eight-spoke marks specialize the arbitrary-mark budget and imply
that at least one mark is selected. -/
theorem five_marks_xii_budget
    {I H M : Finset (Fin n)}
    (hI : G.IsIndepSet I) (hIsize : I.card = 12) (hHsize : H.card = 14)
    (hMsub : M ⊆ H) (hMsize : M.card = 5)
    (hLow : ∀ z ∈ I \ H, bareDegree G z ≤ 5)
    (hFloor : 84 ≤ ∑ z ∈ univ \ I, min (bareContacts G I z) 2)
    (hMarkSpokes : ∀ z ∈ I ∩ H, z ∈ M → bareContacts G (univ \ H) z = 8)
    (hNonmarkSpokes : ∀ z ∈ I ∩ H, z ∉ M → bareContacts G (univ \ H) z ≤ 7)
    (hOmittedMarkCap : ∀ z ∈ H \ I, z ∈ M → bareContacts G (I ∩ H) z ≤ 1) :
    let S := I ∩ H
    let W := S \ M
    let k := (S ∩ M).card
    let delta := ∑ z ∈ W, (7 - bareContacts G (univ \ H) z)
    let sigma := ∑ z ∈ H \ (M ∪ S), (2 - bareContacts G S z)
    let tau := ∑ z ∈ M \ I, bareContacts G S z
    6 + delta + sigma ≤ 3 * k + tau ∧ tau ≤ 5 - k ∧ k ≥ 1 := by
  classical
  have hGen := twelve_eight_spoke_budget_by_omitted_marks
    hI hIsize hHsize hMsub hLow hFloor hMarkSpokes hNonmarkSpokes hOmittedMarkCap
  dsimp only at hGen
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The four-mark specialization has the additive deficit bound used in the
next exact-high branch. -/
theorem four_marks_xii_budget
    {I H M : Finset (Fin n)}
    (hI : G.IsIndepSet I) (hIsize : I.card = 12) (hHsize : H.card = 14)
    (hMsub : M ⊆ H) (hMsize : M.card = 4)
    (hLow : ∀ z ∈ I \ H, bareDegree G z ≤ 5)
    (hFloor : 84 ≤ ∑ z ∈ univ \ I, min (bareContacts G I z) 2)
    (hMarkSpokes : ∀ z ∈ I ∩ H, z ∈ M → bareContacts G (univ \ H) z = 8)
    (hNonmarkSpokes : ∀ z ∈ I ∩ H, z ∉ M → bareContacts G (univ \ H) z ≤ 7)
    (hOmittedMarkCap : ∀ z ∈ H \ I, z ∈ M → bareContacts G (I ∩ H) z ≤ 1) :
    let S := I ∩ H
    let W := S \ M
    let k := (S ∩ M).card
    let delta := ∑ z ∈ W, (7 - bareContacts G (univ \ H) z)
    let sigma := ∑ z ∈ H \ (M ∪ S), (2 - bareContacts G S z)
    let tau := ∑ z ∈ M \ I, bareContacts G S z
    4 + delta + sigma ≤ 3 * k + tau ∧ tau ≤ 4 - k := by
  classical
  have hGen := twelve_eight_spoke_budget_by_omitted_marks
    hI hIsize hHsize hMsub hLow hFloor hMarkSpokes hNonmarkSpokes hOmittedMarkCap
  dsimp only at hGen
  refine ⟨?_, ?_⟩ <;> omega

end Erdos151.Order67
