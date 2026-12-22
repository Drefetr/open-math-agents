import Order67ThirteenHighTwelveWordIntervals
import Order67ThirteenHighTwelveWordRootProof

/-! Sound pruning of an interval of support masks containing an actual probe. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset RankTwelveWord

def wordSubset (s t : ℕ) : Prop := ∀ i : Fin 13, s.testBit i = true → t.testBit i = true

theorem wordSubset_count {s t : ℕ} (h : wordSubset s t) : pop13 s ≤ pop13 t := by
  simp only [pop13_correct,bitCount_eq_card]
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,h i (mem_filter.mp hi).2⟩

theorem wordSubset_contacts (a : ℕ) {s t : ℕ} (h : wordSubset s t) :
    pop13 (a &&& s) ≤ pop13 (a &&& t) := by
  apply wordSubset_count
  intro i hi
  simp only [Nat.testBit_and,Bool.and_eq_true] at hi ⊢
  exact ⟨hi.1,h i hi.2⟩

theorem anyBelow_witness {p : ℕ → Bool} {n : ℕ} (h : anyBelow p n = true) :
    ∃ k < n, p k = true := by
  by_contra! hh
  have he := anyBelow_eq_false n (fun i hi => Bool.eq_false_iff.mpr (hh i hi))
  rw [he] at h
  contradiction

theorem intervalCost_le (a c : Array ℕ) (x : ℕ) {lo s hi : ℕ}
    (hl : wordSubset lo s) (hu : wordSubset s hi) :
    sumBelow (cutCost a c x lo hi) 13 ≤ sumBelow (fun j =>
      if s.testBit j then 7-(row c j-pop13 (row a j))
      else if j = x then 0 else 2-pop13 (row a j &&& s)) 13 := by
  rw [sumBelow_eq_fin,sumBelow_eq_fin]
  apply sum_le_sum
  intro j _
  unfold cutCost
  dsimp only
  by_cases hj : s.testBit j = true
  · simp only [hj,hu j hj,if_true]
    split
    · exact le_rfl
    · exact min_le_left _ _
  · have hLo := Bool.eq_false_iff.mpr (fun hm => hj (hl j hm))
    simp only [hLo,hj,Bool.false_eq_true,if_false]
    have hO : (if j.val = x then 0 else 2-pop13 (row a j &&& hi)) ≤
          (if j.val = x then 0 else 2-pop13 (row a j &&& s)) := by
      split
      · exact le_rfl
      · exact Nat.sub_le_sub_left (wordSubset_contacts (row a j) hu) 2
    split
    · exact (min_le_right _ _).trans hO
    · exact hO

theorem intervalLeaves_le (a c : Array ℕ) {s hi : ℕ} (hu : wordSubset s hi) :
    sumBelow (fun j => if s.testBit j && (pop13 (row a j) == 1) && decide (8 ≤ row c j) then 1 else 0) 13 ≤
    sumBelow (fun j => if hi.testBit j && (pop13 (row a j) == 1) && decide (8 ≤ row c j) then 1 else 0) 13 := by
  rw [sumBelow_eq_fin,sumBelow_eq_fin]
  apply sum_le_sum
  intro j _
  by_cases hj : s.testBit j = true
  · simp only [hj,hu j hj,le_refl]
  · simp [Bool.eq_false_iff.mpr hj]

theorem costBeforeChoices_le (a c : Array ℕ) (x : ℕ) {lo s hi : ℕ}
    (hl : wordSubset lo s) (hu : wordSubset s hi) :
    sumBelow (costBeforeChoices a c x lo hi) 13 ≤ sumBelow (fun j =>
      if s.testBit j then 7-(row c j-pop13 (row a j))
      else if j = x then 0 else 2-pop13 (row a j &&& s)) 13 + 2*(pop13 s-pop13 lo) := by
  let L := univ.filter (fun i : Fin 13 => lo.testBit i = true)
  let S := univ.filter (fun i : Fin 13 => s.testBit i = true)
  have hSub : L ⊆ S := fun j hh => mem_filter.mpr ⟨mem_univ _,hl j (mem_filter.mp hh).2⟩
  have hCard (m : ℕ) := (pop13_correct m).trans (bitCount_eq_card m)
  have hCost (j : Fin 13) : costBeforeChoices a c x lo hi j ≤
      (if s.testBit j then 7-(row c j-pop13 (row a j))
        else if j.val = x then 0 else 2-pop13 (row a j &&& s)) + (if j ∈ S \ L then 2 else 0) := by
    unfold costBeforeChoices
    by_cases hj : lo.testBit j = true
    · simp [hj,hl j hj,L,S]
    · by_cases hm : s.testBit j = true
      · have hDiff : j ∈ S \ L := by simp [S,L,hj,hm]
        rw [if_neg hj,if_pos hm,if_pos hDiff]
        split <;> omega
      · have hDiff : j ∉ S \ L := by simp [S,hm]
        rw [if_neg hj,if_neg hm,if_neg hDiff,add_zero]
        by_cases hRoot : j.val = x
        · rw [if_pos hRoot,if_pos hRoot]
        · rw [if_neg hRoot,if_neg hRoot]
          exact Nat.sub_le_sub_left (wordSubset_contacts (row a j) hu) 2
  have hh := sum_le_sum (s := (univ : Finset (Fin 13))) (fun j _ => hCost j)
  rw [sum_add_distrib,← sum_filter,sum_const] at hh
  have hFilter : univ.filter (fun j => j ∈ S \ L) = S \ L := by ext j; simp
  rw [hFilter,card_sdiff_of_subset hSub,smul_eq_mul,Nat.mul_comm _ 2] at hh
  rw [sumBelow_eq_fin,sumBelow_eq_fin,hCard,hCard]
  exact hh

theorem mayReach_of_endpoint (a c : Array ℕ) (x b k : ℕ) (hk : k < 4) {lo s hi : ℕ}
    (hl : wordSubset lo s) (hu : wordSubset s hi) (he : endpointAt a c x b s (9+k) = true) :
    mayReach a c x b lo hi = true := by
  unfold mayReach
  dsimp only
  apply anyBelow_of_mem hk
  apply decide_eq_true
  unfold endpointAt at he
  dsimp only at he
  obtain ⟨hFirst,hCost⟩ := Bool.and_eq_true_iff.mp he
  obtain ⟨hBasic,hLeaf⟩ := Bool.and_eq_true_iff.mp hFirst
  obtain ⟨hb,hw,hd,hw',hq⟩ := of_decide_eq_true hBasic
  have hCost' := of_decide_eq_true hCost
  have hwLe := wordSubset_count hl
  have htLe := wordSubset_contacts (row a x) hu
  have hcLe := intervalCost_le a c x hl hu
  have hBefore := costBeforeChoices_le a c x hl hu
  refine ⟨hb,by omega,by omega,by omega,by omega,?_,?_,?_⟩
  · intro hn
    have hActual : 4 ≤ sumBelow (fun j => if s.testBit j && (pop13 (row a j) == 1) &&
        decide (8 ≤ row c j) then 1 else 0) 13 := by simpa [hn] using hLeaf
    exact hActual.trans (intervalLeaves_le a c hu)
  · omega
  · omega

theorem removeBits_test (hi bits j : ℕ) :
    (removeBits hi bits).testBit j = (hi.testBit j && !bits.testBit j) := by
  simp only [removeBits,Nat.testBit_xor,Nat.testBit_and]
  cases hi.testBit j <;> cases bits.testBit j <;> rfl

theorem row_disjoint_of_independent {a : Array ℕ} {s : ℕ}
    (h : independent a s = true) {v : ℕ} (hv : v < 13) (hs : s.testBit v = true) :
    row a v &&& s = 0 := by
  by_contra hn
  have hit := anyBelow_of_mem (p := fun i => s.testBit i && decide (row a i &&& s ≠ 0)) hv
    (by simp [hs,hn])
  unfold independent at h
  rw [hit] at h
  contradiction

theorem intervalSearch_of_endpoint (a c : Array ℕ) (x b k : ℕ) (hk : k < 4) (s : ℕ)
    (hInd : independent a s = true) (he : endpointAt a c x b s (9+k) = true)
    (depth v lo hi : ℕ) (hSize : v+depth ≤ 13) (hl : wordSubset lo s) (hu : wordSubset s hi) :
    intervalSearch a c x b depth v lo hi = true := by
  induction depth generalizing v lo hi with
  | zero => exact mayReach_of_endpoint a c x b k hk hl hu he
  | succ depth ih =>
    have hMay := mayReach_of_endpoint a c x b k hk hl hu he
    simp only [intervalSearch,hMay,Bool.not_true,Bool.false_eq_true,if_false]
    split
    next => exact ih (v+1) lo hi (by omega) hl hu
    next =>
      by_cases hIn : s.testBit v = true
      · apply Bool.or_eq_true_iff.mpr
        left
        apply ih (v+1) _ _ (by omega)
        · intro j hj
          simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hj
          rcases hj with h | h
          · exact hl j h
          · simpa [← h] using hIn
        · intro j hj
          have hd := row_disjoint_of_independent hInd (by omega : v < 13) hIn
          have hm := congrArg (fun m : ℕ => m.testBit j) hd
          simp only [Nat.testBit_and,hj,Bool.and_true,Nat.zero_testBit] at hm
          simp [removeBits_test,hu j hj,hm]
      · apply Bool.or_eq_true_iff.mpr
        right
        apply ih (v+1) _ _ (by omega) hl
        intro j hj
        have hvj : v ≠ j.val := fun h => hIn (h ▸ hj)
        simp [removeBits_test,hu j hj,Nat.testBit_two_pow,hvj]

theorem fastRoot_of_word {a c : Array ℕ} (x b : ℕ)
    (h : rootWindow a c x b = true) : fastRootWindow a c x b = true := by
  obtain ⟨s,hs,hAt⟩ := anyBelow_witness h
  change rootAt a c x b s = true at hAt
  simp only [rootAt,Bool.and_eq_true] at hAt
  obtain ⟨k,hk,he⟩ := anyBelow_witness hAt.2
  apply intervalSearch_of_endpoint a c x b k hk s hAt.1.2 he _ _ _ _ (by decide)
  · intro i hi
    simp at hi
  · intro i hi
    have hNe : x ≠ i.val := by
      intro hh
      have hn := hAt.1.1
      rw [hh,hi] at hn
      contradiction
    have hFull : (8191 : ℕ).testBit i = true :=
      (Nat.testBit_two_pow_sub_one 13 i).trans (decide_eq_true i.isLt)
    simp [removeBits_test,hFull,Nat.testBit_two_pow,hNe]

#print axioms fastRoot_of_word

end Erdos151.Order67.RankTwelveSupport
