import Order67ThirteenHighTwelvePositiveWordProof

namespace Erdos151.Order67.RankTwelveSupport
open Finset RankTwelveWord

theorem positive_mayReach_of_endpoint (a c : Array ℕ) (marks x b k : ℕ) (hk : k < 4) {lo s hi : ℕ}
    (hl : wordSubset lo s) (hu : wordSubset s hi) (he : positiveEndpointAt a c marks x b s (9+k) = true) :
    positiveMayReach a c marks x b lo hi = true := by
  unfold positiveMayReach
  dsimp only
  apply anyBelow_of_mem hk
  apply decide_eq_true
  unfold positiveEndpointAt at he
  dsimp only at he
  obtain ⟨hBasic,hCost⟩ := Bool.and_eq_true_iff.mp he
  obtain ⟨hb,hw,hd,hw',hq⟩ := of_decide_eq_true hBasic
  have hCost' := of_decide_eq_true hCost
  have hwLe := wordSubset_count hl
  have htLe := wordSubset_contacts (row a x) hu
  have hcLe := intervalCost_le a c x hl hu
  have hBefore := costBeforeChoices_le a c x hl hu
  have hMarks := wordSubset_contacts marks hu
  exact ⟨hb,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem positive_intervalSearch_of_endpoint (a c : Array ℕ) (marks x b k : ℕ) (hk : k < 4) (s : ℕ)
    (hInd : independent a s = true) (he : positiveEndpointAt a c marks x b s (9+k) = true)
    (depth v lo hi : ℕ) (hSize : v+depth ≤ 13) (hl : wordSubset lo s) (hu : wordSubset s hi) :
    positiveIntervalSearch a c marks x b depth v lo hi = true := by
  induction depth generalizing v lo hi with
  | zero => exact positive_mayReach_of_endpoint a c marks x b k hk hl hu he
  | succ depth ih =>
    have hMay := positive_mayReach_of_endpoint a c marks x b k hk hl hu he
    simp only [positiveIntervalSearch,hMay,Bool.not_true,Bool.false_eq_true,if_false]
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

theorem positive_fast_of_word {a c : Array ℕ} (marks x b : ℕ)
    (h : positiveRootWindow a c marks x b = true) : positiveFastRootWindow a c marks x b = true := by
  obtain ⟨s,hs,hAt⟩ := anyBelow_witness h
  change positiveRootAt a c marks x b s = true at hAt
  simp only [positiveRootAt,Bool.and_eq_true] at hAt
  obtain ⟨k,hk,he⟩ := anyBelow_witness hAt.2
  apply positive_intervalSearch_of_endpoint a c marks x b k hk s hAt.1.2 he _ _ _ _ (by decide)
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

#print axioms positive_fast_of_word
end Erdos151.Order67.RankTwelveSupport
