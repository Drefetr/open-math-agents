import Order67ThirteenHighTwelveWordCounts
import Order67ThirteenHighTwelveRequiredSupports

/-! Any selected maximum produces a passing numeric maximum check on verified adjacency rows. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open RankTwelveWord

theorem wordIndependent_of_set {a : Array Nat} {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj]
    (h : RowsFor (fun i => row a i) F) {S : Finset (Fin 13)} (hS : AtlasIndependentMask F S) :
    independent a (setWord S) = true := by
  unfold independent
  rw [anyBelow_eq_false]
  · rfl
  · intro n hn
    let i : Fin 13 := ⟨n,hn⟩
    by_cases hi : i ∈ S
    · have hz : row a n &&& setWord S = 0 := by
        apply Nat.eq_of_testBit_eq
        intro j
        by_cases hj : j < 13
        · let k : Fin 13 := ⟨j,hj⟩
          have hNo : ¬ (F.Adj i k ∧ k ∈ S) := fun hv => hS i hi k hv.2 hv.1
          have hRow := h i k
          have hIn := setWord_test S k
          simp only [Nat.testBit_and,Nat.zero_testBit,Bool.and_eq_false_imp]
          intro hb
          apply Bool.eq_false_iff.mpr
          exact fun hs => hNo ⟨hRow.mp hb,hIn.mp hs⟩
        · have hh : setWord S < 2^j := (encodeRow_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by omega : 13 ≤ j))
          simp [Nat.testBit_and,Nat.testBit_lt_two_pow hh]
      simp [hz]
    · have hz := Bool.eq_false_iff.mpr (fun hh => hi ((setWord_test S i).mp hh))
      change (setWord S).testBit n = false at hz
      simp [hz]

theorem wordMaximum_of_set {a c : Array Nat} {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj]
    (h : RowsFor (fun i => row a i) F) {S : Finset (Fin 13)}
    (hMax : MaxWindowOn F (fun i => row c i) S) : maxOK a c (setWord S) = true := by
  have hMask := maskMaximum_of_set h hMax
  have hData := of_decide_eq_true (Bool.and_eq_true_iff.mp hMask).2
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨wordIndependent_of_set h hMax.1,?_⟩,?_⟩
  · exact decide_eq_true ((pop13_correct _).trans_le hData.1)
  · apply decide_eq_true
    rw [sumBelow_eq_fin]
    simp only [pop13_correct]
    have hc := hData.2
    rw [sumFlags13_eq_sum] at hc
    exact hc

private theorem upper_bits_fifteen : ∀ j : Fin 16,
    j.val.testBit 0 = true → j.val.testBit 1 = true → j.val.testBit 2 = true →
    j.val.testBit 3 = true → j.val = 15 := by decide +kernel

theorem designated_split {S : Finset (Fin 13)} (hLeaf : ∀ a, leafLabel a ∈ S) :
    ∃ n < 512, n ||| 7680 = setWord S := by
  let s := setWord S
  have hTop : s < 8192 := encodeRow_lt _
  have hHigh (j : Fin 4) : (s >>> 9).testBit j.val = true := by
    rw [Nat.testBit_shiftRight]
    exact (setWord_test S (leafLabel j)).mpr (hLeaf j)
  have hLt : s >>> 9 < 16 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hh := upper_bits_fifteen ⟨s >>> 9,hLt⟩ (hHigh 0) (hHigh 1) (hHigh 2) (hHigh 3)
  change s >>> 9 = 15 at hh
  refine ⟨s % 512,Nat.mod_lt _ (by decide),?_⟩
  have split : (s % (2^9)) ||| ((s >>> 9) <<< 9) = s := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or,Nat.testBit_mod_two_pow]
    by_cases hi : i < 9
    · simp [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,hi,show ¬9 ≤ i by omega]
    · simp [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,hi,show 9 ≤ i by omega,
        Nat.testBit_shiftRight,show 9+(i-9)=i by omega]
  rw [hh] at split
  exact split

theorem designated_word_of_set {a c : Array Nat} {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj]
    (h : RowsFor (fun i => row a i) F) {S : Finset (Fin 13)}
    (hMax : MaxWindowOn F (fun i => row c i) S) (hLeaf : ∀ j, leafLabel j ∈ S) :
    designatedMax a c = true := by
  obtain ⟨n,hn,he⟩ := designated_split hLeaf
  apply anyBelow_of_mem hn
  change maxOK a c (n ||| 7680) = true
  rw [he]
  exact wordMaximum_of_set h hMax

#print axioms designated_word_of_set
end Erdos151.Order67.RankTwelveSupport
