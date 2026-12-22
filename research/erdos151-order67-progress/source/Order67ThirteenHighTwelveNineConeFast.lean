import Order67ThirteenHighTwelveNineConeRows

namespace Erdos151.Order67.RankTwelveSupport
open RankTwelveWord Finset

theorem nine_direct_correct (outside : Array Nat) (hOut : ∀ i < 9, row outside i < 512)
    {mask : Nat} (hm : mask < 512) : nineDirectRows outside mask = nineConeRows outside mask := by
  let tailRows := #[0,0,0,mask]
  have hTail (j : Nat) (hj : j < 4) : row tailRows j = if j = 3 then mask else 0 := by
    interval_cases j <;> rfl
  have hTag (i j : Nat) : (if mask.testBit i then (4096 : Nat) else 0).testBit j =
      (mask.testBit i && decide (12=j)) := by
    cases he : mask.testBit i <;> simp
    exact Nat.testBit_two_pow (n := 12) (m := j)
  unfold nineDirectRows nineConeRows cutWords
  apply congrArg Array.ofFn
  funext i
  change _ = encodeRow (fun j : Fin 13 => cutBit 9 outside tailRows i.val j.val)
  apply Nat.eq_of_testBit_eq
  intro n
  by_cases hn : n < 13
  · let j : Fin 13 := ⟨n,hn⟩
    rw [show n=j.val from rfl,encodeRow_test]
    by_cases hi : i.val < 9
    · simp only [hi,ite_true,Nat.testBit_or,hTag,cutBit]
      by_cases hj : j.val < 9
      · simp [hj,show ¬12=j.val by omega]
      · have hHigh := Nat.testBit_lt_two_pow ((hOut i hi).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 ≤ j.val)))
        rw [if_neg hj,hHigh,hTail _ (by omega)]
        by_cases ht : j.val = 12 <;> simp_all
        have hne : j.val - 9 ≠ 3 := by omega
        simp [hne,Ne.symm ht]
    · simp only [hi,ite_false,cutBit]
      by_cases hj : j.val < 9
      · rw [if_pos hj,hTail _ (by omega)]
        by_cases ht : i.val = 12
        · simp [ht]
        · simp [ht,show i.val-9 ≠ 3 by omega]
      · rw [if_neg hj]
        have hf := Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 ≤ j.val)))
        split <;> simp [hf]
  · have hUpper := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 13 ≤ n)
    have hZero := Nat.testBit_lt_two_pow ((encodeRow_lt (fun j : Fin 13 => cutBit 9 outside tailRows i.val j.val)).trans_le hUpper)
    rw [hZero]
    have hp : 2^9 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    split
    next hi => simp [Nat.testBit_lt_two_pow ((hOut i hi).trans_le hp),hTag,show ¬12=n by omega]
    next => split <;> simp [Nat.testBit_lt_two_pow (hm.trans_le hp)]

theorem nine_core_rows_bounded (k : Nat) (i : Nat) (hi : i < 9) : row (nineCoreRows k) i < 512 := by
  rw [nineCoreRows,row_ofFn _ (⟨i,hi⟩ : Fin 9)]
  exact encodeRow_lt _

theorem nine_small_eligible_of_cone (outside : Array Nat) (hOut : ∀ i < 9, row outside i < 512)
    {mask : Nat} (hm : mask < 512) (h : nineConeEligible outside mask = true) :
    nineSmallEligible outside mask = true := by
  obtain ⟨hD,hInd⟩ := Bool.and_eq_true_iff.mp h
  rw [← nine_direct_correct outside hOut hm] at hInd
  have hNo : anyBelow (fun i => mask.testBit i && decide ((row outside i &&& mask) ≠ 0)) 9 = false := by
    apply anyBelow_eq_false
    intro i hi
    by_cases hBit : mask.testBit i = true
    · have hh := row_disjoint_of_independent hInd (by omega : i < 13) hBit
      rw [nineDirectRows,row_ofFn _ (⟨i,by omega⟩ : Fin 13)] at hh
      change ((if i < 9 then _ else _) &&& mask) = 0 at hh
      rw [if_pos hi] at hh
      rw [Nat.and_or_distrib_right] at hh
      have hz : (row outside i &&& mask) = 0 := (Nat.or_eq_zero_iff.mp hh).1
      simp [hBit,hz]
    · simp [Bool.eq_false_iff.mpr hBit]
  exact Bool.and_eq_true_iff.mpr ⟨hD,by rw [hNo]; rfl⟩

#print axioms nine_direct_correct
#print axioms nine_core_rows_bounded
#print axioms nine_small_eligible_of_cone
end Erdos151.Order67.RankTwelveSupport
