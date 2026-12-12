import Order67ThirteenHighTwelveMaskProjection
import Order67ThirteenHighTwelveWordScreen

/-! Verify the four-bit counting table and the thirteen-bit sums used by the word replay. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset
open RankTwelveWord

def fourBits (m : ℕ) := (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) +
  (if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0)

private theorem nibbleTable : ∀ i : Fin 16, pop4 i.val = fourBits i.val := by decide +kernel

theorem pop4_correct (m : ℕ) : pop4 m = fourBits m := by
  have h := nibbleTable ⟨m%16,Nat.mod_lt _ (by decide)⟩
  change pop4 (m % 16) = fourBits (m % 16) at h
  have eq : pop4 (m%16) = pop4 m := by simp [pop4]
  rw [eq] at h
  change pop4 m = fourBits (m % (2^4)) at h
  have he (j : ℕ) (hj : j < 4) : (m % (2^4)).testBit j = m.testBit j := by
    rw [Nat.testBit_mod_two_pow]
    simp [hj]
  unfold fourBits at h ⊢
  rw [he 0 (by decide),he 1 (by decide),he 2 (by decide),he 3 (by decide)] at h
  exact h

theorem pop13_correct (m : ℕ) : pop13 m = bitCount m := by
  have hr : List.finRange 13 = ([0,1,2,3,4,5,6,7,8,9,10,11,12] : List (Fin 13)) := by decide
  simp only [pop13,pop4_correct,fourBits,Nat.testBit_shiftRight,bitCount,hr,List.countP_cons,List.countP_nil]
  norm_num
  omega

theorem sumBelow_eq_fin (f : ℕ → ℕ) (n : ℕ) : sumBelow f n = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    rw [sumBelow,ih,Fin.sum_univ_castSucc]
    rfl

theorem anyBelow_eq_false {f : ℕ → Bool} (n : ℕ) (h : ∀ i < n, f i = false) : anyBelow f n = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [anyBelow,h n (by omega),ih (fun i hi => h i (by omega))]

#print axioms pop13_correct
end Erdos151.Order67.RankTwelveSupport
