import Order67ThirteenHighTwelveWordCutEncoding
import Order67ThirteenHighTwelveSmallCutOriginal
import Order67ThirteenHighTwelveWordCounts

/-! Adjacency words for the exact sorted omitted cut, including its selected labels. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord

theorem row_ofFn {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : row (Array.ofFn f) i = f i := by
  simp [row,i.isLt]

theorem cutWords_correct {r w : ℕ} (hw : r+w=13) {B : SimpleGraph (Fin r)}
    (outside inside : Array ℕ) (m : Fin w → ℕ)
    (hOut : ∀ i j : Fin r, (row outside i).testBit j = true ↔ B.Adj i j)
    (hIn : ∀ j : Fin w, row inside j = m j) :
    RowsFor (fun i => row (cutWords r outside inside) i) (indexedCut hw B m) := by
  intro i j
  change (row (cutWords r outside inside) i).testBit j = true ↔ _
  rw [cutWords,row_ofFn _ i]
  change (encodeRow (fun l : Fin 13 => cutBit r outside inside i l)).testBit j = true ↔ _
  rw [encodeRow_test]
  obtain ⟨u,rfl⟩ := (cutIndex hw).surjective i
  obtain ⟨v,rfl⟩ := (cutIndex hw).surjective j
  change cutBit r outside inside _ _ = true ↔ (cutGraph B m).Adj _ _
  simp only [Equiv.symm_apply_apply]
  have hL (a : Fin r) : ((cutIndex hw) (.inl a)).val = a.val := rfl
  have hR (b : Fin w) : ((cutIndex hw) (.inr b)).val = r+b.val := rfl
  cases u with
  | inl u =>
    cases v with
    | inl v => simpa [cutBit,hL,u.isLt,v.isLt,cutGraph] using hOut u v
    | inr v => simp [cutBit,hL,hR,u.isLt,hIn,cutGraph]
  | inr u =>
    cases v with
    | inl v => simp [cutBit,hR,hL,v.isLt,hIn,cutGraph]
    | inr v => simp [cutBit,hR,cutGraph]

theorem selectedCut_word_bit {r w : ℕ} (hw : r+w=13) (i : Fin 13) :
    (setWord (selectedCut hw)).testBit i = decide (r ≤ i.val) := by
  apply Bool.eq_iff_iff.mpr
  rw [setWord_test,decide_eq_true_eq]
  obtain ⟨a,rfl⟩ := (cutIndex hw).surjective i
  cases a with
  | inl a =>
    have ha : ((cutIndex hw) (.inl a)).val = a.val := rfl
    rw [ha]
    constructor
    · intro hh
      obtain ⟨j,_,hj⟩ := mem_image.mp hh
      have : (Sum.inr j : Fin r ⊕ Fin w) = .inl a := (cutIndex hw).injective hj
      contradiction
    · omega
  | inr a =>
    exact iff_of_true (mem_image.mpr ⟨a,mem_univ _,rfl⟩) (show r ≤ r+a.val by omega)

#print axioms cutWords_correct
#print axioms selectedCut_word_bit

theorem selectedCut_word {r w : ℕ} (hw : r+w=13) :
    (8191 ^^^ (2^r-1)) = setWord (selectedCut hw) := by
  apply Nat.eq_of_testBit_eq
  intro j
  change (((2^13-1 : ℕ) ^^^ (2^r-1)).testBit j) = _
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
  by_cases hj : j < 13
  · rw [selectedCut_word_bit hw (⟨j,hj⟩ : Fin 13)]
    by_cases hr : j < r <;> simp [hr,hj,show (r ≤ j) ↔ ¬j < r by omega]
  · have hBound := encodeRow_lt (fun k : Fin 13 => decide (k ∈ selectedCut hw))
    have hLt : setWord (selectedCut hw) < 2^j :=
      hBound.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 13 ≤ j))
    simp [hj,show ¬j < r by omega,Nat.testBit_lt_two_pow hLt]

#print axioms selectedCut_word
end Erdos151.Order67.RankTwelveSupport
