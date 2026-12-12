import Order67ThirteenHighTwelveCutWordData
import Order67ThirteenHighTwelveWordRootProof
import Order67ThirteenHighTwelveCutRowWords

/-! A supplied sequence of label reductions can rule out the original sorted cut. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open scoped Classical

theorem eligibleLeaves_eq {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {a : Array ℕ}
    (h : RowsFor (fun i => row a i) F) (c : Array ℕ) (S : Finset (Fin 13)) :
    eligibleLeaves a c (setWord S) = (S.filter (fun j => contacts F univ j = 1 ∧ 8 ≤ row c j)).card := by
  unfold eligibleLeaves
  rw [sumBelow_eq_fin]
  have hTest (j : Fin 13) :
      ((setWord S).testBit j.val && (pop13 (row a j) == 1) && decide (8 ≤ row c j)) = true ↔
        j ∈ S ∧ contacts F univ j = 1 ∧ 8 ≤ row c j := by
    simp [setWord_test,pop13_correct,bitCount_degree h,and_assoc]
  simp only [hTest,← sum_filter,sum_const,smul_eq_mul,mul_one]
  congr 1
  ext j
  simp

theorem capsAfter_sound {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {a : Array ℕ}
    {check : RootTest} (h : RowsFor (fun i => row a i) F)
    (hCheck : ∀ c x b, rootWindow a c x b = true → check a c x b = true) {g : Fin 13 → ℕ}
    (hWin : ∀ c : Array ℕ, (∀ i, g i ≤ row c i) → ∀ i, 7 ≤ g i → BareWindow F (fun j => row c j) i (g i))
    (steps : List (Fin 13)) (c : Array ℕ) (hc : ∀ i, g i ≤ row c i) :
    ∀ j, g j ≤ row (capsAfter check a steps c) j := by
  induction steps generalizing c with
  | nil => exact hc
  | cons i steps ih =>
    apply ih
    intro j
    unfold lowerWord
    split
    next hLower =>
      rw [row_ofFn]
      by_cases hj : j = i
      · subst j
        simp only [eq_self,ite_true]
        have hi := hc i
        by_contra! hBig
        have hEq : g i = row c i := by omega
        have ht := hCheck c i (g i) (wordRoot_of_window h (hWin c hc i (hEq ▸ hLower.1)))
        rw [hEq,hLower.2] at ht
        contradiction
      · simpa [hj] using hc j
    next => exact hc j

theorem cut_impossible_of_word_replay {r w : ℕ} (hw : r+w=13) {B : SimpleGraph (Fin r)}
    {m : Fin w → ℕ} {a : Array ℕ} (h : RowsFor (fun i => row a i) (indexedCut hw B m))
    {check : RootTest} (hCheck : ∀ c x b, rootWindow a c x b = true → check a c x b = true)
    (steps : List (Fin 13)) (s : ℕ) (hs : s = setWord (selectedCut hw))
    (hReject : cutAccept a (capsAfter check a steps (capArray r a)) s = false) : ¬ CutPossible hw B m := by
  rintro ⟨_,g,hg,⟨x,hx⟩,hSel,_,hWin⟩
  let c := capsAfter check a steps (capArray r a)
  have hd (i : Fin 13) : pop13 (row a i) = contacts (indexedCut hw B m) univ i :=
    (pop13_correct _).trans (bitCount_degree h i)
  have hInit (i : Fin 13) : g i ≤ row (capArray r a) i := by
    rw [capArray,row_ofFn,hd]
    dsimp only
    split
    next hi =>
      have hSelBit := selectedCut_word_bit hw i
      rw [decide_eq_true hi] at hSelBit
      exact le_min (hSel i ((setWord_test _ _).mp hSelBit)).1 (hg i).2.2
    next => exact (hg i).2.2
  have hBound : ∀ j, g j ≤ row c j :=
    capsAfter_sound h hCheck (fun ca hb => (hWin (fun j => row ca j) hb).2.2) steps _ hInit
  obtain ⟨hMax,hLeaf,_⟩ := hWin (fun j => row c j) hBound
  have hPass : cutAccept a c s = true := by
    rw [hs]
    unfold cutAccept
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨wordMaximum_of_set h hMax,?_⟩,?_⟩,?_⟩
    · rw [eligibleLeaves_eq h]
      exact decide_eq_true hLeaf
    · apply anyBelow_of_mem (k := x.val) x.isLt
      exact decide_eq_true (hx ▸ hBound x)
    · apply anyBelow_eq_false
      intro j hj
      let i : Fin 13 := ⟨j,hj⟩
      have hFloor := max_le (hg i).1 (hg i).2.1
      have hf : max 6 (pop13 (row a i)) ≤ row c i := hd i ▸ hFloor.trans (hBound i)
      exact decide_eq_false (Nat.not_lt.mpr hf)
  rw [hReject] at hPass
  contradiction

#print axioms cut_impossible_of_word_replay
end Erdos151.Order67.RankTwelveSupport
