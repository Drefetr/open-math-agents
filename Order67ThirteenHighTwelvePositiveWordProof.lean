import Order67ThirteenHighTwelvePositiveWordCheck
import Order67ThirteenHighTwelvePositiveWindows
import Order67ThirteenHighTwelveWordIntervalProof

namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord

theorem positive_word_of_window {a c : Array Nat} {M : Finset (Fin 13)} {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj]
    (h : RowsFor (fun i => row a i) F) {i : Fin 13} {b : ℕ}
    (hWin : PositiveBareWindow F (fun j => row c j) M i b) : positiveRootWindow a c (setWord M) i b = true := by
  obtain ⟨S,n,hInd,hi,h9,h12,hb,hw,hOld,hGrow,hLow,_,hMiss⟩ := hWin
  let s := setWord S
  have hs : s < 8192 := encodeRow_lt _
  have he (j : Fin 13) := bitCount_contacts h S j
  have hd (j : Fin 13) := bitCount_degree h j
  apply anyBelow_of_mem (k := s) hs
  unfold positiveRootAt
  have hi0 : s.testBit i.val = false := Bool.eq_false_iff.mpr (fun hh => hi ((setWord_test _ _).mp hh))
  have hIndependent : independent a s = true := wordIndependent_of_set h hInd
  simp only [hi0,Bool.not_false,hIndependent,Bool.true_and]
  apply anyBelow_of_mem (k := n-9) (by omega)
  change positiveEndpointAt a c (setWord M) i b s (9+(n-9)) = true
  rw [show 9+(n-9)=n by omega]
  unfold positiveEndpointAt
  dsimp only
  have hp (j : Fin 13) : pop13 (row a j &&& s) = contacts F S j := (pop13_correct _).trans (he j)
  have hpD (j : Fin 13) : pop13 (row a j) = contacts F univ j := (pop13_correct _).trans (hd j)
  have hpS : pop13 s = S.card := (pop13_correct _).trans (bitCount_setWord S)
  rw [hp i,hpS,hpD i]
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hb,hw,hOld,hGrow,hLow⟩,?_⟩
  · apply decide_eq_true
    rw [sumBelow_eq_fin]
    have hSum :
        (∑ j : Fin 13, (if s.testBit j.val then 7-(row c j-pop13 (row a j))
          else if j.val = i.val then 0 else 2-pop13 (row a j &&& s))) =
        (∑ j ∈ S, (7-(row c j-contacts F univ j))) +
        (∑ j ∈ (univ \ S).erase i, (2-contacts F S j)) := by
      simp only [s,setWord_test,hpD,show ∀ j : Fin 13, pop13 (row a j &&& setWord S) = contacts F S j from hp,
        Fin.val_inj]
      rw [sum_ite,sum_ite]
      simp only [sum_const_zero,zero_add]
      congr 1
      · simp
      · apply sum_congr _ (fun _ _ => rfl)
        ext j
        simp [and_comm]
    rw [hSum]
    have hFloor : roof n = floorAt n := by interval_cases n <;> rfl
    have hK : pop13 (setWord M &&& s) = (S ∩ M).card := by
      rw [pop13_correct,bitCount_eq_card]
      apply congrArg card
      ext j
      simp [s,Nat.testBit_and,setWord_test,and_comm]
    rw [hFloor,hK]
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hMiss

#print axioms positive_word_of_window
end Erdos151.Order67.RankTwelveSupport
