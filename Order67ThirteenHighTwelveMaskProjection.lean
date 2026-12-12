import Order67ThirteenHighTwelveMaximumCutLabels
import Order67ThirteenHighTwelveFiniteBareScreen

/-! Interpret a numeric adjacency row and support mask on the thirteen labels. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph

def bitCount (m : ℕ) := ((List.finRange 13).countP (fun i => m.testBit i.val))

theorem bitCount_eq_card (m : ℕ) :
    bitCount m = (univ.filter (fun i : Fin 13 => m.testBit i.val = true)).card := by
  unfold bitCount
  rw [List.countP_eq_length_filter,← List.toFinset_card_of_nodup ((List.nodup_finRange 13).filter _)]
  rw [List.toFinset_filter,List.toFinset_finRange]

def setWord (S : Finset (Fin 13)) := encodeRow (fun i => decide (i ∈ S))

theorem setWord_test (S : Finset (Fin 13)) (i : Fin 13) :
    (setWord S).testBit i.val = true ↔ i ∈ S := by simp [setWord,encodeRow_test]

theorem bitCount_setWord (S : Finset (Fin 13)) : bitCount (setWord S) = S.card := by
  rw [bitCount_eq_card]
  congr 1
  ext i
  simp [setWord_test]

def RowsFor (row : Fin 13 → ℕ) (F : SimpleGraph (Fin 13)) : Prop :=
  ∀ i j, (row i).testBit j.val = true ↔ F.Adj i j

theorem bitCount_contacts {row : Fin 13 → ℕ} {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj]
    (h : RowsFor row F) (S : Finset (Fin 13)) (i : Fin 13) :
    bitCount (row i &&& setWord S) = contacts F S i := by
  rw [bitCount_eq_card]
  unfold contacts
  congr 1
  ext j
  simp only [mem_filter,mem_univ,true_and,Nat.testBit_and,Bool.and_eq_true_iff,setWord_test,h i j]
  tauto

theorem bitCount_degree {row : Fin 13 → ℕ} {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj]
    (h : RowsFor row F) (i : Fin 13) : bitCount (row i) = contacts F univ i := by
  rw [bitCount_eq_card]
  unfold contacts
  congr 1
  ext j
  simp [h i j]

def sumFlags13 (f : Fin 13 → ℕ) := ((List.finRange 13).map f).sum

theorem sumFlags13_eq_sum (f : Fin 13 → ℕ) : sumFlags13 f = ∑ i, f i := by
  change (List.map f (List.finRange 13)).sum = _
  rw [← List.ofFn_eq_map,List.sum_ofFn]

def maskIndependent (row : Fin 13 → ℕ) (s : ℕ) := (List.finRange 13).all
  (fun i => !s.testBit i.val || bitCount (row i &&& s) == 0)

theorem maskIndependent_of_set {row : Fin 13 → ℕ} {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj]
    (h : RowsFor row F) {S : Finset (Fin 13)} (hi : AtlasIndependentMask F S) :
    maskIndependent row (setWord S) = true := by
  apply List.all_eq_true.mpr
  intro i _
  by_cases hh : i ∈ S
  · have hz : contacts F S i = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
      (fun j hj => hi i hh j (mem_filter.mp hj).1 (mem_filter.mp hj).2))
    simp [bitCount_contacts h,hz]
  · have hz : (setWord S).testBit i.val = false := Bool.eq_false_iff.mpr (fun h => hh ((setWord_test _ _).mp h))
    simp [hz]

def maskMaximum (row : Fin 13 → ℕ) (cap : Fin 13 → ℕ) (s : ℕ) : Bool :=
  maskIndependent row s && decide (bitCount s ≤ 12 ∧ sumFlags13 (fun i =>
    if s.testBit i.val then 7-(cap i-bitCount (row i)) else 2-bitCount (row i &&& s)) ≤ 2)

theorem maskMaximum_of_set {row : Fin 13 → ℕ} {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj]
    (h : RowsFor row F) {S : Finset (Fin 13)} {cap : Fin 13 → ℕ} (hh : MaxWindowOn F cap S) :
    maskMaximum row cap (setWord S) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨maskIndependent_of_set h hh.1,decide_eq_true ⟨(bitCount_setWord S).trans_le hh.2.1,?_⟩⟩
  rw [sumFlags13_eq_sum]
  simp only [setWord_test,bitCount_degree h,bitCount_contacts h]
  rw [sum_ite]
  have hCompl : (univ.filter (fun i : Fin 13 => i ∉ S)) = univ \ S := by ext i; simp
  simpa [hCompl] using hh.2.2

#print axioms bitCount_contacts
#print axioms maskIndependent_of_set
#print axioms maskMaximum_of_set
end Erdos151.Order67.RankTwelveSupport
