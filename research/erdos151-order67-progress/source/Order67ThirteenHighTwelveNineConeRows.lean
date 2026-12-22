import Order67ThirteenHighTwelveNineConeData
import Order67ThirteenHighTwelvePositiveTrace
import Order67TriangleFreeAtlasNineWordCoverage
import Order67TriangleFreeAtlasNineComplete

/-! A grade-ten high with three isolated marks attaches to one of the checked nine-vertex graphs. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open scoped Classical
set_option maxHeartbeats 1600000

def nineCoreRows (k : Nat) : Array Nat := Array.ofFn (fun i : Fin 9 =>
  encodeRow (fun j : Fin 9 => decide (i ≠ j) && atlasNineWordAdj (atlasNineTargetWord k) i j))

theorem nine_core_rows_correct (k : Fin 1897) (i j : Fin 9) :
    (row (nineCoreRows k) i.val).testBit j.val = true ↔ (atlasGraphAtNine k).Adj i j := by
  rw [nineCoreRows,row_ofFn _ i,encodeRow_test,Bool.and_eq_true,decide_eq_true_eq]
  exact (atlasNineTargetWordsAgree k i j).symm

theorem nine_cone_root_row (outside : Array Nat) {mask : Nat} (hm : mask < 512) :
    row (nineConeRows outside mask) 12 = mask := by
  let root : Fin 13 := 12
  change row (cutWords 9 outside #[0,0,0,mask]) root.val = mask
  rw [cutWords,row_ofFn _ root]
  change encodeRow (fun j : Fin 13 => cutBit 9 outside #[0,0,0,mask] 12 j) = mask
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 13
  · let j : Fin 13 := ⟨i,hi⟩
    rw [show i = j.val from rfl,encodeRow_test]
    by_cases h9 : j.val < 9
    · simp [cutBit,h9,row]
    · have hp : mask < 2^j.val := hm.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 ≤ j.val))
      simp [cutBit,h9,Nat.testBit_lt_two_pow hp]
  · have hpow : 2^13 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have h1 := Nat.testBit_lt_two_pow ((encodeRow_lt (fun j : Fin 13 => cutBit 9 outside #[0,0,0,mask] 12 j)).trans_le hpow)
    have h2 := Nat.testBit_lt_two_pow (hm.trans_le ((by decide : 512 ≤ 2^13).trans hpow))
    rw [h1,h2]

private theorem independent_neighbour_word {a : Array Nat} {mask : Nat} (hm : mask < 512)
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj]
    (hRows : RowsFor (fun i => row a i) F) (hRoot : row a 12 = mask)
    (hTri : AtlasTriangleFree F) (hDegree : 5 ≤ contacts F univ 12) :
    5 ≤ pop13 mask ∧ independent a mask = true := by
  let N := univ.filter (F.Adj 12)
  have hN : AtlasIndependentMask F N := fun i hi j hj hij =>
    hTri 12 i j (mem_filter.mp hi).2 hij (mem_filter.mp hj).2.symm
  have hD := (pop13_correct (row a 12)).trans (bitCount_degree hRows (12 : Fin 13))
  change pop13 (row a 12) = contacts F univ 12 at hD
  rw [hRoot] at hD
  have hWord : setWord N = mask := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 13
    · let i : Fin 13 := ⟨j,hj⟩
      apply Bool.eq_iff_iff.mpr
      change (setWord N).testBit i.val = true ↔ mask.testBit i.val = true
      rw [setWord_test]
      have hr := hRows (12 : Fin 13) i
      change (row a 12).testBit i.val = true ↔ F.Adj 12 i at hr
      rw [hRoot] at hr
      simpa only [N,mem_filter,mem_univ,true_and] using hr.symm
    · have hk : 2^13 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h1 := Nat.testBit_lt_two_pow ((encodeRow_lt (fun i : Fin 13 => decide (i ∈ N))).trans_le hk)
      have h2 := Nat.testBit_lt_two_pow (hm.trans_le ((by decide : 512 ≤ 2^13).trans hk))
      exact h1.trans h2.symm
  have hI := wordIndependent_of_set (a := a) hRows hN
  rw [hWord] at hI
  exact ⟨by omega,hI⟩

theorem nine_cone_eligible_of_actual {outside : Array Nat} {mask : Nat} (hm : mask < 512)
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj]
    (hRows : RowsFor (fun i => row (nineConeRows outside mask) i) F)
    (hTri : AtlasTriangleFree F) (hDegree : 5 ≤ contacts F univ 12) :
    nineConeEligible outside mask = true := by
  obtain ⟨hD,hI⟩ := independent_neighbour_word (a := nineConeRows outside mask) hm hRows
    (nine_cone_root_row outside hm) hTri hDegree
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hD,hI⟩

#print axioms nine_core_rows_correct
#print axioms nine_cone_root_row
#print axioms nine_cone_eligible_of_actual
end Erdos151.Order67.RankTwelveSupport
