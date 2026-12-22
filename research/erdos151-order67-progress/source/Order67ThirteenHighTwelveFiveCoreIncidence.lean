import Order67ThirteenHighTwelveCutEnumeration
import Order67ThirteenHighTwelveWordIntervalProof

/-! An edgeless five-core cannot supply the contacts of the omitted grade-ten high. -/
namespace Erdos151.Order67.RankTwelveSupport
open RankTwelveWord

private def bitEntry (v j : Nat) : Nat := if v.testBit j then 1 else 0

private theorem five_bits_weight : ∀ v : Fin 32,
    bitEntry v 0 + bitEntry v 1 + bitEntry v 2 + bitEntry v 3 + bitEntry v 4 ≤
    1+2*rowWeight v.val := by decide +kernel

theorem five_columns_upper (rows : List Nat) (h : ∀ v ∈ rows, v < 32) :
    columnCount rows 0 + columnCount rows 1 + columnCount rows 2 + columnCount rows 3 +
      columnCount rows 4 ≤ rows.length + 2*(rows.map rowWeight).sum := by
  induction rows with
  | nil => decide
  | cons v rows ih =>
    have ht := ih (fun w hw => h w (by simp [hw]))
    have hv := five_bits_weight ⟨v,h v (by simp)⟩
    change bitEntry v 0 + bitEntry v 1 + bitEntry v 2 + bitEntry v 3 + bitEntry v 4 ≤ 1+2*rowWeight v at hv
    have hc (j : Nat) : columnCount (v::rows) j = columnCount rows j + bitEntry v j := by
      simp [columnCount,List.countP_cons,bitEntry]
    simp only [hc,List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem five_empty_core_impossible {rows : List Nat} (h : CandidateRows 5 0 rows) : False := by
  obtain ⟨hn,_,hMasks,_,hc,ht⟩ := h
  have hLen : rows.length = 8 := hn
  have hUpper := five_columns_upper rows (fun v hv => (hMasks v hv).1)
  obtain ⟨j,hj,hj5⟩ := anyBelow_witness ht
  change decide (5 ≤ pop13 (packedMask 0 j) + columnCount rows j) = true at hj5
  have hzero : packedMask 0 j = 0 := by simp [packedMask]
  rw [hzero,show pop13 0 = 0 by decide,Nat.zero_add,decide_eq_true_eq] at hj5
  simp only [columnShortage,sumBelow,Nat.zero_add] at hc
  interval_cases j <;> omega

#print axioms five_columns_upper
#print axioms five_empty_core_impossible
end Erdos151.Order67.RankTwelveSupport
