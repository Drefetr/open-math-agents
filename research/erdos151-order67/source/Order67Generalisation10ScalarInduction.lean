import Order67Generalisation10ScalarCheck

/-! Interpret each verified scalar row using its graph-level pair and summed inequality. -/
namespace Erdos151.Order67.Scalar

theorem verified_row_bound {s n E : Nat} {prev : List Nat} {r : Row}
    (hv : rowValid s n prev r = true) (hcap : 2*E ≤ n*s)
    (hp : hasPair s n prev = true)
    (hSum : allPairs s n prev r = true → n*r.intercept+2*r.slope*E ≤ n*E) :
    ∃ f, r.floor = some f ∧ f ≤ E ∧ terminal s n r = false := by
  obtain ⟨hp2,hv'⟩ := Bool.and_eq_true_iff.mp hv
  have hp2' : 2*r.slope < n := of_decide_eq_true hp2
  cases hf : r.floor with
  | none => simp [hf,hp] at hv'
  | some t =>
    have hle : t ≤ E := by
      cases t with
      | zero => exact Nat.zero_le _
      | succ f =>
        have hTests : (hasPair s n prev && allPairs s n prev r &&
            decide ((n-2*r.slope)*f < n*r.intercept)) = true := by simpa only [hf] using hv'
        have hc := of_decide_eq_true (Bool.and_eq_true_iff.mp hTests).2
        have hs := hSum (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hTests).1).2
        have hsub := Nat.sub_mul n (2*r.slope) E
        apply Classical.byContradiction
        intro hsmall
        have hm := Nat.mul_le_mul_left (n-2*r.slope) (show E ≤ f by omega)
        omega
    refine ⟨t,rfl,hle,?_⟩
    simp [terminal,hf,show ¬n*s < 2*t by omega]

theorem rank_valid_row {s i : Nat} {prev : List Nat} {rows : List Row}
    {r : Row} (hv : rankValid s prev rows = true) (hi : rows[i]? = some r) :
    rowValid s (i+1) prev r = true ∧ terminal s (i+1) r = decide (i+1 = rows.length) := by
  have size : i < rows.length := by
    apply Classical.byContradiction
    intro h
    simp [List.getElem?_eq_none (by omega : rows.length ≤ i)] at hi
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hv).2 i (List.mem_range.mpr size)
  simp only [hi,Bool.and_eq_true,beq_iff_eq] at h
  exact h

#print axioms verified_row_bound
#print axioms rank_valid_row
end Erdos151.Order67.Scalar
