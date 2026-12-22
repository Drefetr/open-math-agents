import Order67Generalisation11TriangleCheck
import Order67Generalisation10ScalarSemantics

/-! Interpret each verified scalar row using its graph-level pair and summed inequality. -/
namespace Erdos151.Order67.TriangleFloor
open Scalar (Row eligibleDegrees terminal rowFloors lowerOrder)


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

open Scalar (Covers)

/-- These are the local graph statements needed at one safe cap. -/
structure RowInputs (P : Nat → Nat → Prop) (s : Nat) (prev : List Nat) : Prop where
  restrict : ∀ {n E m}, P n E → m≤n → ∃ t, P m t
  degreeSum : ∀ {n E}, P n E → 2*E≤n*s
  pair : ∀ {n E}, 0<n → P n E → hasPair s n prev = true
  average : ∀ {n E} (r : Row), 0<n → P n E → allPairs s n prev r = true →
    n*r.intercept+2*r.slope*E≤n*E

theorem rank_covers {P : Nat → Nat → Prop} {s : Nat} {prev : List Nat} {rows : List Row}
    (g : RowInputs P s prev) (hv : rankValid s prev rows = true) : Covers P (rowFloors rows) := by
  have hpos : 0<rows.length := by
    cases rows with
    | nil => simp [rankValid] at hv
    | cons r rs => simp
  have row {i E : Nat} (hi : i<rows.length) (hp : P (i+1) E) :
      ∃ f, rows[i].floor=some f ∧ f≤E ∧ i+1 ≠ rows.length := by
    obtain ⟨hc,ht⟩ := rank_valid_row hv (List.getElem?_eq_getElem hi)
    obtain ⟨f,hf,hle,hnot⟩ := verified_row_bound hc (g.degreeSum hp) (g.pair (by omega) hp)
      (g.average rows[i] (by omega) hp)
    refine ⟨f,hf,hle,?_⟩
    intro eq
    have htrue := ht.trans (decide_eq_true eq)
    exact Bool.noConfusion (hnot.symm.trans htrue)
  intro n E hp
  have hlt : n<rows.length := by
    apply Classical.byContradiction
    intro hbad
    obtain ⟨E',hE'⟩ := g.restrict hp (show rows.length≤n by omega)
    have hL : rows.length-1+1=rows.length := by omega
    obtain ⟨_,_,_,hn⟩ := row (i:=rows.length-1) (by omega) (hL.symm ▸ hE')
    exact hn hL
  cases n with
  | zero => exact ⟨0,rfl,Nat.zero_le _⟩
  | succ i =>
    obtain ⟨f,hf,hfE,_⟩ := row (by omega : i<rows.length) hp
    refine ⟨f,?_,hfE⟩
    have hi : i<rows.length-1 := by omega
    simp only [rowFloors,List.getElem?_cons_succ,List.getElem?_map,List.getElem?_dropLast,if_pos hi,
      List.getElem?_eq_getElem (by omega : i<rows.length),Option.map_some,hf,Option.getD_some]

#print axioms rank_covers
#print axioms verified_row_bound
#print axioms rank_valid_row
end Erdos151.Order67.TriangleFloor
