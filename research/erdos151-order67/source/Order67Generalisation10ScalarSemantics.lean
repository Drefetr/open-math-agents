import Order67Generalisation10ScalarInduction
import Order67Generalisation10ScalarData

/-! The finite certificate gives edge floors at every admissible order from the local graph inequalities. -/
namespace Erdos151.Order67.Scalar

def Covers (P : Nat → Nat → Prop) (floors : List Nat) :=
  ∀ {n E}, P n E → ∃ f, floors[n]? = some f ∧ f≤E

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
end Erdos151.Order67.Scalar
