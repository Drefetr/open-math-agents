import Order67Generalisation10ScalarCheck

/-! Degree-only witnesses for ordinary triangle-free edge density. -/
namespace Erdos151.Order67.TriangleFloor
open Scalar (Row eligibleDegrees terminal rowFloors lowerOrder)

def allPairs (s n : Nat) (prev : List Nat) (r : Row) : Bool :=
  (eligibleDegrees s n).all fun d => match prev[n-1-d]? with
    | none => true
    | some e => decide (r.intercept+r.slope*d ≤ d*d+e)

def hasPair (s n : Nat) (prev : List Nat) : Bool :=
  (eligibleDegrees s n).any fun d => (prev[n-1-d]?).isSome

def rowValid (s n : Nat) (prev : List Nat) (r : Row) : Bool :=
  decide (2*r.slope < n) && match r.floor with
  | some 0 => decide (n ≤ prev.length+s)
  | some (f+1) => hasPair s n prev && allPairs s n prev r &&
      decide ((n-2*r.slope)*f < n*r.intercept)
  | none => !(hasPair s n prev)

def rankValid (s : Nat) (prev : List Nat) (rows : List Row) : Bool :=
  !rows.isEmpty && (List.range rows.length).all fun i =>
    match rows[i]? with
    | none => false
    | some r => rowValid s (i+1) prev r && (terminal s (i+1) r == decide (i+1 = rows.length))

theorem degree_inequality {s n d e : Nat} {prev : List Nat} {r : Row}
    (h : allPairs s n prev r = true) (hd : d ≤ min s (n-1))
    (he : prev[n-1-d]? = some e) : r.intercept+r.slope*d ≤ d*d+e := by
  have hm : d ∈ eligibleDegrees s n := List.mem_range.mpr (Nat.lt_succ_of_le hd)
  simpa only [he,decide_eq_true_eq] using List.all_eq_true.mp h d hm

theorem has_pair_of_degree {s n d e : Nat} {prev : List Nat}
    (hd : d ≤ min s (n-1)) (he : prev[n-1-d]? = some e) : hasPair s n prev = true := by
  exact List.any_eq_true.mpr ⟨d,List.mem_range.mpr (by omega),by simp [he]⟩

#print axioms degree_inequality
#print axioms has_pair_of_degree
end Erdos151.Order67.TriangleFloor
