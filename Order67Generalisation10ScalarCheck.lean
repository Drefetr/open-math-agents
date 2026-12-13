import Lean.Elab.Tactic.Omega

/-! A verifier for the local integer comparisons in the scalar safe-set recurrence. -/
namespace Erdos151.Order67.Scalar

structure Row where
  floor : Option Nat
  slope : Nat
  intercept : Nat
  deriving DecidableEq, Repr

def eligibleDegrees (s n : Nat) : List Nat := List.range (min s (n-1)+1)

def lowerOrder (n d k : Nat) : Nat := n-1-d+k

def charge (s d k : Nat) (r : Row) : Nat :=
  r.intercept + r.slope*d + (s-1)*k + ((d-k)*(k-1))/2

def allPairs (s n : Nat) (prev : List Nat) (r : Row) : Bool :=
  (eligibleDegrees s n).all fun d => (List.range (d+1)).all fun k =>
    match prev[lowerOrder n d k]? with
    | none => true
    | some e => decide (charge s d k r ≤ d*d + e)

def hasPair (s n : Nat) (prev : List Nat) : Bool :=
  (eligibleDegrees s n).any fun d => (List.range (d+1)).any fun k =>
    (prev[lowerOrder n d k]?).isSome

def rowValid (s n : Nat) (prev : List Nat) (r : Row) : Bool :=
  decide (2*r.slope < n) && match r.floor with
  | some 0 => decide (n ≤ prev.length+s)
  | some (f+1) => hasPair s n prev && allPairs s n prev r &&
      decide ((n-2*r.slope)*f < n*r.intercept)
  | none => !(hasPair s n prev)

def terminal (s n : Nat) (r : Row) : Bool :=
  match r.floor with
  | some f => decide (n*s < 2*f)
  | none => true

def rowFloors (rows : List Row) : List Nat := 0 :: rows.dropLast.map (fun r => r.floor.getD 0)

def rankValid (s : Nat) (prev : List Nat) (rows : List Row) : Bool :=
  !rows.isEmpty && (List.range rows.length).all fun i =>
    match rows[i]? with
    | none => false
    | some r => rowValid s (i+1) prev r && (terminal s (i+1) r == decide (i+1 = rows.length))

theorem allPairs_inequality {s n d k e : Nat} {prev : List Nat} {r : Row}
    (h : allPairs s n prev r = true) (hd : d ≤ min s (n-1)) (hk : k ≤ d)
    (he : prev[lowerOrder n d k]? = some e) : charge s d k r ≤ d*d+e := by
  have hm : d ∈ eligibleDegrees s n := List.mem_range.mpr (Nat.lt_succ_of_le hd)
  have hn : k ∈ List.range (d+1) := List.mem_range.mpr (by omega)
  have ha := List.all_eq_true.mp (List.all_eq_true.mp h d hm) k hn
  simpa only [he,decide_eq_true_eq] using ha

theorem hasPair_of_witness {s n d k e : Nat} {prev : List Nat}
    (hd : d ≤ min s (n-1)) (hk : k ≤ d) (he : prev[lowerOrder n d k]? = some e) :
    hasPair s n prev = true := by
  apply List.any_eq_true.mpr
  refine ⟨d, List.mem_range.mpr (by omega), List.any_eq_true.mpr ⟨k,List.mem_range.mpr (by omega),?_⟩⟩
  simp [he]

#print axioms allPairs_inequality
#print axioms hasPair_of_witness
end Erdos151.Order67.Scalar
