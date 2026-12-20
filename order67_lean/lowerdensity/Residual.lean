import order67_lean.lowerdensity.ResidualData
import order67_lean.pathrank.Rank

/-! Audit the numerical records and exclude any genuine graph realising one.
The enumeration of all relevant multisets is a separate coverage obligation. -/
namespace Erdos151.Order67.LowerDensity.Residual
open Reduction Exterior41

def rowSlack (r : Row) : Int :=
  488 + 1680 * ((r.length : Int) - 8) -
    (r.map fun (d,a,b) =>
      52 * (a : Int) + if d == r.length then 0
      else if d == 8 then PathRank.tenPrice a b else -(PathRank.tenPrice a b)).foldl (· + ·) 0

def countLabel (rows : List Row) (l : Label) :=
  (rows.map fun r => r.countP (· == l)).sum

def labelBalance (p : Pair) (a b : Nat) :=
  countLabel p.light (9,a,b) == countLabel p.heavy (8,a,b) &&
  (countLabel p.light (8,a,b)) % 2 == 0 &&
  (countLabel p.heavy (9,a,b)) % 2 == 0

def sameTriangles (rows : List Row) (d : Nat) :=
  (rows.map fun r => (r.map fun (k,a,b) =>
    if k != d then 0 else if d == 8 then a-b else b).sum).sum

def balanced (n : Nat) (p : Pair) :=
  p.light.length * 2 == n && p.heavy.length * 2 == n &&
  p.light.all (fun r => r.length == 8) && p.heavy.all (fun r => r.length == 9) &&
  p.rows.all (fun r => decide (0 ≤ rowSlack r) &&
    r.all fun (d,a,b) => (d == 8 || d == 9) && decide (2 ≤ a ∧ a ≤ 4 ∧ b ≤ a)) &&
  ((p.rows.map rowSlack).foldl (· + ·) 0) == 2 * (n : Int) &&
  sameTriangles p.light 8 % 6 == 0 && sameTriangles p.heavy 9 % 6 == 0 &&
  [2,3,4].all fun a => (List.range (a+1)).all (labelBalance p a)

set_option maxHeartbeats 800000 in
theorem audit32 : pairs32.length = 6 ∧ pairs32.all (balanced 32) = true ∧
    pairs32.all reject = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem audit36 : pairs36.length = 9 ∧ pairs36.all (balanced 36) = true ∧
    pairs36.all reject = true := by decide +kernel

/-- Three counts of rows with specified label multiplicities distinguish the
fifteen multisets even after permuting both the rows and their incidences. -/
def signature (p : Pair) : Nat × Nat × Nat :=
  let occurs (l : Label) (n : Nat) :=
    p.light.countP fun r => r.countP (· == l) == n
  (occurs (8,3,2) 2, occurs (9,2,2) 2, occurs (9,3,2) 1)

theorem distinct : ((pairs32 ++ pairs36).map signature).Nodup := by decide +kernel

theorem exclude {Q : Host} {p : Pair} (h : p ∈ pairs32 ++ pairs36) : ¬ Represents Q p := by
  apply sound
  rcases List.mem_append.mp h with a | b
  · exact List.all_eq_true.mp audit32.2.2 _ a
  · exact List.all_eq_true.mp audit36.2.2 _ b

def covered (Q : Host) : Prop := ∃ p ∈ pairs32 ++ pairs36, Represents Q p

theorem noCovered (Q : Host) : ¬ covered Q := by
  rintro ⟨p,h,u⟩
  exact exclude h u

end Erdos151.Order67.LowerDensity.Residual
