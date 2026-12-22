import order67_lean.lowerdensity.PriceCheck

/-! Check every heavy mask on each listed link, subject only to the
listed exclusions. At nine, a certified upper bound at a submask
can cover all its supersets. The fee itself need not be monotone. -/
namespace Erdos151.Order67.LowerDensity.Small
open Reduction Exterior41 PathRank

structure Case where
  rows : List Nat
  clauses : List Nat
  stops : List Nat

def Case.group (c : Case) : Group := ⟨c.rows,[],[]⟩

def hit (m : Nat) (clauses : List Nat) : Bool :=
  clauses.all fun s => (m &&& s) != 0

noncomputable def check (c : Case) : Bool :=
  let d := c.rows.length
  let rhs := 488 + 1680 * ((d : Int) - 8) - 52 * c.group.ordered
  (c.stops.all fun u => d == 9 && decide (Ten.limit c.rows u ≤ 2168)) &&
    (List.range (2^d)).all fun m => !(hit m c.clauses) ||
      (c.stops.any fun u => (u &&& m) == u) || decide (-c.group.tenNet m ≤ rhs)

theorem bound {c : Case} {m : Nat} {Q : Host} {v : V} (ok : check c = true)
    (small : m < 2^c.rows.length) (hits : hit m c.clauses = true)
    (a : Chart Q v c.group m) (lo : MinEight Q) :
    score Q v ≤ 488 + 1680 * ((degree Q v : Int) - 8) := by
  have d : c.rows.length = degree Q v := a.size
  unfold check at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨stops,all⟩ := ok
  have h := List.all_eq_true.mp all m (List.mem_range.mpr small)
  simp only [hits,Bool.not_true,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with someStop | h
  · obtain ⟨u,hu,sub⟩ := List.any_eq_true.mp someStop
    have eq := eq_of_beq sub
    have le : Ten.Contains u m := by
      intro i hi
      have z := congrArg (fun t => Nat.testBit t i) eq
      simpa [Nat.testBit_and,hi] using z
    have good := List.all_eq_true.mp stops u hu
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at good
    have upper : score Q v ≤ (Ten.limit c.rows u : Int) :=
      Ten.transfer (c := ⟨c.rows,[]⟩) a lo (by omega) le
    omega
  · rw [a.ordered_transfer,a.ten_transfer id (fun w g => lo w g.1)] at h
    unfold score
    omega

end Erdos151.Order67.LowerDensity.Small
