import order67_lean.master.LateReversals
import order67_lean.master.LateInputs

/-! The joint comparison alone covers both edge budgets. Its strict
objective stays positive at smaller edge counts even at equality in
the triangle rank bound. -/

namespace Erdos151.Order67.Master
open Reduction Exterior41 Floor125
variable {Q G : Host}

/-- The verified strict schedule charges the excess with a positive
coefficient, so dropping an edge gives more margin than one extra
triangle. This includes every edge budget below the historic split. -/
theorem strictSchedule {m t : Int} {l : Nat} (rank : m ≤ t)
    (branch : m ≤ 123 ∨ (m = 124 ∧ m < t)) :
    13801760 ≤ lower (coeff .strict) m t l := by
  simp only [lower,coeff]
  omega

theorem forceEquality (k : K4Free Q) (m : Minimal Q) (n : order Q = 27)
    (caps : AllCaps40 Q) (tests : Screens true Q) (tables : Enumeration true)
    (le : edges Q ≤ 124) : edges Q = 124 ∧ triangles Q = edges Q := by
  obtain ⟨raw,place,cert⟩ := tables
  have lo : MinEight Q := fun x hx => (caps x hx).range.1
  have placed := initial_survival lo tests.reverse (realised k m caps tests place)
  let b := schedule .strict
  have upper : Exterior41.total (localScore Q (coeff .strict) (offersAt b true Q)) ≤
      Exterior41.total (fun _ => 0) := by
    apply Exterior41.total_le
    intro x
    by_cases on : support Q x
    · obtain ⟨r,mem,perm⟩ := survives lo tests.reverse placed 3 x on
      change localScore Q (coeff .strict) (offersAt b Mode.strict.joint Q) x ≤ 0
      rw [localScore_eq .strict b on perm]
      exact Int.le_trans (certified .strict cert _ _ mem) (by decide)
    · exact Int.le_of_eq (localScore_inactive _ _ on)
  rw [total_zero] at upper
  have pay := Int.le_trans (sum_scores (coeff .strict) (rates_ok b tests.reverse) n) upper
  have rank := (rank_iff Q).mp (triangle_rank m)
  apply Classical.byContradiction
  intro bad
  have positive := strictSchedule (l := lights Q) rank (by omega)
  omega

/-- All vertices, prescriptions and screens here belong to the same
witness Q. The pivot bound is uniform below the 124-edge endpoint. -/
theorem jointFloor (a : Review.Early) (p : ShortTables) (k : K4Free G) (c : Cap G)
    (hi : 33 ≤ highCount G) (tables : Enumeration true)
    (w : Witness G Q) (n : order Q = 27) : 125 ≤ edges Q := by
  apply Int.le_of_not_gt
  intro small
  have K := k.mono (w.1.trans (marked_sub G))
  have caps := caps40 k c hi w n (privateForty a.groups k c w)
  have tests := screens (joint := true) K w.2 n caps (Failure.generic a.positions a.stars Q)
    (fun _ => remainderFromPivots p K) (by simp only [if_true]; omega)
  obtain ⟨e,t⟩ := forceEquality K w.2 n caps tests tables (by omega)
  have hi' (x) : degree Q x ≤ 12 := by
    by_cases hx : support Q x
    · exact (caps x hx).range.2
    · simp [isolated hx]
  exact equal124 K w.2 n caps tests tables e t (reversals K hi')

structure JointData (G : Host) : Prop where
  rows : Enumeration true
  regions : Weighted27.RegionCaps G

theorem jointInputs (a : Review.Early) (p : ShortTables) (b : JointData G)
    (k : K4Free G) (c : Cap G) :
    (∃ book, Inputs G book) ∧ Exterior41.Floor125 G ∧ Hall27 G ∧ Histogram27 G :=
  ⟨⟨_,Review.data a k c⟩,fun _ _ _ h _ _ w n => jointFloor a p k c h b.rows w n,
    hallFromPrivate a.groups G, Weighted27.histogram27 b.regions⟩

end Erdos151.Order67.Master
