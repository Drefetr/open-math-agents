import order67_lean.master.ExcessBound37

/-! When there are twelve bare neighbours, each one-contact group
has at most two members. The amount past quota one counts doubles. -/
namespace Erdos151.Order67.Master.Conflict37
open Reduction Exterior41 LowerPrices
open scoped Classical
open private Pure.single Pure.single_bound from order67_lean.lowerprices.Pure
variable {G : Host} {x : V}

theorem excessDouble12 (pure : degree G x = Reduction.bareDegree G x)
    (d : Reduction.bareDegree G x = 12) (cap : Cap G) :
    (count (singles G x) - j G x - highBare G x) +
      (j G x - (Reduction.bareDegree G x - highBare G x)) ≤ count (doubles G x) := by
  have cost : Exterior41.total (fun y => keep (Reduction.Bare G x y)
      ((count (Pure.single G x y) - 1 : Nat) : Int)) ≤ (count (doubles G x) : Int) := by
    rw [← indicator]
    apply total_le
    intro y
    by_cases e : Reduction.Bare G x y
    · have h := (Pure.single_bound cap e).1
      simp only [doubles,e,true_and,keep,if_true]
      split <;> omega
    simp [doubles,e,keep]
  have q := Int.le_trans (excessBound pure 1) cost
  simp only [Int.natCast_one,Int.one_mul] at q
  have le : highBare G x ≤ Reduction.bareDegree G x := count_mono fun _ h => h.1
  omega

end Erdos151.Order67.Master.Conflict37
