import order67_lean.master.CaseData

/-! Compare the weighted deletion payment directly with the ambient width. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

theorem fee_bound (f : Facts G) (stop : NoSigning G) (size : supportSize G ≤ 35)
    (hi : exc (J G) ≤ 88) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    29 * 1336 - loss32 (exc (J G)) (debt G) ≤ 29 * Selection.width G -
      Exterior41.total (fun v => fee28 (Reduction.bareDegree G v)) := by
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have bill := force32_payment f.free f.cap stop f.bad size f.floor f.individual hi nine ten ret
  unfold wScore at bill
  have ub : width3 G r ≤ 3 * Selection.width G := by
    unfold width3 Selection.width
    rw [← total_mul]
    apply Exterior41.total_le
    intro v
    unfold LowerPrices.width
    dsimp only
    split <;> split <;> omega
  omega

theorem mixed_fee (f : Facts G) (l : Lower) (stop : NoSigning G) (size : supportSize G = 32)
    (e : exc (J G) = 18) (d : debt G = 23) : 29 * 1336 - 546 ≤ 29 * Selection.width G -
      Exterior41.total (fun v => fee28 (Reduction.bareDegree G v)) := by
  have h := fee_bound f stop (by omega) (by omega) l.nine l.ten
  rwa [e,d,show loss32 18 23 = 546 by decide +kernel] at h

end Erdos151.Order67.Master
