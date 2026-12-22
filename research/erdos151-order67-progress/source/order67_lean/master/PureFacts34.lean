import order67_lean.master.FlexTransfer
import order67_lean.master.LinkLower
import order67_lean.master.DebtWindow34

/-! Calibrate the link sum and the strict cost on the same marked host.
Each triangle is counted three times in the sum of unordered links. -/
namespace Erdos151.Order67.Master.Spend34.Sloped.Flex
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

theorem link_total (f : Facts G) (p : Exterior G) :
    Exterior41.total (k G) = (264+exc (J G))/2 + 3*rho G := by
  have sum : 2*Exterior41.total (linkEdges (marked G)) =
      6*triangles (marked G) := by
    rw [← total_mul,← triangle_count]
    apply total_congr
    intro x
    exact (twice_edges _).symm
  have twiceM : 264 + exc (J G) = 2*edges (marked G) := by
    unfold exc
    rw [orderJ f.free,p.exactMarks,p.size,twice_edges]
    omega
  unfold k rho
  rw [total_sub,sum_degree,twice_edges]
  omega

theorem cost_total
    (strict : Exterior41.total (fun y => strictCost (degree (marked G) y)) +
        312*(triangles (marked G)-edges (marked G)) ≤
        if exc (J G) = 18 then 2352 else 6400) :
    Exterior41.total (fun x => keep (active G x) (strictCost (degree (marked G) x))) ≤
      (if exc (J G)=18 then 2352 else 6400) - 312*rho G := by
  apply Int.le_trans _ (show Exterior41.total (fun y => strictCost (degree (marked G) y)) ≤
      _ from by unfold rho;omega)
  apply total_le
  intro x
  unfold keep strictCost
  split <;> omega

end Erdos151.Order67.Master.Spend34.Sloped.Flex
