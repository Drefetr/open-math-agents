import order67_lean.master.FlexBill
import order67_lean.master.SlopeCheck34

namespace Erdos151.Order67.Master.Spend34.Sloped.Flex
open Reduction Exterior41 LowerPrices Lower33 PurePrices
open scoped Classical

noncomputable def k (G : Host) (x : V) : Int := linkEdges (marked G) x - (degree (marked G) x : Int)
noncomputable def rho (G : Host) : Int := triangles (marked G) - edges (marked G)

def RowBound (G : Host) : Prop :=
  ∀ x, high G x →
    0 ≤ 2*(Selection.width G - fee false (degree G x) (Selection.r G x) -
      2*neighbours (Selection.bareNet G) (fun y => (degree G y:Int)+Reduction.bareDegree G y) x) +
      (if 0 < Selection.r G x then rho G - neighbours (Selection.bareNet G) (k G) x else 0)

def SlopeBound (G : Host) : Prop :=
  ∀ x, high G x → 0 < Selection.r G x → ∀ u v a b : Int, v ≤ u → 0 ≤ v →
    supports (66-degree G x) u a → supports (66-degree G x) v b →
    0 ≤ 2*(v*(Selection.width G - 2*neighbours (Selection.bareNet G)
        (fun y => (degree G y:Int)+Reduction.bareDegree G y) x) +
      (u-v)*(594-exc (J G) - 2*neighbours (Selection.bareNet G)
        (fun y => (Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then 0 else (degree G y:Int))) x)
      - (2*(33-(Selection.r G x:Int))*a + 2*((66-(degree G x:Int))-(33-(Selection.r G x:Int)))*b)) +
      u*(rho G - neighbours (Selection.bareNet G) (k G) x)

end Erdos151.Order67.Master.Spend34.Sloped.Flex
