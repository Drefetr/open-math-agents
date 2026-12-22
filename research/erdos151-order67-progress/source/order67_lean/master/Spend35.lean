import order67_lean.master.FlexTransfer

/-! Geometry input for the unmixed 35-high case. -/
namespace Erdos151.Order67.Master.Spend35
open Reduction Exterior41 LowerPrices Lower33 PurePrices
open scoped Classical

structure Exterior (G : Host) : Prop where
  size : supportSize G = 32
  pure : ∀ v, ¬ active G v → degree G v = Reduction.bareDegree G v
  noCross : crossing G = 0
  exactMarks : J G = marked G

abbrev supports := Spend34.supports

namespace Sloped.Flex
noncomputable abbrev k := Spend34.Sloped.Flex.k
noncomputable abbrev rho := Spend34.Sloped.Flex.rho
abbrev RowBound := Spend34.Sloped.Flex.RowBound

def SlopeBound (G : Host) : Prop :=
  ∀ x, high G x → 0 < Selection.r G x → ∀ u v a b : Int, v ≤ u → 0 ≤ v →
    supports (66-degree G x) u a → supports (66-degree G x) v b →
    0 ≤ 2*(v*(Selection.width G - 2*neighbours (Selection.bareNet G)
        (fun y => (degree G y:Int)+Reduction.bareDegree G y) x) +
      (u-v)*(576-exc (J G) - 2*neighbours (Selection.bareNet G)
        (fun y => (Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then 0 else (degree G y:Int))) x)
      - (2*(32-(Selection.r G x:Int))*a + 2*((66-(degree G x:Int))-(32-(Selection.r G x:Int)))*b)) +
      u*(rho G - neighbours (Selection.bareNet G) (k G) x)

end Sloped.Flex
end Erdos151.Order67.Master.Spend35
