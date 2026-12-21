import order67_lean.master.FlexTransfer

/-! Geometry input for the unmixed 36-high case. -/
namespace Erdos151.Order67.Master.Spend36
open Reduction Exterior41 LowerPrices Lower33 PurePrices
open scoped Classical

structure Exterior (G : Host) : Prop where
  size : supportSize G = 31
  pure : ∀ v, ¬ active G v → degree G v = Reduction.bareDegree G v
  noCross : crossing G = 0
  exactMarks : J G = marked G

abbrev supports := Spend34.supports

end Erdos151.Order67.Master.Spend36
