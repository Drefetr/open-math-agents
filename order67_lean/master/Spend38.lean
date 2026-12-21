import order67_lean.master.Spend37

/-! A common exterior for the two final support sizes. -/
namespace Erdos151.Order67.Master.Spend38
open Reduction Exterior41 LowerPrices Lower33 PurePrices

structure Exterior (G : Host) : Prop where
  size : supportSize G + Reduction.highCount G = 67
  pure : ∀ v, ¬ active G v → degree G v = Reduction.bareDegree G v
  noCross : crossing G = 0
  exactMarks : J G = marked G

abbrev supports := Spend34.supports

end Erdos151.Order67.Master.Spend38
