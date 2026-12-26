import Bids147

/-! One closed Boolean uses the Lean compiler. The structural argument and
checker soundness have no such dependency. -/
namespace Erdos151.Cap19

theorem checked147 : Grid147.check bids147 = true := by native_decide

theorem covered147 : Covered := Grid147.sound checked147

#print axioms checked147
#print axioms covered147
end Erdos151.Cap19
