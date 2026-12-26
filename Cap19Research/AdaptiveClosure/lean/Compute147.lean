import PriceAll

/-! The original Boolean follows from the certified witnesses and seed bounds. -/
namespace Erdos151.Cap19

theorem checked147 : Grid147.check bids147 = true := Erdos151.PriceCheck.Replay.kernelChecked147

theorem covered147 : Covered := Grid147.sound checked147

#print axioms checked147
#print axioms covered147
end Erdos151.Cap19
