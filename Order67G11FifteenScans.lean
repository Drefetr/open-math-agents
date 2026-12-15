import Order67G11SharpScan
import Order67G11FifteenData

/-! The order-60 certificate makes the last, open row of the cap-twelve
table into a closed one before the order-67 scan is used. -/
namespace Erdos151.Order67.G11.Fifteen
set_option maxRecDepth 180000
set_option maxHeartbeats 0

def params60 : Top := ⟨1,409,325,3268,1854,-3594,-31966⟩
def params67 : Top := ⟨1,548,325,3668,2046,-6060,-28394⟩
def closed12 : Table := { table12 with closed := true }

theorem valid60 : stageValid 60 12 20 table11 params60 15 = true := by decide +kernel
theorem valid67 : stageValid 67 13 16 closed12 params67 15 = true := by decide +kernel

#print axioms valid60
#print axioms valid67
end Erdos151.Order67.G11.Fifteen
