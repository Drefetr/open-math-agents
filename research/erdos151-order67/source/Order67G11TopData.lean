import Order67G11TopCheck
import Order67G11Data

/-! Both scans use the same predecessor chain through cap eleven.
The last row uses weight 31 for the original target and 37 for the extension. -/
namespace Erdos151.Order67.G11
set_option maxRecDepth 180000
set_option maxHeartbeats 0

def top13 : Top := ⟨1,444,318,503,2104,-8125,-6763⟩
def top14 : Top := ⟨1,460,370,360,2000,-9066,-9379⟩

theorem verified_top13 : topValid table31 top13 13 = true := by decide +kernel
theorem verified_top14 : topValid table12 top14 14 = true := by decide +kernel

/-- The degree-ten subfamily has no order-60 member. Only the predecessor
bound at cap eleven is used, and the core coefficient vanishes. -/
def cut60 : Dual := ⟨0,11000,46000,0,430,1880,1⟩

theorem verified_cut60 : scanDual table11 cut60 10 12 60 31 = true := by decide +kernel

#print axioms verified_top13
#print axioms verified_top14
#print axioms verified_cut60
end Erdos151.Order67.G11
