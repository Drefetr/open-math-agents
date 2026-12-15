import Order67G11TwentyFiveScan
import Order67G11TwentyFiveData

/-! Kernel checks for NO2 with 13 to 19 vertices of bare degree at least eleven. -/
namespace Erdos151.Order67.G11.TwentyFive.Region15
set_option maxHeartbeats 0
set_option maxRecDepth 180000

theorem paidMarks : TwentyFour.Clip.marks L = true := by decide +kernel
theorem paidPairs : Pure.checkPairs L rebate = true := by decide +kernel
theorem steps (f : Bool) : mixedSteps (L.prices f) = true := by cases f <;> decide +kernel
theorem scan_valid : TwentyFive.scan cert reqNO2 = true := by decide +kernel
theorem valid : TwentyFive.Valid cert reqNO2 :=
  ⟨paidPairs,paidMarks,steps,scan_valid,rfl,by decide,by decide +kernel,
    by decide,by decide,by decide⟩

#print axioms valid
end Erdos151.Order67.G11.TwentyFive.Region15
