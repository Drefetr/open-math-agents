import Order67RootCoverageGroup250Raw

/-! Kernel-checked raw screens for the last four group-250 representatives. -/

namespace Erdos151.Order67

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem group250RawCheck4 : Group250RawChecks 4 := by
  constructor <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem group250RawCheck5 : Group250RawChecks 5 := by
  constructor <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem group250RawCheck6 : Group250RawChecks 6 := by
  constructor <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem group250RawCheck7 : Group250RawChecks 7 := by
  constructor <;> decide +kernel

end Erdos151.Order67
