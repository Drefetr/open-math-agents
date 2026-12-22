import order67_lean.failure65.Scan

/-! Kernel evaluation in bounded batches. Extract.py regenerates the
batches in the exact order of the archived codes. -/

namespace Erdos151.Order67.Failure
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem ok5 : codes005.all checkCode = true := by decide +kernel
theorem ok6 : codes006.all checkCode = true := by decide +kernel
theorem ok7 : codes007.all checkCode = true := by decide +kernel
theorem ok8 : codes008.all checkCode = true := by decide +kernel
theorem ok9 : codes009.all checkCode = true := by decide +kernel

end Erdos151.Order67.Failure
