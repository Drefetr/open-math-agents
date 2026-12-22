import order67_lean.failure65.Scan

/-! Kernel evaluation in bounded batches. Extract.py regenerates the
batches in the exact order of the archived codes. -/

namespace Erdos151.Order67.Failure
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem ok0 : codes000.all checkCode = true := by decide +kernel
theorem ok1 : codes001.all checkCode = true := by decide +kernel
theorem ok2 : codes002.all checkCode = true := by decide +kernel
theorem ok3 : codes003.all checkCode = true := by decide +kernel
theorem ok4 : codes004.all checkCode = true := by decide +kernel

end Erdos151.Order67.Failure
