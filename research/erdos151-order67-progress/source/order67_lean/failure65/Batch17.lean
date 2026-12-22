import order67_lean.failure65.Scan

/-! Kernel evaluation in bounded batches. Extract.py regenerates the
batches in the exact order of the archived codes. -/

namespace Erdos151.Order67.Failure
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem ok85 : codes085.all checkCode = true := by decide +kernel
theorem ok86 : codes086.all checkCode = true := by decide +kernel
theorem ok87 : codes087.all checkCode = true := by decide +kernel
theorem ok88 : codes088.all checkCode = true := by decide +kernel
theorem ok89 : codes089.all checkCode = true := by decide +kernel

end Erdos151.Order67.Failure
