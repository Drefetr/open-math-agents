import order67_lean.failure65.Scan

/-! Kernel evaluation in bounded batches. Extract.py regenerates the
batches in the exact order of the archived codes. -/

namespace Erdos151.Order67.Failure
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem ok80 : codes080.all checkCode = true := by decide +kernel
theorem ok81 : codes081.all checkCode = true := by decide +kernel
theorem ok82 : codes082.all checkCode = true := by decide +kernel
theorem ok83 : codes083.all checkCode = true := by decide +kernel
theorem ok84 : codes084.all checkCode = true := by decide +kernel

end Erdos151.Order67.Failure
