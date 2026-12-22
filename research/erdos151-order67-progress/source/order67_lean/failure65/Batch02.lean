import order67_lean.failure65.Scan

/-! Kernel evaluation in bounded batches. Extract.py regenerates the
batches in the exact order of the archived codes. -/

namespace Erdos151.Order67.Failure
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem ok10 : codes010.all checkCode = true := by decide +kernel
theorem ok11 : codes011.all checkCode = true := by decide +kernel
theorem ok12 : codes012.all checkCode = true := by decide +kernel
theorem ok13 : codes013.all checkCode = true := by decide +kernel
theorem ok14 : codes014.all checkCode = true := by decide +kernel

end Erdos151.Order67.Failure
