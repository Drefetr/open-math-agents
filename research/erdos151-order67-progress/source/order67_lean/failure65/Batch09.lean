import order67_lean.failure65.Scan

/-! Kernel evaluation in bounded batches. Extract.py regenerates the
batches in the exact order of the archived codes. -/

namespace Erdos151.Order67.Failure
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem ok45 : codes045.all checkCode = true := by decide +kernel
theorem ok46 : codes046.all checkCode = true := by decide +kernel
theorem ok47 : codes047.all checkCode = true := by decide +kernel
theorem ok48 : codes048.all checkCode = true := by decide +kernel
theorem ok49 : codes049.all checkCode = true := by decide +kernel

end Erdos151.Order67.Failure
