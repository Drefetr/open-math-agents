import order67_lean.failure65.Scan

/-! Kernel evaluation in bounded batches. Extract.py regenerates the
batches in the exact order of the archived codes. -/

namespace Erdos151.Order67.Failure
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem ok60 : codes060.all checkCode = true := by decide +kernel
theorem ok61 : codes061.all checkCode = true := by decide +kernel
theorem ok62 : codes062.all checkCode = true := by decide +kernel
theorem ok63 : codes063.all checkCode = true := by decide +kernel
theorem ok64 : codes064.all checkCode = true := by decide +kernel

end Erdos151.Order67.Failure
