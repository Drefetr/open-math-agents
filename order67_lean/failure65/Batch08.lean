import order67_lean.failure65.Scan

/-! Kernel evaluation in bounded batches. Extract.py regenerates the
batches in the exact order of the archived codes. -/

namespace Erdos151.Order67.Failure
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem ok40 : codes040.all checkCode = true := by decide +kernel
theorem ok41 : codes041.all checkCode = true := by decide +kernel
theorem ok42 : codes042.all checkCode = true := by decide +kernel
theorem ok43 : codes043.all checkCode = true := by decide +kernel
theorem ok44 : codes044.all checkCode = true := by decide +kernel

end Erdos151.Order67.Failure
