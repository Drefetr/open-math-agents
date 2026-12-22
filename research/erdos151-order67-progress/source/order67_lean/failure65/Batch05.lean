import order67_lean.failure65.Scan

/-! Kernel evaluation in bounded batches. Extract.py regenerates the
batches in the exact order of the archived codes. -/

namespace Erdos151.Order67.Failure
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem ok25 : codes025.all checkCode = true := by decide +kernel
theorem ok26 : codes026.all checkCode = true := by decide +kernel
theorem ok27 : codes027.all checkCode = true := by decide +kernel
theorem ok28 : codes028.all checkCode = true := by decide +kernel
theorem ok29 : codes029.all checkCode = true := by decide +kernel

end Erdos151.Order67.Failure
