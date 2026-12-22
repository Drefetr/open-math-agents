import order67_lean.failure65.Scan

/-! Kernel evaluation in bounded batches. Extract.py regenerates the
batches in the exact order of the archived codes. -/

namespace Erdos151.Order67.Failure
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem ok65 : codes065.all checkCode = true := by decide +kernel
theorem ok66 : codes066.all checkCode = true := by decide +kernel
theorem ok67 : codes067.all checkCode = true := by decide +kernel
theorem ok68 : codes068.all checkCode = true := by decide +kernel
theorem ok69 : codes069.all checkCode = true := by decide +kernel

end Erdos151.Order67.Failure
