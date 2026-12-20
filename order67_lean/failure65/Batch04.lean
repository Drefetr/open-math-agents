import order67_lean.failure65.Scan

/-! Kernel evaluation in bounded batches. Extract.py regenerates the
batches in the exact order of the archived codes. -/

namespace Erdos151.Order67.Failure
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem ok20 : codes020.all checkCode = true := by decide +kernel
theorem ok21 : codes021.all checkCode = true := by decide +kernel
theorem ok22 : codes022.all checkCode = true := by decide +kernel
theorem ok23 : codes023.all checkCode = true := by decide +kernel
theorem ok24 : codes024.all checkCode = true := by decide +kernel

end Erdos151.Order67.Failure
