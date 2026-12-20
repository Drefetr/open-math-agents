import order67_lean.failure65.Scan

/-! Kernel evaluation in bounded batches. Extract.py regenerates the
batches in the exact order of the archived codes. -/

namespace Erdos151.Order67.Failure
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem ok50 : codes050.all checkCode = true := by decide +kernel
theorem ok51 : codes051.all checkCode = true := by decide +kernel
theorem ok52 : codes052.all checkCode = true := by decide +kernel
theorem ok53 : codes053.all checkCode = true := by decide +kernel
theorem ok54 : codes054.all checkCode = true := by decide +kernel

end Erdos151.Order67.Failure
