import order67_lean.failure65.Scan

/-! Kernel evaluation in bounded batches. Extract.py regenerates the
batches in the exact order of the archived codes. -/

namespace Erdos151.Order67.Failure
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem ok70 : codes070.all checkCode = true := by decide +kernel
theorem ok71 : codes071.all checkCode = true := by decide +kernel
theorem ok72 : codes072.all checkCode = true := by decide +kernel
theorem ok73 : codes073.all checkCode = true := by decide +kernel
theorem ok74 : codes074.all checkCode = true := by decide +kernel

end Erdos151.Order67.Failure
