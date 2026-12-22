import order67_lean.failure65.Scan

/-! Kernel evaluation in bounded batches. Extract.py regenerates the
batches in the exact order of the archived codes. -/

namespace Erdos151.Order67.Failure
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem ok90 : codes090.all checkCode = true := by decide +kernel
theorem ok91 : codes091.all checkCode = true := by decide +kernel
theorem ok92 : codes092.all checkCode = true := by decide +kernel
theorem ok93 : codes093.all checkCode = true := by decide +kernel
theorem ok94 : codes094.all checkCode = true := by decide +kernel

end Erdos151.Order67.Failure
