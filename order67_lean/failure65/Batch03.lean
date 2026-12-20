import order67_lean.failure65.Scan

/-! Kernel evaluation in bounded batches. Extract.py regenerates the
batches in the exact order of the archived codes. -/

namespace Erdos151.Order67.Failure
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem ok15 : codes015.all checkCode = true := by decide +kernel
theorem ok16 : codes016.all checkCode = true := by decide +kernel
theorem ok17 : codes017.all checkCode = true := by decide +kernel
theorem ok18 : codes018.all checkCode = true := by decide +kernel
theorem ok19 : codes019.all checkCode = true := by decide +kernel

end Erdos151.Order67.Failure
