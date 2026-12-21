import order67_lean.master.NineTable30

/-! Kernel checks of the two price bounds on a part of the nine-link catalogue. -/
namespace Erdos151.Order67.Master.Thirty
open PathRank
set_option maxHeartbeats 60000000
set_option maxRecDepth 16384

private theorem test2from0 : batch2.all (covers 0 256) = true := by decide +kernel
private theorem test2from256 : batch2.all (covers 256 512) = true := by decide +kernel

theorem checked2 : batch2.all (covers 0 512) = true :=
  (join test2from0 test2from256)

end Erdos151.Order67.Master.Thirty
