import order67_lean.master.NineTable30

/-! Kernel checks of the two price bounds on a part of the nine-link catalogue. -/
namespace Erdos151.Order67.Master.Thirty
open PathRank
set_option maxHeartbeats 60000000
set_option maxRecDepth 16384

private theorem test8from0 : batch8.all (covers 0 256) = true := by decide +kernel
private theorem test8from256 : batch8.all (covers 256 512) = true := by decide +kernel

theorem checked8 : batch8.all (covers 0 512) = true :=
  (join test8from0 test8from256)

end Erdos151.Order67.Master.Thirty
