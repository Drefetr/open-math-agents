import order67_lean.master.NineTable30

/-! Kernel checks of the two price bounds on a part of the nine-link catalogue. -/
namespace Erdos151.Order67.Master.Thirty
open PathRank
set_option maxHeartbeats 60000000
set_option maxRecDepth 16384

private theorem test9from0 : batch9.all (covers 0 128) = true := by decide +kernel
private theorem test9from128 : batch9.all (covers 128 256) = true := by decide +kernel
private theorem test9from256 : batch9.all (covers 256 320) = true := by decide +kernel
private theorem test9from320 : batch9.all (covers 320 352) = true := by decide +kernel
private theorem test9from352 : batch9.all (covers 352 384) = true := by decide +kernel
private theorem test9from384 : batch9.all (covers 384 448) = true := by decide +kernel
private theorem test9from448 : batch9.all (covers 448 512) = true := by decide +kernel

theorem checked9 : batch9.all (covers 0 512) = true :=
  (join test9from0 (join test9from128 (join test9from256 (join test9from320 (join test9from352 (join test9from384 test9from448))))))

end Erdos151.Order67.Master.Thirty
