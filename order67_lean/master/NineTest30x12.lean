import order67_lean.master.NineTable30

/-! Kernel checks of the two price bounds on a part of the nine-link catalogue. -/
namespace Erdos151.Order67.Master.Thirty
open PathRank
set_option maxHeartbeats 60000000
set_option maxRecDepth 16384

private theorem test12from0 : batch12.all (covers 0 64) = true := by decide +kernel
private theorem test12from64 : batch12.all (covers 64 128) = true := by decide +kernel
private theorem test12from128 : batch12.all (covers 128 192) = true := by decide +kernel
private theorem test12from192 : batch12.all (covers 192 256) = true := by decide +kernel
private theorem test12from256 : batch12.all (covers 256 320) = true := by decide +kernel
private theorem test12from320 : batch12.all (covers 320 352) = true := by decide +kernel
private theorem test12from352 : batch12.all (covers 352 368) = true := by decide +kernel
private theorem test12from368 : batch12.all (covers 368 384) = true := by decide +kernel
private theorem test12from384 : batch12.all (covers 384 448) = true := by decide +kernel
private theorem test12from448 : batch12.all (covers 448 480) = true := by decide +kernel
private theorem test12from480 : batch12.all (covers 480 496) = true := by decide +kernel
private theorem test12from496 : batch12.all (covers 496 512) = true := by decide +kernel

theorem checked12 : batch12.all (covers 0 512) = true :=
  (join test12from0 (join test12from64 (join test12from128 (join test12from192 (join test12from256 (join test12from320 (join test12from352 (join test12from368 (join test12from384 (join test12from448 (join test12from480 test12from496)))))))))))

end Erdos151.Order67.Master.Thirty
