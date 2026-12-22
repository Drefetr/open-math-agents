import order67_lean.master.NineTable30

/-! Kernel checks of the two price bounds on a part of the nine-link catalogue. -/
namespace Erdos151.Order67.Master.Thirty
open PathRank
set_option maxHeartbeats 60000000
set_option maxRecDepth 16384

private theorem test0from0 : batch0.all (covers 0 512) = true := by decide +kernel

theorem checked0 : batch0.all (covers 0 512) = true :=
  test0from0

private theorem test1from0 : batch1.all (covers 0 512) = true := by decide +kernel

theorem checked1 : batch1.all (covers 0 512) = true :=
  test1from0

private theorem test3from0 : batch3.all (covers 0 512) = true := by decide +kernel

theorem checked3 : batch3.all (covers 0 512) = true :=
  test3from0

private theorem test4from0 : batch4.all (covers 0 512) = true := by decide +kernel

theorem checked4 : batch4.all (covers 0 512) = true :=
  test4from0

private theorem test5from0 : batch5.all (covers 0 512) = true := by decide +kernel

theorem checked5 : batch5.all (covers 0 512) = true :=
  test5from0

private theorem test6from0 : batch6.all (covers 0 512) = true := by decide +kernel

theorem checked6 : batch6.all (covers 0 512) = true :=
  test6from0

private theorem test7from0 : batch7.all (covers 0 512) = true := by decide +kernel

theorem checked7 : batch7.all (covers 0 512) = true :=
  test7from0

private theorem test10from0 : batch10.all (covers 0 512) = true := by decide +kernel

theorem checked10 : batch10.all (covers 0 512) = true :=
  test10from0

private theorem test11from0 : batch11.all (covers 0 512) = true := by decide +kernel

theorem checked11 : batch11.all (covers 0 512) = true :=
  test11from0

end Erdos151.Order67.Master.Thirty
