import order67_lean.master.CensusPacked

namespace Erdos151.Order67.Master.Region14

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem candSet_all_spec :
    (List.range 9).all (fun d =>
      (List.range 16384).all (fun m =>
        (candSet d).testBit m == (popOf m == d))) = true := by
  decide +kernel

theorem candSet_spec {d m : Nat} (hd : d < 9) (hm : m < 16384) :
    (candSet d).testBit m = (popOf m == d) := by
  have h1 := List.all_eq_true.mp candSet_all_spec d (List.mem_range.mpr hd)
  have h2 := List.all_eq_true.mp h1 m (List.mem_range.mpr hm)
  simpa using h2

end Erdos151.Order67.Master.Region14
