import order67_lean.master.CensusPacked

namespace Erdos151.Order67.Master.Region14

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem bitSet_all_spec :
    (List.range 14).all (fun k =>
      (List.range 16384).all (fun m =>
        (bitSet k).testBit m == (((m >>> k) &&& 1) == 1))) = true := by
  decide +kernel

theorem bitSet_spec {k m : Nat} (hk : k < 14) (hm : m < 16384) :
    (bitSet k).testBit m = (((m >>> k) &&& 1) == 1) := by
  have h1 := List.all_eq_true.mp bitSet_all_spec k (List.mem_range.mpr hk)
  have h2 := List.all_eq_true.mp h1 m (List.mem_range.mpr hm)
  simpa using h2

end Erdos151.Order67.Master.Region14
