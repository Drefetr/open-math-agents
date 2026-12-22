import order67_lean.master.CensusBitSetSpec
import order67_lean.master.CensusCandSpec

namespace Erdos151.Order67.Master.Region14

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem popOf_pop_all : (List.range 16384).all (fun m => popOf m == pop m) = true := by
  decide +kernel

theorem popOf_eq_pop {m : Nat} (hm : m < 16384) : popOf m = pop m := by
  have h := List.all_eq_true.mp popOf_pop_all m (List.mem_range.mpr hm)
  simpa using h

end Erdos151.Order67.Master.Region14
