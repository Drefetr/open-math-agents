import PriceParts19
namespace Erdos151.Cap18.Q19
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def block4 : Block := ⟨90, 10, 10168, 2516, 3158, 2939, 231878, 0, 30327, 52, 2389342, 0, 19, 78725790, 0, 4351062, 0⟩
private theorem ok4_0 : part block4 0 = true := by decide +kernel
private theorem ok4_1 : part block4 1 = true := by decide +kernel
private theorem ok4_2 : part block4 2 = true := by decide +kernel
private theorem ok4_3 : part block4 3 = true := by decide +kernel
private theorem ok4_4 : part block4 4 = true := by decide +kernel
theorem block4_valid : block4.valid = true :=
  joinParts block4 ok4_0 ok4_1 ok4_2 ok4_3 ok4_4

end Erdos151.Cap18.Q19
