import PriceParts19
namespace Erdos151.Cap18.Q19
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def block13 : Block := ⟨96, 13, 11000, 0, 0, 6000, 198000, 9000, 0, 33, 2916000, 0, 12, 88692004, 0, 4678833, 0⟩
private theorem ok13_0 : part block13 0 = true := by decide +kernel
private theorem ok13_1 : part block13 1 = true := by decide +kernel
private theorem ok13_2 : part block13 2 = true := by decide +kernel
private theorem ok13_3 : part block13 3 = true := by decide +kernel
private theorem ok13_4 : part block13 4 = true := by decide +kernel
theorem block13_valid : block13.valid = true :=
  joinParts block13 ok13_0 ok13_1 ok13_2 ok13_3 ok13_4

end Erdos151.Cap18.Q19
