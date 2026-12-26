import PriceParts19
namespace Erdos151.Cap18.Q19
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def block1 : Block := ⟨85, 11, 11738, 2616, 3269, 2614, 227594, 0, 24449, 51, 2276608, 0, 20, 74811232, 0, 4139750, 0⟩
private theorem ok1_0 : part block1 0 = true := by decide +kernel
private theorem ok1_1 : part block1 1 = true := by decide +kernel
private theorem ok1_2 : part block1 2 = true := by decide +kernel
private theorem ok1_3 : part block1 3 = true := by decide +kernel
private theorem ok1_4 : part block1 4 = true := by decide +kernel
theorem block1_valid : block1.valid = true :=
  joinParts block1 ok1_0 ok1_1 ok1_2 ok1_3 ok1_4

end Erdos151.Cap18.Q19
