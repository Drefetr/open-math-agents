import PriceParts19
namespace Erdos151.Cap18.Q19
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def block10 : Block := ⟨85, 11, 20025, 3900, 3781, 2925, 248461, 0, 9191, 54, 2279024, 19, 22, 66459464, 0, 4417304, 0⟩
private theorem ok10_0 : part block10 0 = true := by decide +kernel
private theorem ok10_1 : part block10 1 = true := by decide +kernel
private theorem ok10_2 : part block10 2 = true := by decide +kernel
private theorem ok10_3 : part block10 3 = true := by decide +kernel
private theorem ok10_4 : part block10 4 = true := by decide +kernel
theorem block10_valid : block10.valid = true :=
  joinParts block10 ok10_0 ok10_1 ok10_2 ok10_3 ok10_4

end Erdos151.Cap18.Q19
