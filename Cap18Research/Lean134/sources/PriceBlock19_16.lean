import PriceParts19
namespace Erdos151.Cap18.Q19
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def block16 : Block := ⟨87, 15, 35858, 3413, 4699, 841, 271140, 7336, 0, 41, 2525946, 10, 18, 79387156, 0, 4419760, 0⟩
private theorem ok16_0 : part block16 0 = true := by decide +kernel
private theorem ok16_1 : part block16 1 = true := by decide +kernel
private theorem ok16_2 : part block16 2 = true := by decide +kernel
private theorem ok16_3 : part block16 3 = true := by decide +kernel
private theorem ok16_4 : part block16 4 = true := by decide +kernel
theorem block16_valid : block16.valid = true :=
  joinParts block16 ok16_0 ok16_1 ok16_2 ok16_3 ok16_4

end Erdos151.Cap18.Q19
