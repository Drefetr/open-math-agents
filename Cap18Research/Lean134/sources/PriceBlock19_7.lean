import PriceParts19
namespace Erdos151.Cap18.Q19
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def block7 : Block := ⟨82, 9, 28876, 5262, 6609, 0, 260900, 24329, 0, 69, 1936728, 21, 95, 54649610, 0, 4455790, 0⟩
private theorem ok7_0 : part block7 0 = true := by decide +kernel
private theorem ok7_1 : part block7 1 = true := by decide +kernel
private theorem ok7_2 : part block7 2 = true := by decide +kernel
private theorem ok7_3 : part block7 3 = true := by decide +kernel
private theorem ok7_4 : part block7 4 = true := by decide +kernel
theorem block7_valid : block7.valid = true :=
  joinParts block7 ok7_0 ok7_1 ok7_2 ok7_3 ok7_4

end Erdos151.Cap18.Q19
