import PriceParts19
namespace Erdos151.Cap18.Q19
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def block19 : Block := ⟨85, 3, 200000, 23749, 15511, 0, 678393, 576111, 0, 96, 1526921, 23, 84, 33501947, 0, 5028830, 0⟩
private theorem ok19_0 : part block19 0 = true := by decide +kernel
private theorem ok19_1 : part block19 1 = true := by decide +kernel
private theorem ok19_2 : part block19 2 = true := by decide +kernel
private theorem ok19_3 : part block19 3 = true := by decide +kernel
private theorem ok19_4 : part block19 4 = true := by decide +kernel
theorem block19_valid : block19.valid = true :=
  joinParts block19 ok19_0 ok19_1 ok19_2 ok19_3 ok19_4

end Erdos151.Cap18.Q19
