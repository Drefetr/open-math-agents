import order67_lean.master.PricesEleven

/-! An integer certificate for each number of heavy positions.
With three heavy positions, separate the case where the eight light
positions attain the edge bound and therefore have no triangle. -/
namespace Erdos151.Order67.Master.ElevenLP
set_option maxRecDepth 4096
set_option maxHeartbeats 0

theorem plan3s : ∃ p, Valid p 8 3 false 30 :=
  ⟨⟨4923418, -1044723, -1473134, -104612, -52544, 455540, 20922, 1, 122921, 104612, 209700, 138849⟩, by constructor <;> decide +kernel⟩

theorem plan0 : ∃ p, Valid p 11 0 false 60 :=
  ⟨⟨7999500, -500, 0, 0, 0, 1000000, 0, 1, 1, 0, 0, 0⟩, by constructor <;> decide +kernel⟩

theorem plan1 : ∃ p, Valid p 10 1 false 50 :=
  ⟨⟨6302530, 181318, 0, -90909, 0, 803030, 0, 15153, 1, 0, 181818, 1545455⟩, by constructor <;> decide +kernel⟩

theorem plan2 : ∃ p, Valid p 9 2 false 40 :=
  ⟨⟨5492162, -2737921, -2202044, -98270, -116876, 541929, 24109, 1, 231133, 0, 239256, 75996⟩, by constructor <;> decide +kernel⟩

theorem plan3 : ∃ p, Valid p 8 3 true 32 :=
  ⟨⟨1510088, 3422693, 0, -100000, -73571, 0, 92143, 135127, 67018, 51429, 112017, 189412⟩, by constructor <;> decide +kernel⟩

theorem plan4 : ∃ p, Valid p 7 4 false 24 :=
  ⟨⟨4822134, -508183, -1078702, -128824, -23697, 382306, 27287, 1, 167745, 128824, 176217, 113600⟩, by constructor <;> decide +kernel⟩

theorem plan5 : ∃ p, Valid p 6 5 false 18 :=
  ⟨⟨4108344, 856643, -333333, -142857, 0, 367347, 40816, 47620, 190477, 142857, 95238, 95238⟩, by constructor <;> decide +kernel⟩

theorem plan6 : ∃ p, Valid p 5 6 false 12 :=
  ⟨⟨-1377899, 5251099, 1373134, -63966, -108742, 130064, 127932, 217485, 1, 68230, 63966, 236674⟩, by constructor <;> decide +kernel⟩

theorem plan7 : ∃ p, Valid p 4 7 false 8 :=
  ⟨⟨-2012027, 4604687, 1302594, -46110, -161383, 0, 146974, 213257, 1, 60519, 106628, 253602⟩, by constructor <;> decide +kernel⟩

theorem plan8 : ∃ p, Valid p 3 8 false 9 :=
  ⟨⟨-2857643, 4285214, 1714286, -71429, -142857, 0, 142857, 214287, 1, 71429, 142857, 285714⟩, by constructor <;> decide +kernel⟩

theorem plan9 : ∃ p, Valid p 2 9 false 9 :=
  ⟨⟨-2929071, 3713786, 1464286, 0, -321429, 0, 0, 285715, 1, 71429, 214286, 321429⟩, by constructor <;> decide +kernel⟩

theorem plan10 : ∃ p, Valid p 1 10 false 9 :=
  ⟨⟨-4467167, 3332833, 0, 0, -366667, 0, 0, 1, 1, 83333, 2300000, 366667⟩, by constructor <;> decide +kernel⟩

theorem plan11 : ∃ p, Valid p 0 11 false 9 :=
  ⟨⟨-500, 2726773, 0, 0, 0, 0, 0, 1, 1, 90909, 0, 0⟩, by constructor <;> decide +kernel⟩

end Erdos151.Order67.Master.ElevenLP
