import Order67G11Sixteen
import Order67G11SeventeenTablesData

/-! Weighted child columns by inherited high count.
The fourteen-high column uses the fifteen-high bounds at safe cap eleven. -/

namespace Erdos151.Order67.G11.Seventeen

theorem table17_8_sound : table17_8.Sound 17 13 8 :=
  checked_table_sound empty_table_sound checked17_8

theorem table17_9_sound : table17_9.Sound 17 13 9 :=
  checked_table_sound table17_8_sound checked17_9

theorem table17_10_sound : table17_10.Sound 17 13 10 :=
  checked_table_sound table17_9_sound checked17_10

theorem table17_11_sound : table17_11.Sound 17 13 11 :=
  checked_table_sound table17_10_sound checked17_11

theorem table16_11_sound : table16_11.Sound 16 13 11 :=
  checked_table_sound Sixteen.table10_sound checked16_11

theorem table15_11_sound : table15_11.Sound 15 13 11 :=
  checked_table_sound Fifteen.table10_sound checked15_11

theorem table17_sound : table17.Sound 17 13 12 :=
  checked_table_sound table17_11_sound checked17

theorem table16_sound : table16.Sound 16 13 12 :=
  checked_table_sound table16_11_sound checked16

theorem table15_sound : table15.Sound 15 13 12 :=
  checked_table_sound table15_11_sound checked15

private theorem fourteen_previous : table15_11.Sound 14 13 11 := by
  intro V _ _ L _ _ h4 cap hH hD
  exact table15_11_sound L h4 cap (hH.trans (by decide : 14 ≤ 15)) hD

theorem table14_sound : table14.Sound 14 13 12 :=
  checked_table_sound fourteen_previous checked14

#print axioms table14_sound
#print axioms table15_sound
#print axioms table16_sound
#print axioms table17_sound

end Erdos151.Order67.G11.Seventeen
