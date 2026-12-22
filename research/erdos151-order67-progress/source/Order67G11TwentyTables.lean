import Order67G11TwentyTablesData
import Order67G11LargeRows
import Order67G11CoreSizeTwenty

/-! The same core-size theorem improves every noncolourable row. The
lower caps at safe cap twelve inherit the common cap-eleven theorem. -/
namespace Erdos151.Order67.G11.Twenty
open SimpleGraph G11Core

private theorem size {n : Nat} (G Q : SimpleGraph (Fin n)) (c : Critical G Q) :
    20 ≤ (active Q).card := c.twenty

theorem table20_8_sound : table20_8.Sound 20 13 8 :=
  large_checked_table_sound size empty_table_sound checked20_8

theorem table20_9_sound : table20_9.Sound 20 13 9 :=
  large_checked_table_sound size table20_8_sound checked20_9

theorem table20_10_sound : table20_10.Sound 20 13 10 :=
  large_checked_table_sound size table20_9_sound checked20_10

theorem table20_11_sound : table20_11.Sound 20 13 11 :=
  large_checked_table_sound size table20_10_sound checked20_11

private theorem previous {K : Nat} (hk : K ≤ 20) : table20_11.Sound K 13 11 := by
  intro V _ _ L _ _ h4 cap hH hD
  exact table20_11_sound L h4 cap (hH.trans hk) hD

theorem table20_sound : table20.Sound 20 13 12 :=
  large_checked_table_sound size (previous (by decide : 20 ≤ 20)) checked20

theorem table19_sound : table19.Sound 19 13 12 :=
  large_checked_table_sound size (previous (by decide : 19 ≤ 20)) checked19

theorem table18_sound : table18.Sound 18 13 12 :=
  large_checked_table_sound size (previous (by decide : 18 ≤ 20)) checked18

theorem table17_sound : table17.Sound 17 13 12 :=
  large_checked_table_sound size (previous (by decide : 17 ≤ 20)) checked17

theorem table16_sound : table16.Sound 16 13 12 :=
  large_checked_table_sound size (previous (by decide : 16 ≤ 20)) checked16

theorem table15_sound : table15.Sound 15 13 12 :=
  large_checked_table_sound size (previous (by decide : 15 ≤ 20)) checked15

theorem table14_sound : table14.Sound 14 13 12 :=
  large_checked_table_sound size (previous (by decide : 14 ≤ 20)) checked14

theorem table13_sound : table13.Sound 13 13 12 :=
  large_checked_table_sound size (previous (by decide : 13 ≤ 20)) checked13

theorem table12_sound : table12.Sound 12 13 12 :=
  large_checked_table_sound size (previous (by decide : 12 ≤ 20)) checked12

#print axioms table20_sound
#print axioms table19_sound
#print axioms table18_sound
#print axioms table17_sound
#print axioms table16_sound
#print axioms table15_sound
#print axioms table14_sound
#print axioms table13_sound
#print axioms table12_sound
end Erdos151.Order67.G11.Twenty
