import Order67G11NineteenTablesData
import Order67G11LiftRows

/-! All seven output weights are 33. A single cap-eleven table covers
every required cap on the inherited number of high vertices. -/
namespace Erdos151.Order67.G11.Nineteen

theorem table19_8_sound : table19_8.Sound 19 13 8 :=
  lifted_checked_table_sound empty_table_sound checked19_8

theorem table19_9_sound : table19_9.Sound 19 13 9 :=
  lifted_checked_table_sound table19_8_sound checked19_9

theorem table19_10_sound : table19_10.Sound 19 13 10 :=
  lifted_checked_table_sound table19_9_sound checked19_10

theorem table19_11_sound : table19_11.Sound 19 13 11 :=
  lifted_checked_table_sound table19_10_sound checked19_11

private theorem previous {K : Nat} (hk : K ≤ 19) : table19_11.Sound K 13 11 := by
  intro V _ _ L _ _ h4 cap hH hD
  exact table19_11_sound L h4 cap (hH.trans hk) hD

theorem table19_sound : table19.Sound 19 13 12 :=
  lifted_checked_table_sound (previous (by decide : 19 ≤ 19)) checked19

theorem table18_sound : table18.Sound 18 13 12 :=
  lifted_checked_table_sound (previous (by decide : 18 ≤ 19)) checked18

theorem table17_sound : table17.Sound 17 13 12 :=
  lifted_checked_table_sound (previous (by decide : 17 ≤ 19)) checked17

theorem table16_sound : table16.Sound 16 13 12 :=
  lifted_checked_table_sound (previous (by decide : 16 ≤ 19)) checked16

theorem table15_sound : table15.Sound 15 13 12 :=
  lifted_checked_table_sound (previous (by decide : 15 ≤ 19)) checked15

theorem table14_sound : table14.Sound 14 13 12 :=
  lifted_checked_table_sound (previous (by decide : 14 ≤ 19)) checked14

theorem table12_sound : table12.Sound 12 13 12 :=
  lifted_checked_table_sound (previous (by decide : 12 ≤ 19)) checked12

#print axioms table19_sound
#print axioms table18_sound
#print axioms table17_sound
#print axioms table16_sound
#print axioms table15_sound
#print axioms table14_sound
#print axioms table12_sound

end Erdos151.Order67.G11.Nineteen
