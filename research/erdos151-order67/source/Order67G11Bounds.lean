import Order67G11Rows
import Order67G11Data

/-! An unconditional chain of labelled graph bounds through safe cap twelve. -/
namespace Erdos151.Order67.G11

theorem table8_sound : table8.Sound 14 13 8 :=
  checked_table_sound empty_table_sound checked8

theorem table9_sound : table9.Sound 14 13 9 :=
  checked_table_sound table8_sound checked9

theorem table10_sound : table10.Sound 14 13 10 :=
  checked_table_sound table9_sound checked10

theorem table11_sound : table11.Sound 14 13 11 :=
  checked_table_sound table10_sound checked11

theorem table12_sound : table12.Sound 14 13 12 :=
  checked_table_sound table11_sound checked12

theorem table31_sound : table31.Sound 14 13 12 :=
  checked_table_sound table11_sound checked31

#print axioms table31_sound
#print axioms table8_sound
#print axioms table9_sound
#print axioms table10_sound
#print axioms table11_sound
#print axioms table12_sound
end Erdos151.Order67.G11
