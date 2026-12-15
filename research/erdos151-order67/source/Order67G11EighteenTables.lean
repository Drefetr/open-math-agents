import Order67G11Rows
import Order67G11EighteenTablesData

/-! Open weighted child column at safe cap twelve for at most eighteen highs. -/

namespace Erdos151.Order67.G11.Eighteen

theorem table18_8_sound : table18_8.Sound 18 13 8 :=
  checked_table_sound empty_table_sound checked18_8

theorem table18_9_sound : table18_9.Sound 18 13 9 :=
  checked_table_sound table18_8_sound checked18_9

theorem table18_10_sound : table18_10.Sound 18 13 10 :=
  checked_table_sound table18_9_sound checked18_10

theorem table18_11_sound : table18_11.Sound 18 13 11 :=
  checked_table_sound table18_10_sound checked18_11

theorem table18_sound : table18.Sound 18 13 12 :=
  checked_table_sound table18_11_sound checked18

#print axioms table18_sound

end Erdos151.Order67.G11.Eighteen
