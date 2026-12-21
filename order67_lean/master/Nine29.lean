import order67_lean.master.StarCheck20

/-! Among admitted nine-links there are no costs strictly between 28
and 36. Even a flagged chart has cost at most 46. -/
namespace Erdos151.Order67.Master.SmallStar
open PathRank

noncomputable def price29 (g : Group) : Bool :=
  g.rows.length != 9 || g.masks.all fun m => !g.accept m || !PriceSmall.valid g m ||
    decide (-46 ≤ PriceSmall.charge g m ∧
      (PriceSmall.charge g m < -35 ∨ -28 ≤ PriceSmall.charge g m))

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
private theorem p0 : batch0.all price29 = true := by decide +kernel
private theorem p1 : batch1.all price29 = true := by decide +kernel
private theorem p2 : batch2.all price29 = true := by decide +kernel
private theorem p3 : batch3.all price29 = true := by decide +kernel
private theorem p4 : batch4.all price29 = true := by decide +kernel
private theorem p5 : batch5.all price29 = true := by decide +kernel
private theorem p6 : batch6.all price29 = true := by decide +kernel
private theorem p7 : batch7.all price29 = true := by decide +kernel
private theorem p8 : batch8.all price29 = true := by decide +kernel
private theorem p9 : batch9.all price29 = true := by decide +kernel
private theorem p10 : batch10.all price29 = true := by decide +kernel
private theorem p11 : batch11.all price29 = true := by decide +kernel
private theorem p12 : batch12.all price29 = true := by decide +kernel

theorem priced29 : book.all price29 = true := by
  simp only [book,List.all_append,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,Bool.and_self]

end Erdos151.Order67.Master.SmallStar
