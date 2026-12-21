import order67_lean.master.NineCost22

/-! The price received by a light root depends on which of its heavy
neighbours are large. Check every such submask of every accepted
eight-chart against the same integer bound. -/
namespace Erdos151.Order67.Master.Price22
open PathRank

noncomputable def part8 (g : Group) (m t : Nat) (i : Fin g.rows.length) : Int :=
  let r := g.rows.get i
  if m.testBit i.val then
    if t.testBit i.val then fee (bits g.rows.length r) (bits g.rows.length (r &&& m))
    else fee9 (bits g.rows.length r) (bits g.rows.length (r &&& m)) (bits g.rows.length (r &&& t))
  else 0

private noncomputable def check8 (g : Group) : Bool :=
  g.rows.length != 8 || g.masks.all fun m => !g.accept m ||
    (List.range 256).all fun t => (t &&& m) != t ||
      decide (300 ≤ ((List.finRange g.rows.length).map (part8 g m t)).sum)

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
private theorem check0 : batch0.all check8 = true := by decide +kernel
private theorem check1 : batch1.all check8 = true := by decide +kernel
private theorem check2 : batch2.all check8 = true := by decide +kernel
private theorem check3 : batch3.all check8 = true := by decide +kernel
private theorem check4 : batch4.all check8 = true := by decide +kernel
private theorem check5 : batch5.all check8 = true := by decide +kernel
private theorem check6 : batch6.all check8 = true := by decide +kernel
private theorem check7 : batch7.all check8 = true := by decide +kernel
private theorem batch8_checked : batch8.all check8 = true := by decide +kernel
private theorem check9 : batch9.all check8 = true := by decide +kernel
private theorem check10 : batch10.all check8 = true := by decide +kernel
private theorem check11 : batch11.all check8 = true := by decide +kernel
private theorem check12 : batch12.all check8 = true := by decide +kernel

private theorem checked8 : book.all check8 = true := by
  simp only [book, List.all_append,
    check0, check1, check2, check3, check4, check5, check6,
    check7, batch8_checked, check9, check10, check11, check12, Bool.and_self]

theorem eight_cost (g : Group) (m t : Nat) (hg : g ∈ book) (hm : m ∈ g.masks)
    (acc : g.accept m = true) (d : g.rows.length = 8) (ts : t &&& m = t) (small : t < 256) :
    300 ≤ ((List.finRange g.rows.length).map (part8 g m t)).sum := by
  have ok := List.all_eq_true.mp checked8 g hg
  simp only [check8,d,bne_self_eq_false,Bool.false_or,List.all_eq_true] at ok
  have h := ok m hm
  simp only [acc,Bool.not_true,Bool.false_or,List.all_eq_true] at h
  simpa [ts] using h t (List.mem_range.mpr small)

end Erdos151.Order67.Master.Price22
