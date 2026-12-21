import order67_lean.pathrank.SeedSlack

/-! Integer prices for the excess-twenty comparison. Entries not used by
the accepted degree-eight charts have price zero. This lets the nine-link
test include all accepted masks without a second admissibility filter. -/
namespace Erdos151.Order67.Master.Price20
open Reduction Exterior41 PathRank
open scoped Classical

def price : Nat → Nat → Int
  | 2,2 => 168
  | 3,0 => 264
  | 3,1 => 346
  | 3,2 => 212
  | 3,3 => 186
  | 4,4 => 168
  | _,_ => 0

def signed (light heavy : Bool) (p j : Nat) : Int :=
  if light then (if heavy then price p j else 0)
  else if heavy then 0 else -price p j

def part (g : Group) (m : Nat) (i : Fin g.rows.length) : Int :=
  let r := g.rows.get i
  signed (g.rows.length == 8) (m.testBit i.val)
    (bits g.rows.length r) (bits g.rows.length (r &&& m))

noncomputable def charge (g : Group) (m : Nat) : Int :=
  ((List.finRange g.rows.length).map (part g m)).sum

noncomputable def check (g : Group) : Bool :=
  g.masks.all fun m => !g.accept m ||
    decide (1380 + 9 * g.ordered ≤
      2167 * ((g.rows.length : Int) - 8) + 27 * g.rows.length + charge g m)

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
private theorem check0 : batch0.all check = true := by decide +kernel
private theorem check1 : batch1.all check = true := by decide +kernel
private theorem check2 : batch2.all check = true := by decide +kernel
private theorem check3 : batch3.all check = true := by decide +kernel
private theorem check4 : batch4.all check = true := by decide +kernel
private theorem check5 : batch5.all check = true := by decide +kernel
private theorem check6 : batch6.all check = true := by decide +kernel
private theorem check7 : batch7.all check = true := by decide +kernel
private theorem check8 : batch8.all check = true := by decide +kernel
private theorem check9 : batch9.all check = true := by decide +kernel
private theorem check10 : batch10.all check = true := by decide +kernel
private theorem check11 : batch11.all check = true := by decide +kernel
private theorem check12 : batch12.all check = true := by decide +kernel

theorem checked : book.all check = true := by
  simp only [book, List.all_append,
    check0, check1, check2, check3, check4, check5, check6,
    check7, check8, check9, check10, check11, check12, Bool.and_self]

end Erdos151.Order67.Master.Price20
