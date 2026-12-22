import order67_lean.pathrank.SeedSlack

/-! Remaining price tables for witnesses of orders 30 and 31.
The charge is positive at the light endpoint and negative at the
other endpoint. Only the six labels below can occur on mixed edges. -/
namespace Erdos151.Order67.Master.PriceSmall
open PathRank

def price : Nat → Nat → Int
  | 2,2 => 9
  | 3,0 => 12
  | 3,1 => 16
  | 3,2 => 14
  | 3,3 => 9
  | 4,4 => 9
  | _,_ => 0

def listed : Nat → Nat → Bool
  | 2,2 | 3,0 | 3,1 | 3,2 | 3,3 | 4,4 => true
  | _,_ => false

def oriented (light heavy : Bool) (p j : Nat) : Int :=
  if light then (if heavy then price p j else 0)
  else if heavy then 0 else -price p j

def part (g : Group) (m : Nat) (i : Fin g.rows.length) : Int :=
  let r := g.rows.get i
  oriented (g.rows.length == 8) (m.testBit i.val)
    (bits g.rows.length r) (bits g.rows.length (r &&& m))

noncomputable def charge (g : Group) (m : Nat) : Int :=
  ((List.finRange g.rows.length).map (part g m)).sum

def valid (g : Group) (m : Nat) : Bool :=
  (List.finRange g.rows.length).all fun i =>
    let r := g.rows.get i
    (m.testBit i.val != (g.rows.length == 8)) ||
      listed (bits g.rows.length r) (bits g.rows.length (r &&& m))

noncomputable def bad (n : Nat) (g : Group) (m : Nat) : Bool :=
  valid g m && decide (charge g m < if n = 30 then -35 else -39)

noncomputable def check (g : Group) : Bool :=
  g.rows.length != 8 || g.masks.all fun m => !g.accept m ||
    (valid g m && decide (72 ≤ charge g m))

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

end Erdos151.Order67.Master.PriceSmall
