import order67_lean.master.Starts20
import order67_lean.master.SmallPrice20Rows

/-! Debit every non-start by the minimum degree specified by its mask.
A start is debited only for its edge to the centre and its common
neighbours. This bounds the sum of the remainder edge count and all
prescription sizes, independently of which heavy positions are tens. -/
namespace Erdos151.Order67.Master.SmallStar
open PathRank

def low (g : Group) (m : Nat) (i : Fin g.rows.length) : Int :=
  if m.testBit i.val then 9 else 8

noncomputable def debit (g : Group) (m : Nat) (i : Fin g.rows.length) : Int :=
  if start g m i then 1 + (bits g.rows.length (g.rows.get i) : Int) else low g m i

noncomputable def test (g : Group) (m n : Nat) : Bool :=
  let I := List.finRange g.rows.length
  let p := (I.filter (start g m)).length
  let total := 8*(n : Int) + 20 + g.ordered
  let e := total - 2*(I.map (low g m)).sum
  let jointCost := total - 2*(I.map (debit g m)).sum
  if n = 30 then decide (5 ≤ p ∧ e ≤ 136 ∧ jointCost ≤ 10*(p : Int) + 132)
  else decide (7 ≤ p ∧ e ≤ 142 ∧ jointCost ≤ 10*(p : Int) + 138)

noncomputable def screen (g : Group) : Bool :=
  g.rows.length != 9 || g.masks.all fun m => !g.accept m ||
    ((!PriceSmall.bad 30 g m || test g m 30) &&
     (!PriceSmall.bad 31 g m || test g m 31))

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
private theorem s0 : batch0.all screen = true := by decide +kernel
private theorem s1 : batch1.all screen = true := by decide +kernel
private theorem s2 : batch2.all screen = true := by decide +kernel
private theorem s3 : batch3.all screen = true := by decide +kernel
private theorem s4 : batch4.all screen = true := by decide +kernel
private theorem s5 : batch5.all screen = true := by decide +kernel
private theorem s6 : batch6.all screen = true := by decide +kernel
private theorem s7 : batch7.all screen = true := by decide +kernel
private theorem s8 : batch8.all screen = true := by decide +kernel
private theorem s9 : batch9.all screen = true := by decide +kernel
private theorem s10 : batch10.all screen = true := by decide +kernel
private theorem s11 : batch11.all screen = true := by decide +kernel
private theorem s12 : batch12.all screen = true := by decide +kernel

theorem screened : book.all screen = true := by
  simp only [book,List.all_append,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,Bool.and_self]

end Erdos151.Order67.Master.SmallStar
