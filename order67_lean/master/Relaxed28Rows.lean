import order67_lean.pathrank.SeedSlack

/-! At order 28 and excess 20 one more numerical case can survive
the path test. Such a missed light vertex can occur only if the
light positions plus its neighbours on the path number at least
three, counted with multiplicity. No degree-eight chart gains a mask. -/
namespace Erdos151.Order67.Master.Relaxed28
open PathRank

def permits (g : Group) (m p : Nat) : Bool :=
  (List.finRange g.rows.length).all fun i =>
    p.testBit i.val || m.testBit i.val ||
      decide (3 ≤ bits g.rows.length (p &&& (255 ^^^ m)) +
        bits g.rows.length (p &&& g.rows.get i))

def check (g : Group) : Bool :=
  g.rows.length != 8 || g.masks.all fun m =>
    g.accept m || !(g.paths.all (permits g m))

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

end Erdos151.Order67.Master.Relaxed28
