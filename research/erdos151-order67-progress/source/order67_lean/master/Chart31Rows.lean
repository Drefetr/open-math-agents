import order67_lean.pathrank.SeedSlack

/-! Outside a listed path at most one light position can be missed.
When a missed light has only two hits, no position on the path can
have degree ten. A second path may force such a position to be large. -/
namespace Erdos151.Order67.Master.Missed22
open PathRank

def noLarge (g : Group) (m p : Nat) : Bool :=
  g.paths.all fun q =>
    (List.finRange g.rows.length).all fun i =>
      q.testBit i.val || m.testBit i.val ||
        (List.finRange g.rows.length).all fun j =>
          !p.testBit j.val || q.testBit j.val || !(g.rows.get i).testBit j.val

def permit (g : Group) (m p : Nat) : Bool :=
  (List.finRange g.rows.length).all fun i =>
    p.testBit i.val || m.testBit i.val ||
      (((List.finRange g.rows.length).all fun j =>
          p.testBit j.val || m.testBit j.val || j == i) &&
        (let hits := bits g.rows.length (p &&& (255 ^^^ m)) +
          bits g.rows.length (p &&& g.rows.get i)
         decide (2 ≤ hits) && (decide (3 ≤ hits) || noLarge g m p)))

def check (g : Group) : Bool :=
  g.rows.length != 8 || g.masks.all fun m =>
    g.accept m || !(g.paths.all (permit g m))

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

end Erdos151.Order67.Master.Missed22
