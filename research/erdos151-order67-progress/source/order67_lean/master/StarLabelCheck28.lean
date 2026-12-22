import order67_lean.master.StarRemainder20
import order67_lean.master.LinkLower

/-! Whenever the degree across a light incidence is nine, its
codegree and common heavy count must occur at the nine endpoint.
All other heavy incidences cost at least two units of excess. -/
namespace Erdos151.Order67.Master.SmallStar
open Reduction Exterior41 PathRank
open private fast fast_eq from order67_lean.pathrank.SeedSlack
open private transport_le remainder_edges from order67_lean.master.StarRemainder20

def possible (p j : Nat) : Bool :=
  decide (p = 2 ∨ (p = 3 ∧ 1 ≤ j) ∨ (p = 4 ∧ 3 ≤ j))

def compatible (g : Group) (m : Nat) (i : Fin g.rows.length) : Bool :=
  let r := g.rows.get i
  possible (fast g.rows.length r) (fast g.rows.length (r &&& m))

def eightCost (g : Group) (m : Nat) (i : Fin g.rows.length) : Int :=
  if m.testBit i.val then (if compatible g m i then 9 else 10) else 8

noncomputable def incidenceCheck (g : Group) : Bool :=
  if g.rows.length = 8 then g.masks.all fun m =>
    decide (g.ordered + 114 ≤ 2 * ((List.finRange g.rows.length).map (eightCost g m)).sum)
  else if g.rows.length = 9 then g.masks.all fun m =>
    (List.finRange g.rows.length).all fun i => m.testBit i.val || compatible g m i
  else true

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private theorem row0 : batch0.all incidenceCheck = true := by decide +kernel
private theorem row1 : batch1.all incidenceCheck = true := by decide +kernel
private theorem row2 : batch2.all incidenceCheck = true := by decide +kernel
private theorem row3 : batch3.all incidenceCheck = true := by decide +kernel
private theorem row4 : batch4.all incidenceCheck = true := by decide +kernel
private theorem row5 : batch5.all incidenceCheck = true := by decide +kernel
private theorem row6 : batch6.all incidenceCheck = true := by decide +kernel
private theorem row7 : batch7.all incidenceCheck = true := by decide +kernel
private theorem row8 : batch8.all incidenceCheck = true := by decide +kernel
private theorem row9 : batch9.all incidenceCheck = true := by decide +kernel
private theorem row10 : batch10.all incidenceCheck = true := by decide +kernel
private theorem row11 : batch11.all incidenceCheck = true := by decide +kernel
private theorem row12 : batch12.all incidenceCheck = true := by decide +kernel

theorem incidence_ok : book.all incidenceCheck = true := by
  simp only [book,List.all_append,row0,row1,row2,row3,row4,row5,row6,
    row7,row8,row9,row10,row11,row12,Bool.and_self]

end Erdos151.Order67.Master.SmallStar
