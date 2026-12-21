import order67_lean.master.WideCut38
import order67_lean.master.CnfPoint38
import order67_lean.master.SlopeBill38
import order67_lean.master.SharpLink37

/-! Normalize both widths after deleting a pure closed neighbourhood.
For each deficient low neighbour add one unit of slack. It pays for
the possible loss in the second width at all five chosen slopes. -/
namespace Erdos151.Order67.Master.Spend38.Sloped.Wide
open Reduction Exterior41 LowerPrices Conflict37 Lower33
open scoped Classical
variable {G : Host} {x : V}

noncomputable def slack (G : Host) (v : V) : Int :=
  keep (¬ high G v) (13 - (degree G v : Int))

noncomputable def credit (G : Host) (v : V) : Int :=
  (if 6 ≤ Reduction.bareDegree G v then 24 else 18 + (13-(degree G v:Int))) -
    (Reduction.bareDegree G v:Int) - degree G v

noncomputable def weight (G : Host) (v : V) : Int :=
  (degree G v:Int) + Reduction.bareDegree G v

noncomputable def inner (G : Host) (v : V) : Int :=
  (Selection.r G v:Int) + if 6 ≤ Reduction.bareDegree G v then 0 else (degree G v:Int)

theorem low_mass (G : Host) (x : V) :
    neighbours (Selection.bareNet G) (fun y => keep (¬ high G y) 1) x =
      (Reduction.bareDegree G x:Int) - highBare G x := by
  unfold neighbours Reduction.bareDegree highBare
  rw [← indicator,← indicator,← total_sub]
  apply total_congr
  intro y
  by_cases b : Reduction.Bare G x y <;> by_cases h : 6 ≤ Reduction.bareDegree G y <;>
    simp [keep,Selection.bareNet,b,h,high]

theorem cost_mass (G : Host) (x : V) :
    neighbours (Selection.bareNet G) (weight G) x +
      neighbours (Selection.bareNet G) (credit G) x =
    24*(Reduction.bareDegree G x:Int) -
      6*((Reduction.bareDegree G x:Int)-highBare G x) +
      neighbours (Selection.bareNet G) (slack G) x := by
  rw [← low_mass]
  unfold neighbours Reduction.bareDegree
  rw [← indicator,← total_mul,← total_mul,← total_sub,← total_add,← total_add]
  apply total_congr
  intro y
  unfold weight credit slack high keep Selection.bareNet
  simp only
  split_ifs <;> omega

theorem inner_mass (a : Initial34.Partition G) (x : V) :
    neighbours (Selection.bareNet G) (inner G) x +
      neighbours (Selection.bareNet G) (slack G) x =
    neighbours (Selection.bareNet G)
      (fun y => (Reduction.bareDegree G y:Int)-highBare G y) x +
      13*((Reduction.bareDegree G x:Int)-highBare G x) := by
  rw [← low_mass]
  unfold neighbours
  rw [← total_add,← total_mul,← total_add]
  apply total_congr
  intro y
  unfold inner slack high keep
  rw [r_eq a y]
  have := highBare_le G y
  simp only
  split_ifs <;> omega

theorem slack_pos (f : Facts G) (x : V) :
    0 ≤ neighbours (Selection.bareNet G) (slack G) x := by
  unfold neighbours
  rw [← total_zero]
  apply total_le
  intro y
  have := degree_le f.free f.cap y
  unfold slack keep
  split_ifs <;> omega

theorem projected_V (p : Exterior G) (a : Initial34.Partition G)
    (hx : high G x) {e : Int} (low : e ≤ exc (J G)) :
    18*(supportSize G:Int)-exc (J G) - 2*neighbours (Selection.bareNet G) (inner G) x ≤
      14*(supportSize G:Int)-e-22*((Reduction.bareDegree G x:Int)-highBare G x)+
        2*(2*(noContact G x:Int)+(count (singles G x)-j G x:Nat)+j G x) +
        2*neighbours (Selection.bareNet G) (slack G) x := by
  have t := inner_mass a x
  have q := Spend38.pin p (Spend38.high_pure p a x hx) hx
  omega

end Erdos151.Order67.Master.Spend38.Sloped.Wide
