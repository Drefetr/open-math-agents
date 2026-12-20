import order67_lean.master.RoundBill35
import order67_lean.master.SlopeUse35

/-! Round the slope comparison at a single high root before summing it.
Subtracting low-neighbour degree deficits compensates for replacing each
low degree by thirteen when applying the private-contact lower bound. -/
namespace Erdos151.Order67.Master.Spend35.Sloped.Busy.Rounded
open Reduction Exterior41 Lower33 LowerPrices PurePrices
open scoped Classical
open private clip from order67_lean.master.SlopeUse35
open private keep_sub from order67_lean.master.SlopeCheck34
variable {G : Host} {x : V}

private theorem contact (part : Initial34.Partition G) (h : Reduction.highCount G = 35)
    (x : V) :
    2 * neighbours (Selection.bareNet G) (fun y => (Selection.r G y:Int) +
      (if 6 ≤ Reduction.bareDegree G y then 0 else (degree G y:Int))) x +
    2 * neighbours (Selection.bareNet G) (fun y =>
      deficit (Reduction.bareDegree G y) (degree G y)) x =
    privateContact G x - 4 * (34 - (highBare G x:Int)) + (Selection.r G x:Int)*26 := by
  unfold privateContact
  rw [h]
  change _ = _ + _ - _ + (count (fun y => active G y ∧ Reduction.Bare G x y):Int)*26
  rw [← total_keep]
  have eq : (4*((35:Nat)- (highBare G x:Int) - 1)) = 4 * (34 - (highBare G x:Int)) := by omega
  have cancel (u v : Int) : u + v - u = v := by omega
  rw [eq,cancel]
  unfold neighbours
  rw [← total_mul,← total_mul,← total_add,← total_add]
  apply Exterior41.total_congr
  intro y
  have ht := Initial34.br part y
  rw [← Initial34.ht] at ht
  by_cases adj : Reduction.Bare G x y
  · by_cases hi : 6 ≤ Reduction.bareDegree G y
    · have off := (part y).mpr hi
      simp [Selection.bareNet,keep,adj,hi,off,deficit]
      omega
    have on : active G y := Classical.byContradiction fun n => hi ((part y).mp n)
    simp [Selection.bareNet,keep,adj,hi,on,deficit]
    omega
  simp [Selection.bareNet,keep,adj]

theorem rounded (f : Facts G) (done : Complete G) (part : Initial34.Partition G)
    (h : Reduction.highCount G = 35) (p : Exterior G) (pr : PureRows G)
    (slope : PlainBound G 1) (he : exc (J G) = 22) (hw : Selection.width G = 1378)
    (j : Fees) (x : V) :
    price j (Reduction.bareDegree G x) (highBare G x) *
      neighbours (Selection.bareNet G) (fun y =>
        weight (Reduction.bareDegree G y) (degree G y)) x ≤
    price j (Reduction.bareDegree G x) (highBare G x) *
      cut (Reduction.bareDegree G x) (highBare G x) := by
  by_cases cases : (Reduction.bareDegree G x = 11 ∧ highBare G x = 8) ∨
      (Reduction.bareDegree G x = 12 ∧ highBare G x = 8) ∨
      (Reduction.bareDegree G x = 12 ∧ highBare G x = 9)
  · have ten : 10 ≤ Reduction.bareDegree G x := by omega
    have hi : high G x := by unfold high; omega
    have deg := p.pure x ((part x).mpr hi)
    have br := Initial34.br part x
    rw [← Initial34.ht] at br
    have bound := slope x hi (by omega : 1 ≤ Selection.r G x)
    rw [he,hw,deg] at bound
    have cost := clip f done part p pr x ten
    have eq := contact part h x
    have nn : 0 ≤ neighbours (Selection.bareNet G)
        (fun y => deficit (Reduction.bareDegree G y) (degree G y)) x := by
      unfold neighbours
      rw [← total_zero]
      apply Exterior41.total_le
      intro y
      have := degree_le f.free f.cap y
      simp only [keep,deficit]
      split <;> omega
    apply Int.mul_le_mul_of_nonneg_left _ (by unfold price; omega)
    have mass : neighbours (Selection.bareNet G) (fun y =>
        weight (Reduction.bareDegree G y) (degree G y)) x =
        neighbours (Selection.bareNet G) (fun y => (degree G y:Int)+Reduction.bareDegree G y) x -
        neighbours (Selection.bareNet G)
          (fun y => deficit (Reduction.bareDegree G y) (degree G y)) x := by
      simp only [weight,neighbours,keep_sub,total_sub]
    rw [mass]
    rcases cases with ⟨b,t⟩|⟨b,t⟩|⟨b,t⟩
    · rw [b] at bound
      have := bound 47 41 382 334 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      simp [floor,cut,b,t] at cost ⊢
      omega
    · rw [b] at bound
      have := bound 50 40 388 314 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      simp [floor,cut,b,t] at cost ⊢
      omega
    rw [b] at bound
    have := bound 50 40 388 314 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    simp [floor,cut,b,t] at cost ⊢
    omega
  simp only [not_or] at cases
  simp [price,cases.1,cases.2.1,cases.2.2]

end Erdos151.Order67.Master.Spend35.Sloped.Busy.Rounded
