import order67_lean.master.WideMass38

/-! Apply each comparison slope separately, before combining the
singleton options. All five normalizations use integer division. -/
namespace Erdos151.Order67.Master.Spend38.Sloped.Wide
open Reduction Exterior41 LowerPrices Conflict37 Lower33
open scoped Classical
variable {G : Host} {x : V} {w e : Int}

private theorem floor11 (p : Nat) (h : 1 ≤ p) : feeAt 1 1 11 p = 900 := by
  unfold feeAt
  rw [if_pos h]
  decide +kernel

private theorem floor12 (p : Nat) (h : 1 ≤ p) : feeAt 1 1 12 p = 852 := by
  unfold feeAt
  rw [if_pos h]
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem wideG (f : Facts G) (p : Exterior G) (a : Initial34.Partition G)
    (root : RootAt G 1 1) (slope : PlainBound G 1)
    (low : e ≤ exc (J G)) (ub : Selection.width G ≤ w)
    (d : Reduction.bareDegree G x = 11 ∨ Reduction.bareDegree G x = 12)
    (ne : highBare G x ≠ Reduction.bareDegree G x) :
    cutG (supportSize G) (Reduction.bareDegree G x) (highBare G x)
      (noContact G x) (count (singles G x)-j G x) (j G x) e w ≤
      neighbours (Selection.bareNet G) (credit G) x := by
  have hx : high G x := by unfold high; omega
  have pure := Spend38.high_pure p a x hx
  have hi := highBare_le G x
  have inc : 1 ≤ Selection.r G x := by rw [r_eq a x]; omega
  have rr : (Selection.r G x:Int) = (Reduction.bareDegree G x:Int) - highBare G x := by
    rw [r_eq a x]; omega
  have base := root x hx
  have cmp := slope x hx inc
  change feeAt 1 1 (degree G x) (Selection.r G x) +
    2*neighbours (Selection.bareNet G) (weight G) x ≤ Selection.width G at base
  change ∀ u v l m : Int, v ≤ u → 0 ≤ v →
      supports (66-degree G x) u l → supports (66-degree G x) v m →
      2*((supportSize G:Int)-(Selection.r G x:Int))*l +
        2*((66-(degree G x:Int))-((supportSize G:Int)-(Selection.r G x:Int)))*m ≤
      v*(Selection.width G - 2*neighbours (Selection.bareNet G) (weight G) x) +
        (u-v)*(18*(supportSize G:Int)-exc (J G) - 2*neighbours (Selection.bareNet G) (inner G) x)
    at cmp
  rw [pure] at base
  rw [pure,rr] at cmp
  have bv := projected_V p a hx low
  have sl := slack_pos f x
  have eq := cost_mass G x
  simp only [cutG,if_neg ne,projection]
  rcases d with d|d
  · rw [d,floor11 _ inc] at base
    rw [d] at cmp
    have c1 := cmp 47 41 382 334 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have c2 := cmp 47 37 382 298 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    rw [if_pos d]
    omega
  rw [d,floor12 _ inc] at base
  rw [d] at cmp
  have c1 := cmp 44 40 346 314 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have c2 := cmp 50 40 388 314 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have c3 := cmp 50 38 388 296 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  rw [if_neg (show Reduction.bareDegree G x ≠ 11 by omega)]
  omega

end Erdos151.Order67.Master.Spend38.Sloped.Wide
