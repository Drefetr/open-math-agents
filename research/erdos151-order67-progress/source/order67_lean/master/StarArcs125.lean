import order67_lean.master.Fee125

/-! Distribute the triangle price onto the directed incidences. The
unused contribution at a neighbour of degree at least ten is nonnegative. -/
namespace Erdos151.Order67.Master.Price125
open Reduction Exterior41 PathRank
open scoped Classical

noncomputable def arc (d s l n h p r : Nat) : Int :=
  keep (s = 8) (eight d) + keep (s = 9) (nine d) +
  keep (s = 10) (-bill d 10 0 0 0) + keep (s = 11) (-bill d 11 0 0 0) +
  keep (s = 12) (-bill d 12 0 0 0) +
  v d * (h:Int) + (-tri)*keep (10 ≤ s) (r:Int) +
  w d * keep (s = 8) (n:Int) + (-w d) * keep (s = 9) (l:Int) +
  (if d = 10 then 501 else 0) * keep (s = 8) (lf l p) +
  bump d * keep (s = 8) (lf l h) +
  (if d = 10 then 1276 else 0) * keep (s = 9) (n:Int)

set_option maxHeartbeats 2000000 in
theorem arc_bound {d s l n h : Nat} (lo : 10 ≤ d) (hi : d ≤ 12)
    (lower : 8 ≤ s) (upper : s ≤ 12) :
    (-1)*bill d s l n h + (-tri)*(((l+(n+h):Nat)):Int) ≤ arc d s l n h (n+h) (l+(n+h)) := by
  rcases (show d=10 ∨ d=11 ∨ d=12 by omega) with rfl|rfl|rfl <;>
    rcases (show s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    simp [arc,bill,forward,keep,tri,w,v,eight,nine,bump] <;> omega

end Erdos151.Order67.Master.Price125
