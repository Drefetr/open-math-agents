import order67_lean.master.Cut31Mass

namespace Erdos151.Order67.Master.Cut31
open Reduction Exterior41 Lower33 LowerPrices
open Spend34 (supports)
open private one side_mass from order67_lean.master.Slope34
variable {M : Int} {G : Host} {x : V}

private theorem every (_f : Facts G) (p : Data M G) {P : Set67}
    (bad : ¬ Colourable (inherited G P)) {v : V} (a : active G v) :
    WitnessCore.live G P v := by
  obtain ⟨Q,w,h⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  refine ⟨Q,w,h,?_⟩
  apply Classical.byContradiction
  intro no
  have := count_lt (S := support Q) (T := active G)
    (fun _ t => WitnessCore.support_sub_active w t) a no
  exact Nat.ne_of_lt this (p.span Q w)

private theorem width (f : Facts G) (deg : degree G x = Reduction.bareDegree G x) :
    residual G (highExterior G x) ≤ Selection.width G -
      2 * neighbours (Selection.bareNet G) (fun y => (degree G y:Int)+Reduction.bareDegree G y) x := by
  rw [pure_neighbours deg]
  have h := high_width G x
  obtain ⟨r,L,_⟩ := completedLinks f.free
  have z : degree (marked G) x = 0 := by have := degree_split G x; omega
  have link := high_link L x
  simp [highLink,z] at link
  omega

theorem slope (l : Lower) (f : Facts G) (p : Data M G)
    (x : V) (hx : high G x) (pure : degree G x = Reduction.bareDegree G x) (hit : 0 < Selection.r G x)
    (u v a b : Int) (uv : v ≤ u) (nv : 0 ≤ v)
    (ok : supports (66-degree G x) u a) (ok' : supports (66-degree G x) v b) :
    2*(31-(Selection.r G x:Int))*a + 2*((66-(degree G x:Int))-(31-(Selection.r G x:Int)))*b ≤
      v*(Selection.width G - 2*neighbours (Selection.bareNet G)
        (fun y => (degree G y:Int)+Reduction.bareDegree G y) x) +
      (u-v)*((806-M)+(Selection.r G x:Int) - 2*neighbours (Selection.bareNet G)
        (fun y => (Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then 0 else (degree G y:Int))) x) := by
  have off : ¬ active G x := fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hx
  let P := highExterior G x
  let C := stay G x
  have sub : ∀ y, C y → P y := fun _ h => h.2
  have good : Colourable (inherited G P) := by
    apply Classical.byContradiction
    intro no
    have survives (y : V) (h : active G y) := WitnessCore.live_subset (every f p no h)
    have miss : Selection.r G x = 0 :=
      count_empty fun y e => (survives y e.1).2.2 e.2.1
    omega
  obtain ⟨c,proper⟩ := good
  have paint := Trim.untrimmed proper
  have sz := high_exterior_size G x
  have sz' : count P = 66-degree G x := by unfold P; omega
  have zero (i : Bool) := one l (Trim.ok paint i).triangleFree
    (high_comparison f.cap (x := x) (fun _ a => a) (Trim.ok paint i)) sub sz' ok ok'
  have total := Int.add_le_add (zero true) (zero false)
  have shuffle (r s t w : Int) : r+s+(t+w) = r+t+(s+w) := by omega
  rw [shuffle (v * _) ((u-v)*_) (v * _) ((u-v)*_),
    ← Int.mul_add,← Int.mul_add,Trim.side_mass paint,side_mass paint sub] at total
  have nc : (count C : Int) = 31 - (Selection.r G x : Int) := by
    have := stay_size p off pure
    unfold C
    omega
  have nn : ((66 - degree G x : Nat) : Int) = 66 - (degree G x:Int) := by omega
  rw [nc,nn] at total
  have le := Int.add_le_add (Int.mul_le_mul_of_nonneg_left (width f pure) nv)
    (Int.mul_le_mul_of_nonneg_left (active_mass f p off pure) (Int.sub_nonneg_of_le uv))
  unfold residual at le
  have dbl (q : Int) : q+q = 2*q := by omega
  simp only [P,C,dbl] at total
  apply Int.le_trans _ le
  rw [Int.mul_assoc 2 _ a,Int.mul_assoc 2 _ b]
  omega

end Erdos151.Order67.Master.Cut31
