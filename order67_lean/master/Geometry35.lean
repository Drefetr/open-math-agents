import order67_lean.master.Slope34
import order67_lean.master.Mass35

/-! Every retained marked edge has both ends active. Thus a trimming
improves the two comparison bounds by the same number of incidences. -/
namespace Erdos151.Order67.Master.Spend35
open Reduction Exterior41 Lower33 LowerPrices
open private Erdos151.Order67.Master.Spend34.one from order67_lean.master.Slope34
variable {G F : Host} {x : V} {C P : Set67}

private theorem width (f : Facts G) (p : Exterior G) (off : ¬ active G x) :
    residual G (highExterior G x) ≤ Selection.width G -
      2 * neighbours (Selection.bareNet G) (fun y => (degree G y:Int)+Reduction.bareDegree G y) x := by
  have deg := p.pure x off
  rw [pure_neighbours deg]
  have h := high_width G x
  obtain ⟨r,L,_⟩ := completedLinks f.free
  have z : degree (marked G) x = 0 := by have := degree_split G x; omega
  have link := high_link L x
  simp [highLink,z] at link
  omega

private theorem retained_mass {D : Host} {c : Paint} (h : Trim.Valid G P D c)
    (sub : ∀ y, C y → P y) :
    mass (cut (Trim.side h true) P) C P + mass (cut (Trim.side h false) P) C P =
      mass (Trim.bare G) C P + mass (Trim.bare G) C P + mass D C P := by
  unfold mass into
  simp only [← indicator,take_out,← total_add]
  refine total_congr fun x => total_congr fun y => ?_
  have dis (e : D.adj x y) : ¬ Reduction.Bare G x y := fun t => t.2 (h.sub e).2
  by_cases a : C x
  · by_cases b : P y
    · by_cases e : D.adj x y
      · cases col : c x y <;>
          simp [cut,WitnessCore.restrict,Trim.side,Trim.bare,a,sub x a,b,e,dis e,col,keep]
      · have sides (i : Bool) : (cut (Trim.side h i) P).adj x y ↔ (Trim.bare G).adj x y :=
          ⟨fun t => t.1.resolve_right (fun q => e q.1),fun t => ⟨.inl t,sub x a,b⟩⟩
        rw [propext (sides true),propext (sides false)]
        simp [a,b,e,keep]
    · simp [b,keep]
  · simp [a,keep]

private theorem all_active (p : Exterior G) (x : V) (sub : Sub F (marked G)) :
    mass F (stay G x) (highExterior G x) = mass F (highExterior G x) (highExterior G x) := by
  apply total_congr
  intro y
  by_cases a : active G y
  · simp [stay,a]
  have z : into F (highExterior G x) y = 0 :=
    count_empty fun _ h => a (pure_no_mark p.pure (sub h.2))
  simp [keep,z]

theorem retained_root (l : Lower) (f : Facts G) (p : Exterior G)
    (hx : high G x) {D : Host} {c : Paint} {t : Int}
    (paint : Trim.Valid G (highExterior G x) D c)
    (paid : t ≤ 2*(mass (marked G) (highExterior G x) (highExterior G x) -
      mass D (highExterior G x) (highExterior G x))) :
    t + 2*(4*(ComparisonFloors.val Selection32.reduced12 (66-degree G x):Int) +
      2*neighbours (Selection.bareNet G) (fun y => (degree G y:Int)+Reduction.bareDegree G y) x) ≤
      2*Selection.width G := by
  have off : ¬ active G x := fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hx
  have sz : count (highExterior G x) = 66-degree G x := by
    have := high_exterior_size G x
    omega
  have side (i : Bool) := Selection32.validReduced12 l.nine l.ten (66-degree G x)
    _ (Trim.ok paint i).triangleFree _ (high_comparison f.cap (fun _ a => a) (Trim.ok paint i)) sz
  have a := side true
  have b := side false
  have m := Trim.side_mass paint
  have w := width f p off
  unfold residual at w
  omega

theorem retained_slope (l : Lower) (f : Facts G) (done : Complete G) (p : Exterior G)
    (hx : high G x) {D : Host} {c : Paint} {t : Int}
    (paint : Trim.Valid G (highExterior G x) D c)
    (paid : t ≤ 2*(mass (marked G) (highExterior G x) (highExterior G x) -
      mass D (highExterior G x) (highExterior G x)))
    (u v a b : Int) (uv : v ≤ u) (nv : 0 ≤ v)
    (ok : supports (66-degree G x) u a) (ok' : supports (66-degree G x) v b) :
    u*t + 2*(2*(32-(Selection.r G x:Int))*a + 2*((66-(degree G x:Int))-(32-(Selection.r G x:Int)))*b) ≤
      2*(v*(Selection.width G - 2*neighbours (Selection.bareNet G)
        (fun y => (degree G y:Int)+Reduction.bareDegree G y) x) +
      (u-v)*(576-exc (J G) - 2*neighbours (Selection.bareNet G)
        (fun y => (Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then 0 else (degree G y:Int))) x)) := by
  have off : ¬ active G x := fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hx
  let P := highExterior G x
  let C := stay G x
  have sub : ∀ y, C y → P y := fun _ h => h.2
  have sz := high_exterior_size G x
  have sz' : count P = 66-degree G x := by unfold P; omega
  have zero (i : Bool) := Erdos151.Order67.Master.Spend34.one l (Trim.ok paint i).triangleFree
    (high_comparison f.cap (x := x) (fun _ a => a) (Trim.ok paint i)) sub sz' ok ok'
  have total := Int.add_le_add (zero true) (zero false)
  have shuffle (r s t w : Int) : r+s+(t+w) = r+t+(s+w) := by omega
  rw [shuffle (v * _) ((u-v)*_) (v * _) ((u-v)*_),
    ← Int.mul_add,← Int.mul_add,Trim.side_mass paint,retained_mass paint sub] at total
  have nc : (count C : Int) = 32 - (Selection.r G x : Int) := by
    have := stay_size p off
    unfold C
    omega
  have nn : ((66 - degree G x : Nat) : Int) = 66 - (degree G x:Int) := by omega
  rw [nc,nn] at total
  have le := Int.add_le_add (Int.mul_le_mul_of_nonneg_left (width f p off) nv)
    (Int.mul_le_mul_of_nonneg_left (active_mass f done p off) (Int.sub_nonneg_of_le uv))
  unfold residual at le
  have dbl (q : Int) : q+q = 2*q := by omega
  simp only [C,dbl] at total
  rw [all_active p x paint.sub] at total
  rw [all_active p x (F := marked G) (fun _ _ e => e)] at le
  have gain := Int.mul_le_mul_of_nonneg_left paid (Int.le_trans nv uv)
  rw [Int.mul_assoc 2 _ a,Int.mul_assoc 2 _ b]
  simp only [Int.mul_add,Int.mul_sub,Int.sub_mul,← Int.mul_assoc _ 2,Int.mul_comm _ 2] at total gain le ⊢
  simp only [Int.mul_assoc 2] at gain
  omega

end Erdos151.Order67.Master.Spend35
