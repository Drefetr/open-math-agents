import order67_lean.master.Cut31Slope
import order67_lean.master.Cut31GainMass
import order67_lean.master.Cut31Trim

/-! If a mixed spoke disappears, the surviving star releases another
spoke. The two units saved in width pay for at most five lost incidences
at the permitted pair of slopes. -/
namespace Erdos151.Order67.Master.Cut31
open Reduction Exterior41 Lower33 LowerPrices
open Spend34 (supports)
open private one from order67_lean.master.Slope34
open private every width from order67_lean.master.Cut31Slope
open private spoke from order67_lean.master.Cut31Mass
variable {G : Host} {M : Int} {x q : V}

private theorem gain_side {C P : Set67} {D : Host} {c : Paint} (h : Trim.Valid G P D c)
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

private theorem restore (f : Facts G) (stop : NoSigning G)
    (pure : degree G x = Reduction.bareDegree G x)
    (mq : degree (marked G) q = 5) {c : Paint} (good : Good (inherited G (highExterior G x)) c)
    {u v : Int} (uv : v ≤ u) (nv : 0 ≤ v) (rate : 5*(u-v) ≤ 2*v) :
    ∃ D, Trim.Valid G (highExterior G x) D c ∧
      (u-v)*(hits G x q:Int) ≤ v*(mass (marked G) (highExterior G x) (highExterior G x) -
        mass D (highExterior G x) (highExterior G x)) := by
  by_cases lost : ∃ y, G.adj x y ∧ (marked G).adj q y
  · obtain ⟨w,hw,sp⟩ := lost
    obtain ⟨z,zq,zw⟩ := sp.2
    have qx : highExterior G x q :=
      ⟨trivial,fun h => (spoke pure hw).2 (h ▸ sp.2),
        fun g => (spoke pure hw).2 ⟨q,G.symm g,sp.1⟩⟩
    have zx : highExterior G x z :=
      ⟨trivial,fun h => (spoke pure hw).2 ⟨q,h ▸ G.symm zq,sp.1⟩,
        fun g => (spoke pure hw).2 ⟨z,G.symm g,zw⟩⟩
    have hy : (inherited G (highExterior G x)).adj q z :=
      ⟨⟨G.symm zq,w,G.symm sp.1,G.symm zw⟩,qx,zx⟩
    obtain ⟨D,paint,paid⟩ := trim_spoke f.free stop mq sp (fun h => h.2.2 hw) hy good
    refine ⟨D,paint,?_⟩
    have lo : hits G x q ≤ degree (marked G) q := count_mono (fun _ h => h.2)
    have := Int.mul_le_mul_of_nonneg_left (show (hits G x q:Int) ≤ 5 by omega)
      (Int.sub_nonneg_of_le uv)
    have := Int.mul_le_mul_of_nonneg_left
      (show (2:Int) ≤ mass (marked G) (highExterior G x) (highExterior G x) -
        mass D (highExterior G x) (highExterior G x) by omega) nv
    omega
  have empty : hits G x q = 0 := count_empty (fun y h => lost ⟨y,h⟩)
  exact ⟨marked G,Trim.untrimmed good,by simp [empty]⟩

theorem gain_slope (l : Lower) (f : Facts G) (p : Data M G) (stop : NoSigning G) (five : crossing G = 5)
    (x : V) (hx : high G x) (pure : degree G x = Reduction.bareDegree G x) (hit : 0 < Selection.r G x)
    (u v a b : Int) (uv : v ≤ u) (nv : 0 ≤ v) (rate : 5*(u-v) ≤ 2*v)
    (ok : supports (66-degree G x) u a) (ok' : supports (66-degree G x) v b) :
    2*(31-(Selection.r G x:Int))*a + 2*((66-(degree G x:Int))-(31-(Selection.r G x:Int)))*b ≤
      v*(Selection.width G - 2*neighbours (Selection.bareNet G)
        (fun y => (degree G y:Int)+Reduction.bareDegree G y) x) +
      (u-v)*((806-M) - neighbours (Selection.bareNet G)
        (fun y => 2*(Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then (degree G y:Int)-Reduction.bareDegree G y else 2*(degree G y:Int))) x) := by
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
  obtain ⟨q,_,mq,unique⟩ := mixed34 f.free stop five
  obtain ⟨D,paint,paid⟩ := restore f stop pure mq proper uv nv rate
  have sz := high_exterior_size G x
  have sz' : count P = 66-degree G x := by unfold P; omega
  have zero (i : Bool) := one l (Trim.ok paint i).triangleFree
    (high_comparison f.cap (x := x) (fun _ a => a) (Trim.ok paint i)) sub sz' ok ok'
  have total := Int.add_le_add (zero true) (zero false)
  have shuffle (r s t w : Int) : r+s+(t+w) = r+t+(s+w) := by omega
  rw [shuffle (v * _) ((u-v)*_) (v * _) ((u-v)*_),
    ← Int.mul_add,← Int.mul_add,Trim.side_mass paint,gain_side paint sub] at total
  have nc : (count C : Int) = 31 - (Selection.r G x : Int) := by
    have := stay_size p off pure
    unfold C
    omega
  have nn : ((66 - degree G x : Nat) : Int) = 66 - (degree G x:Int) := by omega
  rw [nc,nn] at total
  have subD : mass D C P ≤ mass (marked G) C P := by
    apply Exterior41.total_le
    intro y
    by_cases a : C y
    · simp only [keep,if_pos a]
      exact Int.ofNat_le.mpr (count_mono fun _ h => ⟨h.1,paint.sub h.2⟩)
    simp [keep,a]
  have le := Int.mul_le_mul_of_nonneg_left (width f pure) nv
  have activeBound := active_gain f p stop five unique off pure
  have le' := Int.mul_le_mul_of_nonneg_left activeBound (Int.sub_nonneg_of_le uv)
  have le'' := Int.mul_le_mul_of_nonneg_left subD (Int.sub_nonneg_of_le uv)
  unfold residual at le
  have dbl (j : Int) : j+j = 2*j := by omega
  simp only [P,C,dbl,Int.mul_add,Int.mul_sub,← Int.mul_assoc] at total le le' le'' paid ⊢
  omega

end Erdos151.Order67.Master.Cut31
