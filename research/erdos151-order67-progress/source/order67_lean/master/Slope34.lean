import order67_lean.master.SlopeMass34
import order67_lean.master.SlopeBill34

/-! A second closed deletion in each of the two comparisons.
The slopes distinguish active survivors from the other positions. -/
namespace Erdos151.Order67.Master.Spend34
open Reduction Exterior41 Lower33 LowerPrices
open private reduced11 validReduced11 from order67_lean.selection32.ReducedFloors
variable {G F : Host} {x : V} {C P : Set67}

private theorem one (l : Lower) (tf : ComparisonFloors.TF F)
    (cap : Weighted27.Ramsey.Bound F P 12) (sub : ∀ y, C y → P y) {n : Nat} (sz : count P = n)
    {u v a b : Int} (ok : supports n u a) (ok' : supports n v b) :
    (count C:Int)*a + ((n:Int)-count C)*b ≤ v*mass F P P + (u-v)*mass F C P := by
  have sum := ComparisonFloors.summed (validReduced11 l.nine l.ten) tf cap sz
  have hl : Exterior41.total (fun y => keep (C y) (a-b) + keep (P y) b) ≤
      Exterior41.total (fun y => keep (P y) (ComparisonFloors.charge reduced11 n (into F P y)) +
        v*keep (P y) (into F P y:Int) + (u-v)*keep (C y) (into F P y:Int)) := by
    apply Exterior41.total_le
    intro y
    have d := Weighted27.Ramsey.deg_upper tf cap y
    by_cases t : C y
    · have h := of_decide_eq_true (List.all_eq_true.mp ok (into F P y)
        (List.mem_range.mpr (by omega)))
      simp only [keep,if_pos t,if_pos (sub y t),Int.sub_mul]
      omega
    by_cases p : P y
    · have h := of_decide_eq_true (List.all_eq_true.mp ok' (into F P y)
        (List.mem_range.mpr (by omega)))
      simp only [keep,if_pos p,if_neg t,Int.mul_zero]
      omega
    simp [keep,p,t]
  simp only [total_add,total_mul,total_keep,sz,Int.mul_sub] at hl
  unfold mass
  rw [Int.sub_mul (n:Int)]
  omega

private theorem side_mass {c : Paint} (h : Trim.Valid G P (marked G) c)
    (sub : ∀ y, C y → P y) :
    mass (cut (Trim.side h true) P) C P + mass (cut (Trim.side h false) P) C P =
      mass (Trim.bare G) C P + mass (Trim.bare G) C P + mass (marked G) C P := by
  unfold mass into
  simp only [← indicator,take_out,← total_add]
  refine total_congr fun x => total_congr fun y => ?_
  have dis (e : (marked G).adj x y) : ¬ Reduction.Bare G x y := fun t => t.2 e.2
  by_cases a : C x
  · by_cases b : P y
    · by_cases e : (marked G).adj x y
      · cases col : c x y <;>
          simp [cut,WitnessCore.restrict,Trim.side,Trim.bare,a,sub x a,b,e,dis e,col,keep]
      · have sides (i : Bool) : (cut (Trim.side h i) P).adj x y ↔ (Trim.bare G).adj x y :=
          ⟨fun t => t.1.resolve_right (fun q => e q.1),fun t => ⟨.inl t,sub x a,b⟩⟩
        rw [propext (sides true),propext (sides false)]
        simp [a,b,e,keep]
    · simp [b,keep]
  · simp [a,keep]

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

theorem slope (l : Lower) (f : Facts G) (done : Complete G) (p : Exterior G) (hi : exc (J G) ≤ 22)
    (x : V) (hx : high G x) (hit : 0 < Selection.r G x)
    (u v a b : Int) (uv : v ≤ u) (nv : 0 ≤ v)
    (ok : supports (66-degree G x) u a) (ok' : supports (66-degree G x) v b) :
    2*(33-(Selection.r G x:Int))*a + 2*((66-(degree G x:Int))-(33-(Selection.r G x:Int)))*b ≤
      v*(Selection.width G - 2*neighbours (Selection.bareNet G)
        (fun y => (degree G y:Int)+Reduction.bareDegree G y) x) +
      (u-v)*(594-exc (J G) - 2*neighbours (Selection.bareNet G)
        (fun y => (Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then 0 else (degree G y:Int))) x) := by
  have off : ¬ active G x := fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hx
  let P := highExterior G x
  let C := stay G x
  have sub : ∀ y, C y → P y := fun _ h => h.2
  have good : Colourable (inherited G P) := by
    apply Classical.byContradiction
    intro no
    have survives (y : V) (h : active G y) := WitnessCore.live_subset (Initial34.all_live f hi no h)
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
  have nc : (count C : Int) = 33 - (Selection.r G x : Int) := by
    have := stay_size p off
    unfold C
    omega
  have nn : ((66 - degree G x : Nat) : Int) = 66 - (degree G x:Int) := by omega
  rw [nc,nn] at total
  have le := Int.add_le_add (Int.mul_le_mul_of_nonneg_left (width f p off) nv)
    (Int.mul_le_mul_of_nonneg_left (active_mass f done p off) (Int.sub_nonneg_of_le uv))
  unfold residual at le
  have dbl (q : Int) : q+q = 2*q := by omega
  simp only [P,C,dbl] at total
  apply Int.le_trans _ le
  rw [Int.mul_assoc 2 _ a,Int.mul_assoc 2 _ b]
  omega

end Erdos151.Order67.Master.Spend34
