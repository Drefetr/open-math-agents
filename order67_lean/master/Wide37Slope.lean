import order67_lean.master.Wide37Mass

/-! Root estimates on the marked support, including every mixed
high. A pure root meeting more than the number of inactive lows
admits a direct comparison. -/
namespace Erdos151.Order67.Master.Wide37
open Reduction Exterior41 LowerPrices Lower33
open Small35 (low weight)
open Spend34 (supports)
open private one side_mass from order67_lean.master.Slope34
variable {G : Host} {x : V} {ia m : Nat} {z : Int}

theorem admissible (f : Facts G) (d : Data G ia m z) (hit : ia < low G x) :
    Colourable (inherited G (highExterior G x)) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨Q,w,h⟩ := WitnessCore.noncolourable_inherited_iff.mp no
  have miss : Selection.r G x = 0 := by
    apply count_empty
    intro i u
    have out : ¬ support Q i := fun t => (h i t).2.2 u.2.1
    have lt : order Q < supportSize G :=
      count_lt (fun _ t => WitnessCore.support_sub_active w t) u.1 out
    exact Nat.ne_of_lt lt (d.span Q w)
  have := d.inactive
  have := Across.bare_inactive f.free f.cap x
  have q : into (Selection.bareNet G) (Selection.inactive G) x ≤ count (Selection.inactive G) :=
    count_mono fun _ u => u.1
  unfold low at hit
  omega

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


theorem slope (l : Lower) (f : Facts G) (done : Complete G) (p : Data G ia m z)
    (x : V) (pure : degree G x = Reduction.bareDegree G x) (good : Colourable (inherited G (highExterior G x)))
    (u v a b : Int) (uv : v ≤ u) (nv : 0 ≤ v)
    (ok : supports (66-degree G x) u a) (ok' : supports (66-degree G x) v b) :
    2*(30+(m:Int)-(low G x:Int))*a +
      2*((66-(degree G x:Int))-(30+(m:Int)-(low G x:Int)))*b ≤
      v*(Selection.width G - 2*neighbours (Selection.bareNet G)
        (fun y => (degree G y:Int)+Reduction.bareDegree G y) x) +
      (u-v)*(540-z+21*(m:Int) - 2*neighbours (Selection.bareNet G) (debit G) x) +
      (hits G x:Int) * (2*(a-b)) := by
  let P := highExterior G x
  let C := stay G x
  have sub : ∀ y, C y → P y := fun _ h => h.2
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

  have nc : (count C : Int) = 30 + (m:Int) - (low G x:Int) - hits G x := by
    have := stay_size f done p pure
    unfold C
    omega
  have nn : ((66 - degree G x : Nat) : Int) = 66 - (degree G x:Int) := by omega
  rw [nc,nn] at total
  have le := Int.add_le_add (Int.mul_le_mul_of_nonneg_left (width f pure) nv)
    (Int.mul_le_mul_of_nonneg_left (core_mass f done p pure) (Int.sub_nonneg_of_le uv))
  unfold residual at le
  have dbl (q : Int) : q+q = 2*q := by omega
  simp only [C,dbl] at total
  have bound := Int.le_trans total le
  simp only [Int.sub_mul,Int.add_mul,Int.mul_sub,Int.mul_add,← Int.mul_assoc,
    Int.mul_comm (hits G x:Int) 2] at bound ⊢
  omega

end Erdos151.Order67.Master.Wide37
