import order67_lean.master.H37LowRoot
import order67_lean.master.H37LowGeometry

namespace Erdos151.Order67.Master.H37Low
open Reduction Exterior41 LowerPrices Lower33
open Small35 (low debit stay)
open Spend34 (supports)
open private one side_mass from order67_lean.master.Slope34
variable {G : Host} {x : V} {z : Int} {top : Nat}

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

theorem slope (l : Lower) (f : Facts G) (p : Data G z top) (A : Local) (fl : WitnessCore.OrderFloor G 28) (early : top ≤ 24)
    (x : V) (hx : high G x) (pure : degree G x = Reduction.bareDegree G x) (hit : 2 ≤ low G x)
    (u v a b : Int) (uv : v ≤ u) (nv : 0 ≤ v)
    (ok : supports (66-degree G x) u a) (ok' : supports (66-degree G x) v b) :
    2*(30-(low G x:Int))*a + 2*((66-(degree G x:Int))-(30-(low G x:Int)))*b ≤
      v*(Selection.width G - 2*neighbours (Selection.bareNet G)
        (fun y => (degree G y:Int)+Reduction.bareDegree G y) x) +
      (u-v)*(510 - 2*neighbours (Selection.bareNet G)
        (fun y => (low G y:Int) + (if 6 ≤ Reduction.bareDegree G y then 0 else (degree G y:Int))) x) := by
  let P := highExterior G x
  let C := stay G x
  have sub : ∀ y, C y → P y := fun _ h => h.2
  have good := admissible f A fl p.hi p.size (by have := p.level; omega) hit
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
  have nc : (count C : Int) = 30 - (low G x : Int) := by
    have := stay_size p.hi p.pure hx
    unfold C
    omega
  have nn : ((66 - degree G x : Nat) : Int) = 66 - (degree G x:Int) := by omega
  rw [nc,nn] at total
  have le := Int.add_le_add (Int.mul_le_mul_of_nonneg_left (width f pure) nv)
    (Int.mul_le_mul_of_nonneg_left (low_mass p.pure hx p.light) (Int.sub_nonneg_of_le uv))
  unfold residual debit at le
  have dbl (q : Int) : q+q = 2*q := by omega
  simp only [C,dbl] at total
  apply Int.le_trans _ le
  rw [Int.mul_assoc 2 _ a,Int.mul_assoc 2 _ b]
  omega

end Erdos151.Order67.Master.H37Low
