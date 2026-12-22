import order67_lean.master.Wide37Slope
import order67_lean.master.Wide38Mass

/-! Root estimates on the marked support, including every mixed
high. A pure root meeting more than the number of inactive lows
admits a direct comparison. -/
namespace Erdos151.Order67.Master.Wide38
open Reduction Exterior41 LowerPrices Lower33
open Small35 (low weight)
open Spend34 (supports)
open private one side_mass from order67_lean.master.Slope34
variable {G : Host} {x : V} {ia m : Nat} {z : Int}

open Wide37 (stay hits debit)
open private Wide37.width from order67_lean.master.Wide37Slope

theorem slope (l : Lower) (f : Facts G) (done : Complete G) (p : Data G m z)
    (x : V) (pure : degree G x = Reduction.bareDegree G x) (good : Colourable (inherited G (highExterior G x)))
    (u v a b : Int) (uv : v ≤ u) (nv : 0 ≤ v)
    (ok : supports (66-degree G x) u a) (ok' : supports (66-degree G x) v b) :
    2*(29+(m:Int)-(low G x:Int))*a +
      2*((66-(degree G x:Int))-(29+(m:Int)-(low G x:Int)))*b ≤
      v*(Selection.width G - 2*neighbours (Selection.bareNet G)
        (fun y => (degree G y:Int)+Reduction.bareDegree G y) x) +
      (u-v)*(522-z+21*(m:Int) - 2*neighbours (Selection.bareNet G) (debit G) x) +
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

  have nc : (count C : Int) = 29 + (m:Int) - (low G x:Int) - hits G x := by
    have := stay_size f done p pure
    unfold C
    omega
  have nn : ((66 - degree G x : Nat) : Int) = 66 - (degree G x:Int) := by omega
  rw [nc,nn] at total
  have le := Int.add_le_add (Int.mul_le_mul_of_nonneg_left (Wide37.width f pure) nv)
    (Int.mul_le_mul_of_nonneg_left (core_mass f done p pure) (Int.sub_nonneg_of_le uv))
  unfold residual at le
  have dbl (q : Int) : q+q = 2*q := by omega
  simp only [C,dbl] at total
  have bound := Int.le_trans total le
  simp only [Int.sub_mul,Int.add_mul,Int.mul_sub,Int.mul_add,← Int.mul_assoc,
    Int.mul_comm (hits G x:Int) 2] at bound ⊢
  omega

end Erdos151.Order67.Master.Wide38
