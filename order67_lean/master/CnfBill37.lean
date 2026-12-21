import order67_lean.master.CnfPoint37
import order67_lean.master.ExcessDouble37
import order67_lean.master.ConflictTwelve37
import order67_lean.master.Groups11

/-! Both group arguments bound the same ordered pair count. -/
namespace Erdos151.Order67.Master.Conflict37
open Reduction Exterior41 LowerPrices
open scoped Classical
variable {G : Host}

private theorem eleven_count (z r s : Nat) (lim : z ≤ 8) :
    2*((r+s+z*(z-1)/2-z*z/3:Nat):Int) ≤
      2*(r:Int) + 2*(s:Int) + (z:Int)*((z:Int)-1) - 2*((z:Int)*z/3) := by
  have table : ∀ i : Fin 9,
      i.val*i.val/3 ≤ i.val*(i.val-1)/2 ∧
      2*(((i.val*(i.val-1)/2:Nat):Int)-((i.val*i.val/3:Nat):Int)) =
        (i.val:Int)*((i.val:Int)-1) - 2*((i.val:Int)*i.val/3) := by decide +kernel
  have a := table ⟨z,by omega⟩
  dsimp only at a
  omega

private theorem twelve_count (z k r : Nat) (le : k ≤ r) :
    2*(((z+k)*(z+k-1)/2:Nat):Int) ≤ ((z:Int)+r)*((z:Int)+r-1) := by
  have a : (z+k)*(z+k-1) ≤ (z+r)*(z+r-1) := Nat.mul_le_mul (by omega) (by omega)
  by_cases e : z+r = 0
  · rw [show z = 0 by omega,show r = 0 by omega,show k = 0 by omega]
    decide
  have h : (((z+r)*(z+r-1):Nat):Int) = ((z:Int)+r)*((z:Int)+r-1) := by
    rw [Int.natCast_mul,Int.natCast_sub (by omega),Int.natCast_add]
    rfl
  omega

theorem demand_bound (f : Facts G) (p : Spend37.Exterior G) (done : Complete G)
    (a : Initial34.Partition G) (pr : PureRows G) : DemandBound G := by
  intro x d
  have hi : high G x := by unfold high; omega
  have pure := high_pure p a x hi
  let k := kc (Reduction.bareDegree G x) (highBare G x) (count (singles G x)-j G x) (j G x)
  let m := mc (Reduction.bareDegree G x) (highBare G x) (count (singles G x)-j G x) (j G x)
  rcases d with d|d
  · have cost := cnf11 f pure d (zero_low done pure (high_pure p a)) (k := k) (m := m)
      (Nat.le_refl _) (Nat.le_refl _)
    have z := (pr x pure (by omega)).zero11 d
    apply Int.le_trans _ cost
    simp only [demand,if_pos d]
    exact eleven_count _ _ _ z
  have cost := twelve f.cap done pure (high_pure p a) d
  have n : k ≤ count (doubles G x) := excessDouble12 pure d f.cap
  apply Int.le_trans _ cost
  simp only [demand,if_neg (show Reduction.bareDegree G x ≠ 11 by omega)]
  exact twelve_count _ _ _ n

end Erdos151.Order67.Master.Conflict37
