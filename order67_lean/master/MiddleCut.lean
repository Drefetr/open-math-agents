import order67_lean.master.ForceGrid
import order67_lean.master.Prices30E18
import order67_lean.master.Prices30E26
import order67_lean.master.Prices30E34

/-! Since the live price is nonnegative, the minimum support order
suffices at every even excess and debt in the three slices. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices

def priceGrid (c : Book) (start : Int) (num : Nat) (F : CostTable := loss30) : Bool :=
  decide (0 ≤ c.live) &&
    (List.range num).all fun i =>
      let e := start + 2*(i : Int)
      (List.range (186-e).toNat).all fun j =>
        let d := e + (j : Int)
        decide (scale * (3 * F e d) - (c.live*27 + c.e*e + c.debt*d) + c.one ≤ c.f.cut)

theorem priceGrid_sound {G : Host} {c : Book} {start : Int} {num : Nat} {F : CostTable}
    (check : priceGrid c start num F = true) (floor : 27 ≤ supportSize G)
    (lo : start ≤ exc (J G)) (hi : exc (J G) < start + 2 * (num : Int))
    (even : (exc (J G) - start) % 2 = 0)
    (bottom : exc (J G) ≤ debt G) (top : debt G ≤ 185) :
    WeightedCut c G (F (exc (J G)) (debt G)) := by
  simp only [priceGrid,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at check
  have test := check.2 ((exc (J G) - start) / 2).toNat (by omega)
  rw [show start + 2 * (((exc (J G) - start) / 2).toNat : Int) = exc (J G) by omega] at test
  have cut := test (debt G - exc (J G)).toNat (by omega)
  rw [show exc (J G) + ((debt G - exc (J G)).toNat : Int) = debt G by omega] at cut
  have := Int.mul_le_mul_of_nonneg_left (show (27 : Int) ≤ supportSize G by omega) check.1
  unfold WeightedCut livePrice
  omega

set_option maxRecDepth 4096
set_option maxHeartbeats 10000000
theorem grid18 : priceGrid p30_e18 18 4 = true := by decide +kernel
theorem grid26 : priceGrid p30_e26 26 4 = true := by decide +kernel
theorem grid34 : priceGrid p30_e34 34 28 = true := by decide +kernel

end Erdos151.Order67.Master
