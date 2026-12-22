import order67_lean.master.AcrossCheck
import order67_lean.master.MiddleCut

/-! The cut bill separates into an order term and an excess/debt term.
The order charge is quadratic, so check every integer order separately. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices

def acrossGrid (c : Book) (a : AcrossRates) (m start : Int) (num : Nat) (F : CostTable := loss30) : Bool :=
  ((List.range (41-c.H)).all fun i =>
    let t : Int := 27+i
    decide (m ≤ c.live*t + 4 * (a.ai2 : Int) * t * (67 - (c.H : Int) - t))) &&
  (List.range num).all fun i =>
    let e := start + 2*(i : Int)
    (List.range (186-e).toNat).all fun j =>
      let d := e + (j : Int)
      decide (scale * (3 * F e d) - (m + c.e*e + c.debt*d) + c.one - a.xa*e ≤ c.f.cut)

theorem acrossGrid_sound {G : Host} {c : Book} {a : AcrossRates} {m start : Int} {num : Nat} {F : CostTable}
    (check : acrossGrid c a m start num F = true) (floor : 27 ≤ supportSize G)
    (size : supportSize G + c.H ≤ 67)
    (lo : start ≤ exc (J G)) (hi : exc (J G) < start + 2 * (num : Int))
    (even : (exc (J G) - start) % 2 = 0)
    (bottom : exc (J G) ≤ debt G) (top : debt G ≤ 185) :
    scale * (3 * F (exc (J G)) (debt G)) - livePrice c G + c.one -
      acrossCost a c.H (supportSize G) (exc (J G)) ≤ c.f.cut := by
  simp only [acrossGrid,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at check
  have ord := check.1 (supportSize G - 27) (by omega)
  rw [show 27 + ((supportSize G - 27 : Nat) : Int) = supportSize G by omega] at ord
  have test := check.2 ((exc (J G) - start) / 2).toNat (by omega)
  rw [show start + 2 * (((exc (J G) - start) / 2).toNat : Int) = exc (J G) by omega] at test
  have cut := test (debt G - exc (J G)).toNat (by omega)
  rw [show exc (J G) + ((debt G - exc (J G)).toNat : Int) = debt G by omega] at cut
  unfold livePrice acrossCost
  omega

end Erdos151.Order67.Master
