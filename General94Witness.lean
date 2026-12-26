import GeneralCap15Witness

/-!
# Exterior and density at order 94

The exterior argument uses the same 72 exterior vertices as at
order 95. The remaining boundary has order 23. Pressure and
parity give excess at least twelve at this order.
-/
namespace Erdos151.Witness16

open Order67 Order67.Reduction Order67.Exterior41 Order67.PathRank
open Order67.LowerDensity Order67.Lower33

theorem excess_twelve {Q : Host} (k : K4Free Q) (m : Minimal Q) (lo : 23 ≤ order Q) :
    12 ≤ exc Q := by
  by_contra! low
  have even : exc Q = 2 * edges Q - 8 * (order Q : Int) := by
    unfold exc
    rw [twice_edges]
  have loc := slack_local k m (by omega)
  have pos := fun v => (loc v).1
  have cost := nonnegTotal pos
  have budget := slackBound m
  omega

end Erdos151.Witness16

namespace Erdos151.GeneralLower

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

variable {n : ℕ} {G Q : SimpleGraph (Fin n)}

theorem minimal_excess_twelve (h4 : Q.CliqueFree 4) (m : Minimal Q) (lo : 23 ≤ order Q) :
    12 ≤ exc Q := by
  by_contra! small
  have room := Relabel.room h4 m (by omega)
  obtain ⟨R,⟨l⟩⟩ := Relabel.exists_copy (t := 67) Q (by omega) (by omega)
  have size : 23 ≤ Order67.Exterior41.order (toOrderGraph R) := by
    rw [← GeneralLocal.order_eq_exterior_order_67,← l.order_eq]
    exact lo
  have high := Witness16.excess_twelve (l.free h4) (minimal_iff_orderMinimal.mp (l.minimal m)) size
  rw [← GeneralLocal.exc_eq_lower33_exc_67,← l.exc_eq] at high
  omega

theorem order_floor_cap15_94 (lo : 94 ≤ n) (k : G.CliqueFree 4)
    (cap : graphCap G 15) : OrderFloor G 23 := by
  intro Q w
  by_contra! small
  have sub : Q ≤ G := fun _ _ e => (w.1 e).1
  have free := k.anti sub
  have lim := Order27.limits_of_exterior_seven k cap sub
    (fun _ hx => Order27.minimum free w.2 hx) (by omega)
  have := Order27.order_of_limits free w.2 lim
  omega

theorem excess_floor_cap15_94 (lo : 94 ≤ n) (k : G.CliqueFree 4) (cap : graphCap G 15)
    (w : Witness G Q) : 12 ≤ exc Q :=
  minimal_excess_twelve (k.anti (fun _ _ e => (w.1 e).1)) w.2 (order_floor_cap15_94 lo k cap Q w)

end Erdos151.GeneralLower
