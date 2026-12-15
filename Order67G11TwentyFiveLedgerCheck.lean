import Order67G11PureCheck
import Order67G11TwentyFiveFloor

/-! Charge the two contact floors separately. Only low roots pay
rebates out of their unused clipped allowance. -/
namespace Erdos151.Order67.G11.TwentyFive
open Erdos151.Order67.G11.Pure

def charge (L : Band.System) (R : Rebate) (f : Bool) (d b t : Nat) : Int :=
  let p := entry L f d b t
  rootQuote p.q 25 d b t (floor d b t) +
    (Int.ofNat (if f then (d-b-8)*p.extra else 0) + Band.coverChange L p b t) -
    Int.ofNat (p.q.clipped * (clipped d b t - floor d b t)) -
    Int.ofNat (rebateAt R f d b t * (4*(42-(b-t))))

end Erdos151.Order67.G11.TwentyFive
