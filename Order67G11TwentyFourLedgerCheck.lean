import Order67G11PureCheck
import Order67G11TwentyFourFloor

/-! Local charges when precisely twenty-four vertices are high. -/
namespace Erdos151.Order67.G11.TwentyFour
open Erdos151.Order67.G11.Pure

def charge (L : Band.System) (R : Rebate) (f : Bool) (d b t ell : Nat) : Int :=
  let p := entry L f d b t
  rootQuote p.q 24 d b t ell +
    (Int.ofNat (if f then (d-b-8)*p.extra else 0) + Band.coverChange L p b t +
      (if f then (L.nu : Int)*(Int.ofNat (8*(2*b+(d-b)-8)+22*(d-b-8)) - ell) else 0)) -
    Int.ofNat (rebateAt R f d b t * (4*(43-(b-t))))

end Erdos151.Order67.G11.TwentyFour
