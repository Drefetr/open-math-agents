import Order67G11TwentyFiveBudget

/-! Charge the two contact floors separately. Only low roots pay
rebates out of their unused clipped allowance. The default budget
gives the original twenty-five-high stage. -/
namespace Erdos151.Order67.G11.TwentyFive
open Erdos151.Order67.G11.Pure

def charge (L : Band.System) (R : Rebate) (f : Bool) (d b t : Nat) (K : Budget := standard) : Int :=
  let p := entry L f d b t
  rootQuote p.q K.highs d b t (K.raw d b t) +
    (Int.ofNat (if f then (d-b-8)*p.extra else 0) + Band.coverChange L p b t) -
    Int.ofNat (p.q.clipped * (K.clip d b t - K.raw d b t)) -
    Int.ofNat (rebateAt R f d b t * (4*(67-K.highs-(b-t))))

end Erdos151.Order67.G11.TwentyFive
