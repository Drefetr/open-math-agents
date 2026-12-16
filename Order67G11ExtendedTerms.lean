import Order67G11TriplePrice

/-! Numerical inputs for stronger high-root contact bounds and for
a degree-weighted deletion inequality. The last rate pays for a lower
bound on a sum over the low vertices. -/
namespace Erdos151.Order67.G11.Extended

structure Terms where
  raw : Nat → Nat → Nat → Nat
  clip : Nat → Nat → Nat → Nat
  tax : Nat → Nat → Nat
  zRate : Nat

def deficit (d b t : Nat) := if b < 6 then d-10-t else 0

def adjust (K : Nat) (L : Band.System) (R : Pure.Rebate) (rho : Nat) (U : Terms)
    (scale : Nat) (f : Bool) (d b t : Nat) : Int :=
  let p := Pure.entry L f d b t
  Triple.adjust K L R rho f d b t -
    (U.raw d b t : Int) * ((p.q.raw : Int) - Band.heavyFee L b) -
    Int.ofNat (p.q.clipped * U.clip d b t) +
    Int.ofNat (U.zRate * deficit d b t) - Int.ofNat (scale * U.tax d b)

end Erdos151.Order67.G11.Extended
