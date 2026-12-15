import Order67G11TriplePairs
import Order67G11DoublePrice

/-! The scalar gain at a low vertex of degree thirteen is the least
of three payments. The physical proof uses one unit of both prices,
two raw units, or six units of reverse excess. -/
namespace Erdos151.Order67.G11.Triple

abbrev reqSmall := Double.reqSmall

def gainAt (a c rho : Nat) := min (a+c-rho) (min (2*a) (6*rho))

def gain (p : Band.Rate) (rho d b : Nat) :=
  if d = 13 ∧ b < 6 then gainAt p.q.raw p.q.clipped rho else 0

def saving (L : Band.System) (p : Band.Rate) (d b : Nat) : Int :=
  if d = 13 ∧ 9 ≤ b then 4*((p.q.raw : Int) - Band.heavyFee L b) else 0

def adjust (K : Nat) (L : Band.System) (R : Pure.Rebate) (rho : Nat)
    (f : Bool) (d b t : Nat) : Int :=
  let p := Pure.entry L f d b t
  Int.ofNat (Pure.rebateAt R f d b t * (4*(67-K-(b-t)))) -
    Int.ofNat (refundAt R b t * (4*(67-K-(d-t)))) +
    Int.ofNat (Double.credit L * (4 * Frontier.debitLimit b)) -
    saving L p d b - Int.ofNat (gain p rho d b)

end Erdos151.Order67.G11.Triple
