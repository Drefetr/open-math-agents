import Order67G11OfferCheck

/-! Endpoint charges for the two contact bounds. The first two components
of each row must be nonnegative. Bare and marked endpoint charges are signed. -/
namespace Erdos151.Order67.G11

structure Quote where
  raw : Nat
  clipped : Nat
  upperH : Int
  upperL : Int
  marked : Int
  deriving Inhabited

abbrev Quotes := Nat → Nat → Nat → Quote

def mixedOwed (q : Quote) (b c u : Nat) : Int :=
  Int.ofNat (2 * (q.raw * (c-1) + q.clipped * (c-u-(if b < 6 then 1 else 0))))

def mixedPaid (q : Quote) (c : Nat) : Int :=
  if 6 ≤ c then q.upperH else q.upperL

def rootQuote (q : Quote) (K d b t ell : Nat) : Int :=
  t*q.upperH + Int.ofNat (b-t)*q.upperL - q.raw*(ell : Int) +
    q.clipped*(4*Int.ofNat (K-(if 6 ≤ b then 1 else 0)-t)-(ell : Int)) +
    Int.ofNat (d-b)*q.marked

def mixedExcess (h k m D R : Nat) : Nat :=
  let δ := (h-2)/k+1
  if k ≤ δ then h*R else ((h*k-2*m)*D + (2*m-h*δ)*R)/(k-δ)

def mixedCost (P : Nat → Nat → Nat) (d b k m t : Nat) : Nat :=
  let h := d-b
  let δ := (h-2)/k+1
  mixedExcess h k m (P (2*b+h-1-δ) t) (P (2*b+h-1-k) t)

end Erdos151.Order67.G11
