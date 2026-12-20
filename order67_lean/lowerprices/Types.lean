import Init

namespace Erdos151.Order67.LowerPrices

structure Key where
  b : Nat
  t : Nat
  a : Bool
  pure : Bool
  deriving DecidableEq, BEq, Repr

def Key.high (p : Key) : Bool := 6 ≤ p.b

def accepts (p q : Key) : Bool :=
  if q.high then 0 < p.t else p.t < p.b

def compatible (p q : Key) : Bool := accepts p q && accepts q p

end Erdos151.Order67.LowerPrices
