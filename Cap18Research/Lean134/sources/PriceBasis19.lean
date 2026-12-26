import PriceBill

/-!
# Scaled price certificate for the order-19 witness floor
The row check uses natural arithmetic, with the positive and negative
parts split. The effective degree and tagged prices are 1000 times
the first two entries. PriceInterpolation19 proves the interpretation.
-/

namespace Erdos151.Cap18.Q19
open GeneralLower.PaidDeletion.DirectBand

structure Block where
  r : Nat
  t : Nat
  v : Nat
  f : Nat
  g : Nat
  h : Nat
  u : Nat
  wp : Nat
  wn : Nat
  anchor : Nat
  outside : Nat
  left : Nat
  right : Nat
  ap : Nat
  an : Nat
  sp : Nat
  sn : Nat

namespace Block
variable (p : Block)

def insideRow (k : Nat) (x : CutRow) : Bool :=
  let l := k+19
  let j := k+1
  let M := 2*(10-x.b)+x.a
  let E := x.q-8
  let bill := bill18 x.d x.b
  let plus := (1000*p.r)*(x.d+x.b) + p.f*(x.activeRaw+bill) +
    (p.g+p.h)*x.inactiveRaw + p.v*E + p.u*x.h + p.wp*x.r
  let minus := p.f*(x.lossAt bill18 + (2*x.b+x.m) + 24 + 4*(133-x.d)) +
    2*p.g*x.unused + (2000*p.t)*E + p.wn*x.r
  decide (l*plus + (1000*(p.r+p.t))*(2*j*M+36*E) + p.an+p.sn*k ≤
    l*minus + p.ap + p.sp*k)

def outsideRow (x : CutRow) : Bool :=
  let B := bill18 x.d x.b
  let y := p.anchor-x.a-x.q
  let D := 18-x.d
  let miss := (3+D)*(2+D)*(1+D)/6 - 1
  decide ((1000*p.r)*(x.d+x.b) + p.f*x.activeRaw + (p.g+p.h)*x.inactiveRaw +
      p.wn*x.q + 2*p.g*x.b ≤
    p.outside + p.f*(x.lossAt bill18+x.q) + p.g*(2*x.unused+x.q+(4*y+2*x.b-B)) +
      p.h*(x.q+max (4*y-B) (2*(y-miss))) + p.u*x.a+p.wp*x.q)

def check (x : CutRow) : Bool :=
  if x.live then
    decide (x.d ≤ 18 ∧ x.b ≤ 10 ∧ 8 ≤ x.q) &&
      (p.insideRow p.left x && p.insideRow p.right x)
  else decide (x.a+x.q ≤ p.anchor) && p.outsideRow x

def valid : Bool := everyRowAt 18 p.check

end Block
end Erdos151.Cap18.Q19
