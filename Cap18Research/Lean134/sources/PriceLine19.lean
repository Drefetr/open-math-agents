import PriceBasis19

/-!
# Compression of the 134-vertex price tests
Each block bounds the active rows by an affine function of the deletion
index, so only its two endpoints need checking. Inactive rows have a
one-sided Lipschitz bound in the support size. A single check at the
anchor size pays for the entire range.
-/
namespace Erdos151.Cap18.Q19
open GeneralLower.PaidDeletion.DirectBand

structure Line where
  r : Int
  t : Int
  v : Int
  f : Int
  g : Int
  h : Int
  u : Int
  w : Int
  anchor : Nat
  outside : Int
  left : Nat
  right : Nat
  offset : Int
  slope : Int

namespace Line
variable (p : Line)

def active (k : Nat) : Int := p.offset + p.slope*k

def inactive (s : Nat) : Int :=
  p.outside + 4*(p.g+p.h)*((p.anchor-s : Nat) : Int)

def insideRow (k : Nat) (x : CutRow) : Bool :=
  let l : Int := k+19
  let j : Int := k+1
  decide (l*(p.r*x.width + p.f*x.activeAt bill18 134 +
    p.g*x.inactiveAt bill18 p.anchor + p.h*x.hitAt bill18 18 p.anchor +
    (p.v-2*p.t)*x.excess + p.u*x.bareFlow + p.w*x.markFlow) +
    (p.r+p.t)*(2*j*x.reserve 18 + 36*x.excess) ≤ p.active k)

def outsideRow (x : CutRow) : Bool :=
  decide (p.r*x.width + p.f*x.activeAt bill18 134 +
    p.g*x.inactiveAt bill18 p.anchor + p.h*x.hitAt bill18 18 p.anchor +
    p.u*x.bareFlow + p.w*x.markFlow ≤ p.outside)

def check (x : CutRow) : Bool :=
  if x.live then p.insideRow p.left x && p.insideRow p.right x else p.outsideRow x

def valid : Bool :=
  decide (0 ≤ p.r ∧ 0 ≤ p.t ∧ 0 ≤ p.v ∧ 0 ≤ p.f ∧ 0 ≤ p.g ∧ 0 ≤ p.h) &&
    everyRowAt 18 p.check

end Line
def Block.line (p : Block) : Line :=
  ⟨1000*(p.r : Int),1000*(p.t : Int),p.v,p.f,p.g,p.h,p.u,(p.wp : Int)-p.wn,
    p.anchor,p.outside,p.left,p.right,(p.ap : Int)-p.an,(p.sp : Int)-p.sn⟩

end Erdos151.Cap18.Q19
