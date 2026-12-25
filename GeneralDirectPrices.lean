import GeneralCap14Prices

/-!
Cut accounting for a variable literal cap. The local data and the
two zero-sum flows are the same as for cap fourteen. A fast degree
allowance is a parameter here. The graph proof requires `Covers`.
-/
namespace Erdos151.GeneralLower.PaidDeletion.DirectBand

namespace CutRow
variable (x : CutRow) (cost : Nat → Nat → Nat)

def lossAt := if x.m = 0 then 16*x.a - cost x.d x.b else 0

def activeCharge (n : Nat) : Int :=
  if x.live then 4*((n : Int)-1-x.d)-cost x.d x.b else 0

def activeAt (n : Nat) : Int :=
  (x.activeRaw : Int) - x.lossAt cost -
    (if x.live then (2*x.b+x.m : Nat) else x.q) - 24*x.count - x.activeCharge cost n

def inactiveCharge (s : Nat) : Int :=
  if x.live then 0 else x.q + max (4*((s : Int)-x.a-x.q)-cost x.d x.b) (-2*(x.b : Int))

def inactiveAt (s : Nat) : Int :=
  (x.inactiveRaw : Int) - 2*x.unused - x.inactiveCharge cost s

/-- A second price for the inactive direction. At most the binomial
bound minus one of the targets can extend the neighbourhood safely. -/
def hitCharge (C s : Nat) : Int :=
  let targets := (s : Int) - x.a - x.q
  let h := C-x.d
  let missed := (3+h)*(2+h)*(1+h)/6 - 1
  if x.live then 0 else x.q + max (4*targets-cost x.d x.b)
    (2*max 0 (targets-missed))

def hitAt (C s : Nat) : Int := (x.inactiveRaw : Int) - x.hitCharge cost C s

/-- Twice the active bare deficit, plus both orientations of every
internal bare edge. At a deletion this reserve cannot increase. -/
def reserve (C : Nat) : Int :=
  if x.live then 2*((C : Int)-8-x.b)+x.a else 0

end CutRow

def everyRowAt (C : Nat) (ok : CutRow → Bool) : Bool :=
  (List.range (C+1)).all fun m =>
    m == 1 || (List.range (C+1-m)).all fun b =>
      (List.range (b+1)).all fun a =>
        (List.range (m+1)).all fun q =>
          ok ⟨m,b,a,q,false⟩ && (q < 8 || ok ⟨m,b,a,q,true⟩)

/-- A linear combination of the two directed cuts. Only the multipliers
on the cut inequalities must be nonnegative. -/
structure WalkPrice where
  lo : Nat
  width : Int
  reserve : Int
  roots : Int
  reverse : Int
  first : Int
  energy : Int
  bare : Int
  mark : Int
  ac : Int
  ic : Int

def WalkPrice.test (p : WalkPrice) (C n₀ : Nat) (cost : Nat → Nat → Nat) (x : CutRow) : Bool :=
  decide (p.width*x.width + p.reserve*x.reserve C +
    p.roots*x.activeAt cost n₀ + p.reverse*x.inactiveAt cost p.lo +
    p.first*x.hitAt cost C p.lo + p.energy*x.excess + p.bare*x.bareFlow + p.mark*x.markFlow ≤
    p.ic + (p.ac-p.ic)*x.count)

def WalkPrice.valid (p : WalkPrice) (C n₀ : Nat) (cost : Nat → Nat → Nat) : Bool :=
  decide (0 ≤ p.roots ∧ 0 ≤ p.reverse ∧ 0 ≤ p.first) && everyRowAt C (p.test C n₀ cost)

end Erdos151.GeneralLower.PaidDeletion.DirectBand
