import Cap94.Offsets
import GeneralCap15Prices

/-!
# Prices on the two directed cuts at order 94

In addition to the original walk price, retain the internal bare
mass, the demand above the designated offsets, and the local exterior
constraint. The coefficients of all inequalities are nonnegative.
-/
namespace Erdos151.GeneralLower.PaidDeletion.DirectBand

namespace CutRow

def surplus (x : CutRow) (s : Nat) : Int :=
  x.supply tripleOffset - x.demand tripleOffset Direct15.bill s

def internalBare (x : CutRow) : Int := if x.live then x.a else 0

def ceiling (d : Nat) : Nat :=
  match d with
  | 8 => 15
  | 9 => 13
  | 10 => 10
  | 11 => 6
  | 12 => 1
  | _ => 0

def localRoom (x : CutRow) (s : Nat) : Int :=
  let d := x.a+x.q
  if x.live then (ceiling d : Int) + 2*(s : Int) - 48 - ((d : Int)-8)*d else 0

end CutRow

namespace At94

structure CutPrice where
  lo : Nat
  width : Int
  reserve : Int
  internal : Int
  roots : Int
  reverse : Int
  first : Int
  incidence : Int
  exterior : Int
  energy : Int
  bare : Int
  mark : Int
  ac : Int
  ic : Int

def CutPrice.test (p : CutPrice) (x : CutRow) : Bool :=
  decide (p.width*x.width + p.reserve*x.reserve 15 + p.internal*x.internalBare +
    p.roots*x.activeAt Direct15.bill 94 + p.reverse*x.inactiveAt Direct15.bill p.lo +
    p.first*x.hitAt Direct15.bill 15 p.lo + p.incidence*x.surplus p.lo +
    p.exterior*x.localRoom p.lo + p.energy*x.excess +
    p.bare*x.bareFlow + p.mark*x.markFlow ≤ p.ic + (p.ac-p.ic)*x.count)

def CutPrice.valid (p : CutPrice) : Bool :=
  decide (0 ≤ p.roots ∧ 0 ≤ p.reverse ∧ 0 ≤ p.first ∧
    0 ≤ p.incidence ∧ 0 ≤ p.exterior) && everyRowAt 15 p.test

def CutPrice.boundAt (p : CutPrice) (s k : Nat) : Int :=
  94*p.ic + (p.ac-p.ic)*s + 2*p.exterior*((s : Int)-p.lo)*s - p.roots*(3*(16+8*(k : Int)))

end At94
end Erdos151.GeneralLower.PaidDeletion.DirectBand
