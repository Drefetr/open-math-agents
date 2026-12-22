import Order67G11TwentyThreeScan
import Order67G11TwentyFourClipCheck
import Order67G11TwentyFourLinkData
import Order67G11TwentyFiveLedgerCheck
import Order67G11PairTable

/-! Each requirement records a lower bound on the leaf-corrected weight
and the live-set parameters. A zero cap disables that degree-weight
term. The final flag permits a price only in the absence of an active
vertex with (degree, bare degree, high bare neighbours) = (13,5,3). -/
namespace Erdos151.Order67.G11.TwentyFive
open G12 Generalisation12.Luna G11Core

structure Requirement where
  weight : Nat
  energy : Nat
  excess : Nat
  mass : Nat
  shortfall : Nat
  target : Nat
  triCap : Nat
  oddCap : Nat
  noHit : Bool

def Requirement.row (r : Requirement) : TwentyThree.Requirement :=
  ⟨r.weight,r.energy,r.excess,r.mass,r.shortfall,r.target⟩

structure Offer where
  base : Band.Certificate
  scale : Nat
  rebate : Pure.Rebate
  outside : Nat
  tri : Nat
  odd : Nat
  miss : Int

def population (T : Offer) (r : Requirement) (x : Nat) (K : Budget := standard) : Int :=
  Band.population T.base K.highs x 21 - (T.scale : Int)*r.target - 8*(T.outside : Int) +
    T.tri*(r.triCap : Int) + T.odd*(r.oddCap : Int)

def supplement (L : Band.System) (a : Nat) : Bool :=
  Pure.indexed fun f j b t => decide (f = true → a ≤ (L.rates f j b t).extra)

def score (T : Offer) (r : Requirement) (f : Bool) (d b k t m y : Nat) (K : Budget := standard) : Int :=
  let M := TwentyFour.minLink (d-b) k m
  T.base.balance * ((k : Int)-y) +
    charge T.base.L T.rebate f d b t K +
    Int.ofNat (mixedCost (T.base.L.prices f) d b k M (TwentyFour.shift b t)) +
    (T.scale : Int) * r.row.localCost f d b k -
    (T.tri : Int) * Pair.Shape.triangle.weight b - (T.odd : Int) * Pair.Shape.odd.weight b +
    (if f = true ∧ d = 13 ∧ b = 5 ∧ t = 3 then T.miss else 0)

end Erdos151.Order67.G11.TwentyFive
