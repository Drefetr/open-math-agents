import Order67G11TwentyFiveLedgerCheck
import Order67G11TwentyFourClipCheck
import Order67G11TwentyFourLinkData
import Order67G11PairTable
import Order67G11LeafData

/-! Local certificate for a good colouring. Check the two endpoints
of the affine deletion term. -/
namespace Erdos151.Order67.G11.TwentyFive.Colour
open G12 G11Core Generalisation12.Luna

structure Offer where
  base : Band.Certificate
  rebate : Pure.Rebate
  width : Nat
  square : Nat

def population (T : Offer) (x E s : Nat) : Int :=
  Band.population T.base 25 x 0 - (T.width : Int)*(12*(E : Int)) + (T.square : Int)*s

def selected (T : Offer) (d b k y : Nat) : Int :=
  T.base.balance * ((k : Int) - y) +
  T.base.deletion * deletionTerm 67 d (d-b) k (tailBound (d-b) k) y 50
    (100 * Int.ofNat (((TriangleTwelve.twelveRow 12)[66-d+k]?).getD 0))

def score (T : Offer) (d b k t m : Nat) : Int :=
  max (selected T d b k 0) (selected T d b k (d-b)) +
  (T.width : Int) * (3*((d : Int) + b) - leafBonus d b k) +
  charge T.base.L T.rebate false d b t +
  Int.ofNat (mixedCost (T.base.L.prices false) d b k (TwentyFour.minLink (d-b) k m)
    (TwentyFour.shift b t)) -
  (T.square : Int) * Pair.Shape.square.weight b

def checkProfile (T : Offer) (d b k t : Nat) : Bool :=
  if (11 ≤ b+k → b-t ≤ 6) ∧ (12 ≤ b+k → b-t ≤ 5) ∧
      floor d b t ≤ stageUpper 13 d b t then
    match linkProfile (d-b) k with
    | none => true
    | some (m,_) => decide (score T d b k t m ≤ Band.localBound T.base false b)
  else true

def scan (T : Offer) : Bool :=
  (List.range 14).all fun d =>
    (List.range (d+1)).all fun b =>
      (List.range (d-b+1)).all fun k =>
        (List.range (b+1)).all fun t => checkProfile T d b k t

structure Valid (T : Offer) : Prop where
  pairsOk : Pure.checkPairs T.base.L T.rebate = true
  marksOk : TwentyFour.Clip.marks T.base.L = true
  steps : ∀ f, mixedSteps (T.base.L.prices f) = true
  casesOk : scan T = true
  noNu : T.base.L.nu = 0

theorem Valid.score_le {T : Offer} (ok : Valid T)
    {d b k t m w : Nat} (hd : d ≤ 13) (hb : b ≤ d)
    (hk : k ≤ d-b) (ht : t ≤ b)
    (prof : linkProfile (d-b) k = some (m,w))
    (anchor : (11 ≤ b+k → b-t ≤ 6) ∧ (12 ≤ b+k → b-t ≤ 5))
    (cost : floor d b t ≤ stageUpper 13 d b t) :
    score T d b k t m ≤ Band.localBound T.base false b := by
  have h := checked_entry (checked_entry (checked_entry (checked_entry ok.casesOk hd) hb) hk) ht
  simp only [checkProfile,if_pos (And.intro anchor.1 (And.intro anchor.2 cost)),prof] at h
  exact of_decide_eq_true h

#print axioms Valid.score_le
end Erdos151.Order67.G11.TwentyFive.Colour
