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

def population (T : Offer) (x E s : Nat) (K : Budget := standard) : Int :=
  Band.population T.base K.highs x 0 - (T.width : Int)*(12*(E : Int)) + (T.square : Int)*s

def selected (T : Offer) (d b k y : Nat) : Int :=
  T.base.balance * ((k : Int) - y) +
  T.base.deletion * deletionTerm 67 d (d-b) k (tailBound (d-b) k) y 50
    (100 * Int.ofNat (((TriangleTwelve.twelveRow 12)[66-d+k]?).getD 0))

def score (T : Offer) (d b k t m : Nat) (K : Budget := standard) : Int :=
  max (selected T d b k 0) (selected T d b k (d-b)) +
  (T.width : Int) * (3*((d : Int) + b) - leafBonus d b k) +
  charge T.base.L T.rebate false d b t K +
  Int.ofNat (mixedCost (T.base.L.prices false) d b k (TwentyFour.minLink (d-b) k m)
    (TwentyFour.shift b t)) -
  (T.square : Int) * Pair.Shape.square.weight b

def checkProfile (T : Offer) (d b k t : Nat) (K : Budget := standard) : Bool :=
  if ((11 ≤ b+k → b-t ≤ 6) ∧ (12 ≤ b+k → b-t ≤ 5) ∨ K.width ≤ 21) ∧
      d+b ≤ K.width ∧ K.raw d b t ≤ stageUpper 13 d b t then
    match linkProfile (d-b) k with
    | none => true
    | some (m,_) => decide (score T d b k t m K ≤ Band.localBound T.base false b)
  else true

def scan (T : Offer) (K : Budget := standard) : Bool :=
  (List.range 14).all fun d =>
    (List.range (d+1)).all fun b =>
      (List.range (d-b+1)).all fun k =>
        (List.range (b+1)).all fun t => checkProfile T d b k t K

structure Valid (T : Offer) (K : Budget := standard) : Prop where
  pairsOk : Pure.checkPairs T.base.L T.rebate = true
  marksOk : TwentyFour.Clip.marks T.base.L = true
  steps : ∀ f, mixedSteps (T.base.L.prices f) = true
  casesOk : scan T K = true
  priced : K.priceGuard T.base.L = 0

theorem Valid.score_le {T : Offer} {K : Budget} (ok : Valid T K)
    {d b k t m w : Nat} (hd : d ≤ 13) (hb : b ≤ d)
    (hk : k ≤ d-b) (ht : t ≤ b)
    (prof : linkProfile (d-b) k = some (m,w))
    (anchor : (11 ≤ b+k → b-t ≤ 6) ∧ (12 ≤ b+k → b-t ≤ 5))
    (limit : d+b ≤ K.width) (cost : K.raw d b t ≤ stageUpper 13 d b t) :
    score T d b k t m K ≤ Band.localBound T.base false b := by
  have h := checked_entry (checked_entry (checked_entry (checked_entry ok.casesOk hd) hb) hk) ht
  simp only [checkProfile,if_pos (And.intro (Or.inl anchor) (And.intro limit cost)),prof] at h
  exact of_decide_eq_true h

#print axioms Valid.score_le
end Erdos151.Order67.G11.TwentyFive.Colour
