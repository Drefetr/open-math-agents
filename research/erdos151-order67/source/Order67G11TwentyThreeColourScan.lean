import Order67G11TwentyThreeColourData
import Order67G11TriangleTwelveData
import Order67G11Check
import Order67G11PoolData
import Order67G11StarData
import Order67G11SharpScan
import Order67G11NineteenColourCost

/-! Check the mixed contacts, the two comparison deficiencies, and the
two endpoint values of the weighted deletion contribution. -/
namespace Erdos151.Order67.G11.TwentyThree.Colour
open G12 G11Core Generalisation12.Luna

def childPrice (q : Nat) : Int := 100 * Int.ofNat (((TriangleTwelve.twelveRow 12)[q]?).getD 0)

def selected (d b k y : Nat) : Int :=
  balanceWeight * ((k : Int) - y) +
    deleteWeight * deletionTerm 67 d (d-b) k (tailBound (d-b) k) y 50 (childPrice (66-d+k))

def score (d b k t m x : Nat) : Int :=
  max (selected d b k 0) (selected d b k (d-b)) +
  (widthWeight * ((d : Int) + b - starBonus d b k) +
  (starWeight * starBalance d b k t (strongContactFloorAt 67 13 d b) +
  (colour * doubleDeficiency (TriangleTwelve.twelveRow 12) d b x +
    rootQuote (chosenQuotes R d b t) 23 d b t (strongContactFloorAt 67 13 d b) +
    Int.ofNat (mixedCost P d b k (fullLow (d-b) k m) t))))

def checkProfile (d b k t : Nat) : Bool :=
  if strongContactFloorAt 67 13 d b ≤ stageUpper 13 d b t then
    match linkProfile (d-b) k with
    | none => true
    | some (m,_) => (List.range (d-b+1)).all fun j => decide (score d b k t m (b+j) ≤ if 6 ≤ b then high else low)
  else true

def scan : Bool :=
  (List.range 14).all fun d =>
    (List.range (d+1)).all fun b =>
      (List.range (d-b+1)).all fun k =>
        (List.range (b+1)).all fun t => checkProfile d b k t

set_option maxRecDepth 180000
set_option maxHeartbeats 0

theorem scan_valid : scan = true := by decide +kernel

theorem score_le {d b k t m w x : Nat} (hd : d ≤ 13) (hb : b ≤ d)
    (hk : k ≤ d-b) (ht : t ≤ b)
    (prof : linkProfile (d-b) k = some (m,w))
    (cost : strongContactFloorAt 67 13 d b ≤ stageUpper 13 d b t) (hx : b ≤ x ∧ x ≤ d) :
    score d b k t m x ≤ if 6 ≤ b then high else low := by
  have h := checked_entry (checked_entry (checked_entry (checked_entry scan_valid hd) hb) hk) ht
  simp only [checkProfile,if_pos cost,prof] at h
  have hy := of_decide_eq_true (checked_entry h (show x-b ≤ d-b by omega))
  rwa [Nat.add_sub_of_le hx.1] at hy

#print axioms scan_valid
#print axioms score_le
end Erdos151.Order67.G11.TwentyThree.Colour
