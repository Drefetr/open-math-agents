import Order67G11EighteenColourData
import Order67G11SharpScan

/-! A marked colouring forces a lower bound on the sum of d+b. The
finite check uses the cap-twelve order exclusion only after losing two
or more high vertices. -/
namespace Erdos151.Order67.G11.Eighteen.Colour
open G12

def score (d b k t m : Nat) : Int :=
  colour * ((d : Int)+b) +
    rootQuote (chosenQuotes R d b t) 18 d b t (strongContactFloorAt 67 13 d b) +
    Int.ofNat (mixedCost P d b k (fullLow (d-b) k m) t)

def checkProfile (d b k t : Nat) : Bool :=
  if (2 ≤ t+(if 6 ≤ b then 1 else 0) → 66-d+k ≤ 59) ∧
      strongContactFloorAt 67 13 d b ≤ stageUpper 13 d b t then
    match linkProfile (d-b) k with
    | none => true
    | some (m,_) => decide (score d b k t m ≤ if 6 ≤ b then high else low)
  else true

def scan : Bool :=
  (List.range 14).all fun d =>
    (List.range (d+1)).all fun b =>
      (List.range (d-b+1)).all fun k =>
        (List.range (b+1)).all fun t => checkProfile d b k t

set_option maxRecDepth 180000
set_option maxHeartbeats 0

theorem scan_valid : scan = true := by decide +kernel

theorem score_le {d b k t m w : Nat} (hd : d ≤ 13) (hb : b ≤ d)
    (hk : k ≤ d-b) (ht : t ≤ b)
    (hq : 2 ≤ t+(if 6 ≤ b then 1 else 0) → 66-d+k ≤ 59)
    (prof : linkProfile (d-b) k = some (m,w))
    (cost : strongContactFloorAt 67 13 d b ≤ stageUpper 13 d b t) :
    score d b k t m ≤ if 6 ≤ b then high else low := by
  have h := checked_entry (checked_entry (checked_entry (checked_entry scan_valid hd) hb) hk) ht
  simpa only [checkProfile,if_pos (And.intro hq cost),prof,decide_eq_true_eq] using h

theorem population {H : Nat} (hh : H ≤ 18) :
    (67 : Int)*low + H*(high-low) + 46754 ≤ colour*1272 := by
  unfold low high colour
  omega

#print axioms scan_valid
#print axioms score_le
#print axioms population
end Erdos151.Order67.G11.Eighteen.Colour
