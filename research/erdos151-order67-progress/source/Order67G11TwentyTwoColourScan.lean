import Order67G11TwentyTwoColourData
import Order67G11TriangleSevenData
import Order67G11PoolData
import Order67G11StarData
import Order67G11SharpScan
import Order67G11NineteenColourCost

/-! A marked colouring forces nonnegative total deficiency. The
finite check uses the cap-twelve order exclusion only after losing five
or more high vertices. -/
namespace Erdos151.Order67.G11.TwentyTwo.Colour
open G12 G11Core

def score (d b k t m x : Nat) : Int :=
  widthWeight * ((d : Int) + b - starBonus d b k) +
  (starWeight * starBalance d b k t (strongContactFloorAt 67 13 d b) +
  (colour * doubleDeficiency (TriangleSeven.sevenRow 12) d b x +
    rootQuote (chosenQuotes R d b t) 22 d b t (strongContactFloorAt 67 13 d b) +
    Int.ofNat (mixedCost P d b k (fullLow (d-b) k m) t)))

def checkProfile (d b k t : Nat) : Bool :=
  if (5 ≤ t+(if 6 ≤ b then 1 else 0) → 66-d+k ≤ 59) ∧
      strongContactFloorAt 67 13 d b ≤ stageUpper 13 d b t then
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
    (hq : 5 ≤ t+(if 6 ≤ b then 1 else 0) → 66-d+k ≤ 59)
    (prof : linkProfile (d-b) k = some (m,w))
    (cost : strongContactFloorAt 67 13 d b ≤ stageUpper 13 d b t) (hx : b ≤ x ∧ x ≤ d) :
    score d b k t m x ≤ if 6 ≤ b then high else low := by
  have h := checked_entry (checked_entry (checked_entry (checked_entry scan_valid hd) hb) hk) ht
  simp only [checkProfile,if_pos (And.intro hq cost),prof] at h
  have hy := of_decide_eq_true (checked_entry h (show x-b ≤ d-b by omega))
  rwa [Nat.add_sub_of_le hx.1] at hy

#print axioms scan_valid
#print axioms score_le
end Erdos151.Order67.G11.TwentyTwo.Colour
