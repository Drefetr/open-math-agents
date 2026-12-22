import Order67G11SeventeenTablesData
import Order67G11SeventeenData
import Order67G11SharpScan

/-! Use the actual high-count loss and the repeated charge on the same
critical graph at order 67. Check both core membership possibilities
for every feasible root, including every received incidence count. -/
namespace Erdos151.Order67.G11.Seventeen
open G12 Generalisation12.Luna

def childTable (b t : Nat) : Table :=
  match t + (if 6 ≤ b then 1 else 0) with
  | 0 => table17
  | 1 => table16
  | 2 => table15
  | _ => table14

def rootScore (d b k t m y : Nat) : Int :=
  let h := d-b
  let M := fullLow h k m
  let ell := strongContactFloorAt 67 13 d b
  let price := (childTable b t).price (66-d+k)
  deletion * deletionTerm 67 d h k (tailBound h k) y 33 price +
    balance * ((k : Int)-y) +
    rootQuote (Q d b t) 17 d b t ell + Int.ofNat (mixedCost P d b k M t)

def coreScore (h k y : Nat) : Int :=
  (core : Int) + (if 9 ≤ h then (core9 : Int) else 0) +
    (coreY : Int)*(Int.ofNat h+k-y-8)

def rootCheck (d b k t m y : Nat) : Bool :=
  let value := rootScore d b k t m y
  let lim := if 6 ≤ b then high else low
  decide (value ≤ lim ∧
    (8 ≤ d-b ∧ 4 ≤ d-b-k → value + coreScore (d-b) k y ≤ lim))

def checkProfile (d b k t : Nat) : Bool :=
  if (6 ≤ b ∨ 0 < t → 66-d+k ≤ 59) ∧
      strongContactFloorAt 67 13 d b ≤ stageUpper 13 d b t then
    match linkProfile (d-b) k with
    | none => true
    | some (m,_) => (List.range (d-b+1)).all (rootCheck d b k t m)
  else true

def scan : Bool :=
  (List.range 14).all fun d =>
    (List.range (d+1)).all fun b =>
      (List.range (d-b+1)).all fun k =>
        (List.range (b+1)).all fun t => checkProfile d b k t

set_option maxRecDepth 180000
set_option maxHeartbeats 0

theorem scan_valid : scan = true := by decide +kernel

theorem rootScore_le {d b k t m w y : Nat} (hd : d ≤ 13) (hb : b ≤ d)
    (hk : k ≤ d-b) (ht : t ≤ b) (hy : y ≤ d-b)
    (hq : 6 ≤ b ∨ 0 < t → 66-d+k ≤ 59)
    (prof : linkProfile (d-b) k = some (m,w))
    (cost : strongContactFloorAt 67 13 d b ≤ stageUpper 13 d b t)
    (active : Prop) [Decidable active] (cut : active → 8 ≤ d-b ∧ 4 ≤ d-b-k) :
    rootScore d b k t m y + (if active then coreScore (d-b) k y else 0) ≤
      if 6 ≤ b then high else low := by
  have h := checked_entry (checked_entry (checked_entry (checked_entry scan_valid hd) hb) hk) ht
  simp only [checkProfile,if_pos (And.intro hq cost),prof] at h
  have atY := checked_entry h hy
  simp only [rootCheck,decide_eq_true_eq] at atY
  split
  · next a => exact atY.2 (cut a)
  · rw [Int.add_zero]
    exact atY.1

theorem population_lt {H : Nat} (hh : H ≤ 17) :
    (67 : Int)*low + H*(high-low) + 22868 ≤ (15 : Int)*core+core9 := by
  unfold low high core core9
  omega

#print axioms scan_valid
#print axioms rootScore_le
#print axioms population_lt
end Erdos151.Order67.G11.Seventeen
