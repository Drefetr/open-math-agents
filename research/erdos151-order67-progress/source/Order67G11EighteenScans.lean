import Order67G11EighteenData
import Order67G11EighteenTablesData
import Order67G11SeventeenTablesData
import Order67G11SharpScan

/-! At a root of the critical graph, at least eight marked neighbours
belong to its support. Their contributions are priced separately from
those outside the support. -/
namespace Erdos151.Order67.G11.Eighteen
open G12 Generalisation12.Luna

def childTable (b t : Nat) : Table :=
  match t + (if 6 ≤ b then 1 else 0) with
  | 0 => table18
  | 1 => Seventeen.table17
  | _ => Seventeen.table16

def rootScore (d b k t m y : Nat) (f : Bool) : Int :=
  let h := d-b
  let M := fullLow h k m
  let ell := strongContactFloorAt 67 13 d b
  let price := (childTable b t).price (66-d+k)
  deletion * deletionTerm 67 d h k (tailBound h k) y 33 price +
    balance * ((k : Int)-y) +
    (rootQuote (chosenQuotes (R f) d b t) 18 d b t ell +
      Int.ofNat (if f then (h-8)*chosenExtra I d b t else 0)) +
    Int.ofNat (mixedCost (P f) d b k M t)

def rootCheck (d b k t m y : Nat) : Bool :=
  let lim := if 6 ≤ b then high else low
  decide (rootScore d b k t m y false ≤ lim ∧
    (8 ≤ d-b ∧ 4 ≤ d-b-k → rootScore d b k t m y true + core ≤ lim))

def checkProfile (d b k t : Nat) : Bool :=
  if (2 ≤ t+(if 6 ≤ b then 1 else 0) → 66-d+k ≤ 59) ∧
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
    (hq : 2 ≤ t+(if 6 ≤ b then 1 else 0) → 66-d+k ≤ 59)
    (prof : linkProfile (d-b) k = some (m,w))
    (cost : strongContactFloorAt 67 13 d b ≤ stageUpper 13 d b t)
    (f : Bool) (cut : f = true → 8 ≤ d-b ∧ 4 ≤ d-b-k) :
    rootScore d b k t m y f + (if f then (core : Int) else 0) ≤
      if 6 ≤ b then high else low := by
  have h := checked_entry (checked_entry (checked_entry (checked_entry scan_valid hd) hb) hk) ht
  simp only [checkProfile,if_pos (And.intro hq cost),prof] at h
  have atY := checked_entry h hy
  simp only [rootCheck,decide_eq_true_eq] at atY
  cases f
  · simpa only [Bool.false_eq_true,if_false,Int.add_zero] using atY.1
  · exact atY.2 (cut rfl)

theorem population_lt {H : Nat} (hh : H ≤ 18) :
    (67 : Int)*low + H*(high-low) + 13035 ≤ (15 : Int)*core := by
  unfold low high core
  omega

#print axioms scan_valid
#print axioms rootScore_le
#print axioms population_lt
end Erdos151.Order67.G11.Eighteen
