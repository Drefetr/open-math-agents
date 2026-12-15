import Order67G11SeventeenTablesData
import Order67G11SeventeenCeilingData
import Order67G11SharpScan

/-! A mixed contact scan for safe cap twelve and at most seventeen highs. -/
namespace Erdos151.Order67.G11.Seventeen
open G12 Generalisation12.Luna

def closed12 : Table := { table17 with values := table17.values.take 7, closed := true }

namespace Ceiling

def column (b t : Nat) : Table :=
  if 6 ≤ b ∨ 0 < t then table16_11 else table17_11

def score (d b k t m y : Nat) : Int :=
  let h := d-b
  let M := fullLow h k m
  let ell := strongContactFloorAt 60 12 d b
  let price := (column b t).price (59-d+k)
  deletion * deletionTerm 60 d h k (tailBound h k) y 40 price +
    balance * ((k : Int)-y) +
    rootQuote (Q d b t) 17 d b t ell + Int.ofNat (mixedCost P d b k M t)

def profile (d b k t : Nat) : Bool :=
  if (column b t).supports (59-d+k) = true ∧
      strongContactFloorAt 60 12 d b ≤ stageUpper 12 d b t then
    match linkProfile (d-b) k with
    | none => true
    | some (m,_) => (List.range (d-b+1)).all fun y =>
        decide (score d b k t m y ≤ -181)
  else true

def scan : Bool :=
  (List.range 13).all fun d =>
    (List.range (d+1)).all fun b =>
      (List.range (d-b+1)).all fun k =>
        (List.range (b+1)).all fun t => profile d b k t

set_option maxRecDepth 180000
set_option maxHeartbeats 0

theorem scan_valid : scan = true := by decide +kernel

theorem score_le {d b k t m w y : Nat}
    (hd : d ≤ 12) (hb : b ≤ d) (hk : k ≤ d-b) (ht : t ≤ b) (hy : y ≤ d-b)
    (hq : (column b t).supports (59-d+k) = true)
    (prof : linkProfile (d-b) k = some (m,w))
    (cost : strongContactFloorAt 60 12 d b ≤ stageUpper 12 d b t) :
    score d b k t m y ≤ -181 := by
  have h := checked_entry (checked_entry (checked_entry (checked_entry scan_valid hd) hb) hk) ht
  simp only [profile,if_pos (And.intro hq cost),prof] at h
  exact of_decide_eq_true (checked_entry h hy)

#print axioms scan_valid
#print axioms score_le
end Ceiling
end Erdos151.Order67.G11.Seventeen
