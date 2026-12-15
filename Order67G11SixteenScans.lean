import Order67G11SixteenData
import Order67G11FifteenScans
import Order67G11LowCheck

/-! A deletion of a high root or a high bare neighbour drops the high
budget from sixteen to fifteen. The other children use the open column,
which charges the order-59 floor even when their order is larger. -/
namespace Erdos151.Order67.G11.Sixteen
open G12 Generalisation12.Luna

def childTable (b t : Nat) : Table :=
  if 6 ≤ b ∨ 0 < t then Fifteen.closed12 else table12

def rootScore (d b k t r m y : Nat) : Int :=
  let h := d-b
  let M := fullLow h k m
  let ell := strongContactFloorAt 67 13 d b
  let price := (childTable b t).price (66-d+k)
  deletionTerm 67 d h k (tailBound h k) y 32 price +
    balance * ((k : Int)-y) +
    charge * (allContactAt 67 13 d b t M + Int.ofNat (if 6 ≤ b then 4*(15-r) else 0)) +
    rootOffer Q 16 13 h b t r ell +
    lowWeight * lowContact d b k M t

def checkProfile (d b k t : Nat) : Bool :=
  if (childTable b t).supports (66-d+k) = true ∧
      strongContactFloorAt 67 13 d b ≤ stageUpper 13 d b t then
    match linkProfile (d-b) k with
    | none => true
    | some (m,_) =>
      (List.range ((if 6 ≤ b then d-b else 0)+1)).all fun r =>
        (List.range (d-b+1)).all fun y =>
          decide (rootScore d b k t r m y ≤ if 6 ≤ b then high else low)
  else true

def scan : Bool :=
  (List.range 14).all fun d =>
    (List.range (d+1)).all fun b =>
      (List.range (d-b+1)).all fun k =>
        (List.range (b+1)).all fun t => checkProfile d b k t

theorem rootScore_le {d b k t r m w y : Nat} (check : scan = true)
    (hd : d ≤ 13) (hb : b ≤ d) (hk : k ≤ d-b) (ht : t ≤ b) (hr : r ≤ d-b) (hy : y ≤ d-b)
    (hq : (childTable b t).supports (66-d+k) = true)
    (prof : linkProfile (d-b) k = some (m,w))
    (cost : strongContactFloorAt 67 13 d b ≤ stageUpper 13 d b t) :
    rootScore d b k t r m y ≤ if 6 ≤ b then high else low := by
  have get {z : Nat} {f : Nat → Bool} {i : Nat} (h : (List.range (z+1)).all f = true)
      (hi : i ≤ z) : f i = true :=
    List.all_eq_true.mp h _ (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  have h := get (get (get (get check hd) hb) hk) ht
  simp only [checkProfile,if_pos (And.intro hq cost),prof] at h
  by_cases big : 6 ≤ b
  · rw [if_pos big] at h
    exact of_decide_eq_true (get (get h hr) hy)
  · rw [if_neg big] at h
    have z := of_decide_eq_true (get (get h (Nat.zero_le 0)) hy)
    simpa only [rootScore,rootOffer,if_neg big] using z

set_option maxRecDepth 180000
set_option maxHeartbeats 0

theorem scan_valid : scan = true := by decide +kernel
theorem population_neg {H : Nat} (hh : H ≤ 16) :
    (67 : Int)*low + H*(high-low) ≤ -1696 := by
  unfold low high
  omega

#print axioms scan_valid
#print axioms population_neg
end Erdos151.Order67.G11.Sixteen
