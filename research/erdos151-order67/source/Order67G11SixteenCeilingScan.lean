import Order67G11SixteenData
import Order67G11SharpScan

/-! A clipped contact scan at order sixty. The all-root correction
is charged separately at each high root. -/
namespace Erdos151.Order67.G11.Sixteen
open G12 Generalisation12.Luna

def closed12 : Table := { table12 with closed := true }

namespace Ceiling

def offers60 (b t : Nat) : Offer :=
  let p := if 98 + 4*(15-t) + 2*(3*(b-t)+6*t) < 22*b then 1098 else 0
  let j := if 98 + 2*(4*(b-t)+9*t) < 22*b then 920 else 0
  if 6 ≤ b then
    ⟨j,180+p,Int.ofNat (2*(180*(b-t)+1098*(b-t-6)+920*(b-10)+6*p+9*j)),
      Int.ofNat (2*(3*p+4*j))-3272⟩
  else
    ⟨0,0,Int.ofNat (2*(180*(b-t)+1098*(b-t-3))+3272),0⟩

def lo : Int := -5192
def hi : Int := 12498

def score60 (d b k t r m y : Nat) : Int :=
  let h := d-b
  let M := fullLow h k m
  let ell := strongContactFloorAt 60 12 d b
  let price := table11.price (59-d+k)
  deletionTerm 60 d h k (tailBound h k) y 39 price +
    1854 * ((k : Int)-y) +
    409 * (allContactAt 60 12 d b t M + Int.ofNat (if 6 ≤ b then 4*(15-r) else 0)) +
    rootOffer offers60 16 12 h b t r ell

def checkProfile60 (d b k t : Nat) : Bool :=
  if table11.supports (59-d+k) = true ∧
      strongContactFloorAt 60 12 d b ≤ stageUpper 12 d b t then
    match linkProfile (d-b) k with
    | none => true
    | some (m,_) =>
      (List.range ((if 6 ≤ b then d-b else 0)+1)).all fun r =>
        (List.range (d-b+1)).all fun y =>
          decide (score60 d b k t r m y ≤ if 6 ≤ b then hi else lo)
  else true

def scan60 : Bool :=
  (List.range 13).all fun d =>
    (List.range (d+1)).all fun b =>
      (List.range (d-b+1)).all fun k =>
        (List.range (b+1)).all fun t => checkProfile60 d b k t

theorem score60_le {d b k t r m w y : Nat} (check : scan60 = true)
    (hd : d ≤ 12) (hb : b ≤ d) (hk : k ≤ d-b) (ht : t ≤ b) (hr : r ≤ d-b) (hy : y ≤ d-b)
    (hq : table11.supports (59-d+k) = true)
    (prof : linkProfile (d-b) k = some (m,w))
    (cost : strongContactFloorAt 60 12 d b ≤ stageUpper 12 d b t) :
    score60 d b k t r m y ≤ if 6 ≤ b then hi else lo := by
  have get {z : Nat} {f : Nat → Bool} {i : Nat} (h : (List.range (z+1)).all f = true)
      (hi : i ≤ z) : f i = true :=
    List.all_eq_true.mp h _ (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  have h := get (get (get (get check hd) hb) hk) ht
  simp only [checkProfile60,if_pos (And.intro hq cost),prof] at h
  by_cases big : 6 ≤ b
  · rw [if_pos big] at h
    exact of_decide_eq_true (get (get h hr) hy)
  · rw [if_neg big] at h
    have z := of_decide_eq_true (get (get h (Nat.zero_le 0)) hy)
    simpa only [score60,rootOffer,if_neg big] using z

set_option maxRecDepth 180000
set_option maxHeartbeats 0

theorem scan60_valid : scan60 = true := by decide +kernel
theorem pairs60 : pairCheck offers60 12 = true := by decide +kernel

theorem population60 {H : Nat} (hh : H ≤ 16) :
    (60 : Int)*lo + H*(hi-lo) ≤ -28480 := by
  unfold lo hi
  omega

#print axioms scan60_valid
#print axioms pairs60
#print axioms population60
end Ceiling
end Erdos151.Order67.G11.Sixteen
