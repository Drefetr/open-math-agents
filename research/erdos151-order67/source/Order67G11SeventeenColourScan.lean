import Order67G11SharpScan

/-! A colourable counterexample would need degree sum at least 1272 when
bare edges are counted twice. Use only the smaller link bounds here. -/
namespace Erdos151.Order67.G11.Seventeen
open G12

def colourScore (d b k t m : Nat) : Int :=
  26*((d : Int)+b) +
    4 * allContactAt 67 13 d b t (sharpLow (d-b) k m) +
    3 * highContactAt 67 13 16 d b t +
    31 * ((t : Int)-Int.ofNat (if 6 ≤ b then b else 0)) +
    (if 6 ≤ b then 448 else 0)

def colourProfile (d b k t : Nat) : Bool :=
  if (6 ≤ b ∨ 0 < t → 66-d+k ≤ 59) ∧
      strongContactFloorAt 67 13 d b ≤ stageUpper 13 d b t then
    match linkProfile (d-b) k with
    | none => true
    | some (m,_) => decide (colourScore d b k t m ≤ if 6 ≤ b then 697 else 422)
  else true

def colourScan : Bool :=
  (List.range 14).all fun d =>
    (List.range (d+1)).all fun b =>
      (List.range (d-b+1)).all fun k =>
        (List.range (b+1)).all fun t => colourProfile d b k t

set_option maxRecDepth 180000
set_option maxHeartbeats 0
theorem colourScan_valid : colourScan = true := by decide +kernel

theorem colourScore_le {d b k t m w : Nat}
    (hd : d ≤ 13) (hb : b ≤ d) (hk : k ≤ d-b) (ht : t ≤ b)
    (hq : 6 ≤ b ∨ 0 < t → 66-d+k ≤ 59)
    (prof : linkProfile (d-b) k = some (m,w))
    (cost : strongContactFloorAt 67 13 d b ≤ stageUpper 13 d b t) :
    colourScore d b k t m ≤ if 6 ≤ b then 697 else 422 := by
  have get {z : Nat} {f : Nat → Bool} {i : Nat} (h : (List.range (z+1)).all f = true)
      (hi : i ≤ z) : f i = true :=
    List.all_eq_true.mp h _ (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  have h := get (get (get (get colourScan_valid hd) hb) hk) ht
  simpa only [colourProfile,if_pos (And.intro hq cost),prof,decide_eq_true_eq] using h

#print axioms colourScore_le
end Erdos151.Order67.G11.Seventeen
