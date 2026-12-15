import Order67G11SharpCheck

/-! A single clipped score for the two terminal orders. The marked incidence
price in the high-root sum is a parameter. Eligibility always uses the full
pointwise upper bound on a root, independently of the aggregate correction. -/
namespace Erdos151.Order67.G11
open G12 Generalisation12.Luna

def stageUpper (s d b t : Nat) : Nat := 2 * (4*(b-t)+(s-1)*t+(s-2)*(d-b))

def stageScore (n s c : Nat) (p : Table) (a : Top) (d b k t m y : Nat) : Int :=
  let h := d-b
  a.deletion * deletionTerm n d h k (tailBound h k) y p.j (p.price (n-1-d+k)) +
    a.charge * allContactAt n s d b t (sharpLow h k m) + a.high * highContactAt n s c d b t +
    a.incidence * ((t : Int) - Int.ofNat (if 6 ≤ b then b else 0)) +
    a.balance * ((k : Int) - y)

def stageRow (n s c : Nat) (p : Table) (a : Top) (d b k t : Nat) : Bool :=
  if p.supports (n-1-d+k) = true ∧ strongContactFloorAt n s d b ≤ stageUpper s d b t then
    match linkProfile (d-b) k with
    | none => true
    | some (m,_) => (List.range (d-b+1)).all fun y =>
      decide (stageScore n s c p a d b k t m y ≤ if 6 ≤ b then a.hi else a.lo)
  else true

def stageScan (n s c : Nat) (p : Table) (a : Top) : Bool :=
  (List.range (s+1)).all fun d =>
    (List.range (d+1)).all fun b =>
      (List.range (d-b+1)).all fun k =>
        (List.range (b+1)).all fun t => stageRow n s c p a d b k t

def stageTotal (n : Nat) (a : Top) (H : Nat) : Int :=
  n * a.lo + H * (a.hi-a.lo) +
    4 * Int.ofNat (H*(H-1)) * ((a.charge : Int) + a.high)

def stageValid (n s c : Nat) (p : Table) (a : Top) (K : Nat) : Bool :=
  decide (p.j ≤ 100 ∧ s ≤ 13 ∧ 2 * a.high ≤ 4 * a.charge) && stageScan n s c p a &&
    (List.range (K+1)).all fun H => decide (stageTotal n a H < 0)

theorem stage_local {p : Table} {a : Top} {n s c d b k t m w y : Nat}
    (scan : stageScan n s c p a = true) (hd : d ≤ s) (hb : b ≤ d) (hk : k ≤ d-b)
    (ht : t ≤ b) (hy : y ≤ d-b)
    (hq : p.supports (n-1-d+k) = true) (prof : linkProfile (d-b) k = some (m,w))
    (legal : strongContactFloorAt n s d b ≤ stageUpper s d b t) :
    stageScore n s c p a d b k t m y ≤ if 6 ≤ b then a.hi else a.lo := by
  have get {z : Nat} {f : Nat → Bool} {i : Nat} (h : (List.range (z+1)).all f = true)
      (hi : i ≤ z) : f i = true :=
    List.all_eq_true.mp h _ (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  have h := get (get (get (get scan hd) hb) hk) ht
  simp only [stageRow,if_pos (And.intro hq legal),prof] at h
  exact of_decide_eq_true (get h hy)

theorem stage_global {p : Table} {a : Top} {n s c K H : Nat}
    (ok : stageValid n s c p a K = true) (hc : H ≤ K) : stageTotal n a H < 0 :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 H
    (List.mem_range.mpr (Nat.lt_succ_of_le hc)))

end Erdos151.Order67.G11
