import Order67G11Check

/-! Use the full two-anchor estimate for a saturated triangle-free link.
The numerical definitions here do not depend on graph objects. -/
namespace Erdos151.Order67.G11

def fullLow (h k m : Nat) : Nat :=
  if k+3 ≤ h then max m (min ((3*h+1)/2) (2*h-5+(h-3-k)^2)) else m

/-- The two multipliers used at a high root and the two endpoint charges
for its incident bare edges. A low root only contributes to a high endpoint. -/
structure Offer where
  raw : Nat
  clipped : Nat
  upperH : Int
  upperL : Int
  deriving Inhabited

abbrev Offers := Nat → Nat → Offer

def endpoint (Q : Offers) (b t c : Nat) : Int :=
  if 6 ≤ c then (Q b t).upperH else if 6 ≤ b then (Q b t).upperL else 0

def owed (Q : Offers) (b t c u : Nat) : Int :=
  if 6 ≤ b then
    Int.ofNat (2 * ((Q b t).raw * (c-1) + (Q b t).clipped * (c-u)))
  else 0

def pairCheck (Q : Offers) (s : Nat) : Bool :=
  (List.range (s+1)).all fun b =>
    (List.range (b+1)).all fun t =>
      (List.range (s+1)).all fun c =>
        (List.range (c+1)).all fun u =>
          decide (owed Q b t c u + owed Q c u b t ≤ endpoint Q b t c + endpoint Q c u b)

theorem pairCheck_sound {Q : Offers} {s b c t u : Nat}
    (ok : pairCheck Q s = true) (hb : b ≤ s) (ht : t ≤ b) (hc : c ≤ s) (hu : u ≤ c) :
    owed Q b t c u + owed Q c u b t ≤ endpoint Q b t c + endpoint Q c u b := by
  have get {z : Nat} {f : Nat → Bool} {i : Nat} (h : (List.range (z+1)).all f = true)
      (hi : i ≤ z) : f i = true :=
    List.all_eq_true.mp h _ (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  have h := get (get (get (get ok hb) ht) hc) hu
  exact of_decide_eq_true h

def offerTotal (Q : Offers) (b t : Nat) : Int :=
  t * (Q b t).upperH + Int.ofNat (b-t) * (if 6 ≤ b then (Q b t).upperL else 0)

/-- Contact terms before replacing the number r of high marked contacts
by a bound from the interval [0,h]. -/
def rootOffer (Q : Offers) (K s h b t r ell : Nat) : Int :=
  let M := (s+3)*h+(s-7)*r
  offerTotal Q b t + if 6 ≤ b then
    (Q b t).raw * ((M : Int)-ell) +
    (Q b t).clipped * ((M : Int)+4*Int.ofNat (K-1-t-r)-ell)
    else 0

end Erdos151.Order67.G11
