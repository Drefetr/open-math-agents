import Order67G11TriplePairs

/-! At a pure ten-spoke root with four or five high spokes, a
shortfall in the clipped margin forces several high neighbours
with few low spokes. Price each such incidence at the source. -/
namespace Erdos151.Order67.G11.Eight
open Erdos151.Order67.G11.Pure
open Triple (refundAt)

def rate (a b t : Nat) := if t = 4 then a else if t = 5 then b else 0

def bill (a h : Nat) (f : Bool) (j b t c u : Nat) :=
  if pureRow f j b ∧ b = 10 ∧ 6 ≤ c ∧ c-u ≤ 4 then 2*rate a h t else 0

def top (f : Bool) (j b t : Nat) (p : Band.Rate) (a h : Nat) : Nat :=
  if pureRow f j b ∧ b = 10 then
    if t ≤ 3 then 2*p.q.clipped else 2*((8-t)*rate a h t)
  else 0

def checkPairs (L : Band.System) (R : Rebate) (rho a h : Nat) : Bool :=
  Triple.checkPairs L R rho &&
  indexed fun f j b t =>
    let p := L.rates f j b t
    decide (pureRow f j b → b = 10 → (8-t)*rate a h t ≤ p.q.clipped) &&
    indexed fun g k c u =>
      let q := L.rates g k c u
      let extra := bill a h f j b t c u + bill a h g k c u b t
      if extra = 0 then true else
        decide (Pure.owed L f p (refundAt R b t) b c u (upperD g k c) +
          Pure.owed L g q (refundAt R c u) c b t (upperD f j b) +
          Int.ofNat extra ≤ Band.price p c + Band.price q b)

variable {rho a h : Nat} {L : Band.System} {R : Rebate} {d b t e c u : Nat}

theorem base (ok : checkPairs L R rho a h = true) :
    Triple.checkPairs L R rho = true := (Bool.and_eq_true_iff.mp ok).1

theorem cap (ok : checkPairs L R rho a h = true) (f : Bool)
    (hd : d ≤ 13) (hb : b ≤ d) (ht : t ≤ b) :
    pureRow f (idx f d b) b → b = 10 → (8-t)*rate a h t ≤ (entry L f d b t).q.clipped :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp
    (indexed_sound (Bool.and_eq_true_iff.mp ok).2 f hd hb ht)).1

theorem pair_le (ok : checkPairs L R rho a h = true) (f g : Bool)
    (hd : d ≤ 13) (hb : b ≤ d) (ht : t ≤ b)
    (he : e ≤ 13) (hc : c ≤ e) (hu : u ≤ c) :
    let p := entry L f d b t
    let q := entry L g e c u
    Pure.owed L f p (refundAt R b t) b c u e + Pure.owed L g q (refundAt R c u) c b t d +
      Int.ofNat (bill a h f (idx f d b) b t c u + bill a h g (idx g e c) c u b t) ≤
        Band.price p c + Band.price q b := by
  intro p q
  have pair := indexed_sound (Bool.and_eq_true_iff.mp
    (indexed_sound (Bool.and_eq_true_iff.mp ok).2 f hd hb ht)).2 g he hc hu
  dsimp only at pair
  split at pair
  · next z =>
    rw [z]
    simpa using
      Triple.pair_le (base ok) f g hd hb ht he hc hu
  have pay := of_decide_eq_true pair
  refine Int.le_trans (Int.add_le_add (Int.add_le_add ?_ ?_) (Int.le_refl _)) pay
  · exact Int.add_le_add (Int.le_refl _) (Int.ofNat_le.mpr (Nat.mul_le_mul_left _
      (Nat.sub_le_sub_right (degree_le g he hc) u)))
  · exact Int.add_le_add (Int.le_refl _) (Int.ofNat_le.mpr (Nat.mul_le_mul_left _
      (Nat.sub_le_sub_right (degree_le f hd hb) t)))

#print axioms pair_le
end Erdos151.Order67.G11.Eight
