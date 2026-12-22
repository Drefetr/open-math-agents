import Order67G11TriplePairs
import Order67G11TenPairs

/-! The eleven-heavy schedule keeps the clipped-lam charges of the ten
heavy case and additionally prices pairs between an active hit root and
a vertex of bare degree at least twelve. -/
namespace Erdos151.Order67.G11.Eleven
open Erdos151.Order67.G11.Pure
open Triple (refundAt)

structure Schedule where
  cut126 : Nat
  cut128 : Nat
  stage : Nat
  lam4 : Nat
  lam5 : Nat
  lam6 : Nat
  limitRate : Nat

def rate (a h k6 t : Nat) : Nat :=
  if t = 4 then a else if t = 5 then h else if t = 6 then k6 else 0

def units (s t : Nat) : Nat :=
  if s = 1 then (if t = 4 then 4 else if t = 5 then 5 else if t = 6 then 2 else 0)
  else if s = 2 then (if t = 5 then 5 else if t = 6 then 4 else 0)
  else 0

def threshold (s t : Nat) : Nat := if s = 1 ∧ t = 4 then 3 else 4

def bill (s a h k6 lim : Nat) (f : Bool) (j b t c u : Nat) : Nat :=
  (if pureRow f j b ∧ b = 10 ∧ 0 < units s t ∧ 6 ≤ c ∧ c-u ≤ threshold s t then
    2*rate a h k6 t
  else 0) +
  (if f = true ∧ b = 5 ∧ j = 3 ∧ t = 3 ∧ 12 ≤ c then 2*lim else 0)

def Schedule.bonus (P : Schedule) (L : Band.System) (f : Bool) (d b t : Nat) : Nat :=
  (if pureRow f (idx f d b) b ∧ b = 10 then
    if P.stage = 1 ∧ t ≤ 3 then 2*(entry L f d b t).q.clipped
    else
      let n := units P.stage t
      let count := if P.stage = 1 ∧ P.cut128 = 5 ∧ t = 6 then 2*n else n
      2*(count*rate P.lam4 P.lam5 P.lam6 t)
  else 0) +
  (if f = true ∧ d = 13 ∧ b = 5 ∧ t = 3 then 6*P.limitRate else 0)

def checkPairs (L : Band.System) (R : Rebate) (rho s a h k6 lim : Nat) : Bool :=
  Triple.checkPairs L R rho &&
  indexed fun f j b t =>
    let p := L.rates f j b t
    decide (pureRow f j b → b = 10 → units s t * rate a h k6 t ≤ p.q.clipped) &&
    indexed fun g k c u =>
      let q := L.rates g k c u
      let extra := bill s a h k6 lim f j b t c u + bill s a h k6 lim g k c u b t
      if extra = 0 then true else
        decide (Pure.owed L f p (refundAt R b t) b c u (upperD g k c) +
          Pure.owed L g q (refundAt R c u) c b t (upperD f j b) +
          Int.ofNat extra ≤ Band.price p c + Band.price q b)

variable {rho s a h k6 lim : Nat} {L : Band.System} {R : Rebate} {d b t e c u : Nat}

theorem base (ok : checkPairs L R rho s a h k6 lim = true) :
    Triple.checkPairs L R rho = true := (Bool.and_eq_true_iff.mp ok).1

theorem cap (ok : checkPairs L R rho s a h k6 lim = true) (f : Bool)
    (hd : d ≤ 13) (hb : b ≤ d) (ht : t ≤ b) :
    pureRow f (idx f d b) b → b = 10 → units s t * rate a h k6 t ≤ (entry L f d b t).q.clipped :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp
    (indexed_sound (Bool.and_eq_true_iff.mp ok).2 f hd hb ht)).1

theorem pair_le (ok : checkPairs L R rho s a h k6 lim = true) (f g : Bool)
    (hd : d ≤ 13) (hb : b ≤ d) (ht : t ≤ b)
    (he : e ≤ 13) (hc : c ≤ e) (hu : u ≤ c) :
    let p := entry L f d b t
    let q := entry L g e c u
    Pure.owed L f p (refundAt R b t) b c u e + Pure.owed L g q (refundAt R c u) c b t d +
      Int.ofNat (bill s a h k6 lim f (idx f d b) b t c u +
        bill s a h k6 lim g (idx g e c) c u b t) ≤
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

end Erdos151.Order67.G11.Eleven
