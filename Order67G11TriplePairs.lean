import Order67G11PureCheck

/-! A rebate on an arbitrary high row pays only for low outsiders.
A common rate funds reverse excess when the marked degree is at least
five. Such rows have bare degree at most eight and cannot be pure. -/
namespace Erdos151.Order67.G11.Triple
open Erdos151.Order67.G11.Pure

def refundAt (R : Rebate) (b t : Nat) : Nat :=
  if 6 ≤ b then R.beta b t else 0

def checkPairs (L : Band.System) (R : Rebate) (rho : Nat) : Bool :=
  indexed fun f j b t =>
    let p := L.rates f j b t
    let a := refundAt R b t
    decide (Band.heavyFee L b ≤ p.q.raw ∧ a ≤ R.cap ∧ (b < 6 → R.cap ≤ p.q.clipped) ∧
      (b ≤ 8 → pureRow f j b ≠ true → rho ≤ p.q.raw + p.q.clipped)) &&
    indexed fun g k c u =>
      let q := L.rates g k c u
      let w := refundAt R c u
      decide (Pure.owed L f p a b c u (upperD g k c) + Pure.owed L g q w c b t (upperD f j b) ≤
        Band.price p c + Band.price q b)

variable {rho : Nat} {L : Band.System} {R : Rebate} {d b t e c u : Nat}

theorem caps (ok : checkPairs L R rho = true) (f : Bool)
    (hd : d ≤ 13) (hb : b ≤ d) (ht : t ≤ b) :
    Band.heavyFee L b ≤ (entry L f d b t).q.raw ∧ refundAt R b t ≤ R.cap ∧
    (b < 6 → R.cap ≤ (entry L f d b t).q.clipped) ∧
    (5 ≤ d-b → rho ≤ (entry L f d b t).q.raw + (entry L f d b t).q.clipped) := by
  obtain ⟨fee,reb,cap,bound⟩ := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (indexed_sound ok f hd hb ht)).1
  refine ⟨fee,reb,cap,fun h => bound (by omega) ?_⟩
  intro e
  have := only_pure f hd hb e
  omega

theorem pair_le (ok : checkPairs L R rho = true) (f g : Bool)
    (hd : d ≤ 13) (hb : b ≤ d) (ht : t ≤ b)
    (he : e ≤ 13) (hc : c ≤ e) (hu : u ≤ c) :
    let p := entry L f d b t
    let q := entry L g e c u
    Pure.owed L f p (refundAt R b t) b c u e + Pure.owed L g q (refundAt R c u) c b t d ≤
      Band.price p c + Band.price q b := by
  intro p q
  have h := of_decide_eq_true
    (indexed_sound (Bool.and_eq_true_iff.mp (indexed_sound ok f hd hb ht)).2 g he hc hu)
  refine Int.le_trans (Int.add_le_add ?_ ?_) h
  · exact Int.add_le_add (Int.le_refl _) (Int.ofNat_le.mpr (Nat.mul_le_mul_left _
      (Nat.sub_le_sub_right (degree_le g he hc) u)))
  · exact Int.add_le_add (Int.le_refl _) (Int.ofNat_le.mpr (Nat.mul_le_mul_left _
      (Nat.sub_le_sub_right (degree_le f hd hb) t)))

#print axioms caps
#print axioms pair_le
end Erdos151.Order67.G11.Triple
