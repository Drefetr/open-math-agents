import Order67G11BandScan

/-! Refine a high row according to whether every incident edge is bare.
At an unflagged high vertex the second slot now means d = b. The first
slot at b = 13 is already pure. All marked prices use the old domains. -/
namespace Erdos151.Order67.G11.Pure

structure Rebate where
  cap : Nat
  beta : Nat → Nat → Nat

def idx (f : Bool) (d b : Nat) : Nat :=
  if b = 5 then d-10 else if !f && 6 ≤ b && b < 13 && d == b then 1 else 0

def pureRow (f : Bool) (j b : Nat) : Bool :=
  !f && 6 ≤ b && (b == 13 || j == 1)

def upperD (f : Bool) (j b : Nat) : Nat :=
  if b = 5 then j+10 else if pureRow f j b then b else 13

def refund (R : Rebate) (f : Bool) (j b t : Nat) : Nat :=
  if pureRow f j b then R.beta b t else 0

def entry (L : Band.System) (f : Bool) (d b t : Nat) : Band.Rate :=
  L.rates f (idx f d b) b t

def rebateAt (R : Rebate) (f : Bool) (d b t : Nat) : Nat :=
  refund R f (idx f d b) b t

def charge (L : Band.System) (R : Rebate) (f : Bool) (d b t ell : Nat) : Int :=
  let p := entry L f d b t
  rootQuote p.q 23 d b t ell +
    (Int.ofNat (if f then (d-b-8)*p.extra else 0) + Band.coverChange L p b t +
      (if f then (L.nu : Int)*(Int.ofNat (8*(2*b+(d-b)-8)+22*(d-b-8)) - ell) else 0)) -
    Int.ofNat (rebateAt R f d b t * (4*(44-(b-t))))

theorem idx_le (f : Bool) {d b : Nat} (hd : d ≤ 13) : idx f d b ≤ Band.slots f b := by
  by_cases h : b = 5
  · simp only [idx,Band.slots,h,if_true]; omega
  · simp only [idx,Band.slots,h,if_false]
    split
    · next hh =>
      have e := (Bool.and_eq_true_iff.mp hh).1
      exact Nat.le_of_eq (if_pos e).symm
    · exact Nat.zero_le _

theorem only_pure (f : Bool) {d b : Nat} (hd : d ≤ 13) (hb : b ≤ d)
    (h : pureRow f (idx f d b) b = true) : 6 ≤ b ∧ d = b := by
  simp only [pureRow,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  refine ⟨h.1.2,?_⟩
  unfold idx at h
  split at h
  · omega
  · split at h
    · next e =>
      exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp e).2
    · omega

theorem degree_le (f : Bool) {d b : Nat} (hd : d ≤ 13) (hb : b ≤ d) :
    d ≤ upperD f (idx f d b) b := by
  unfold upperD
  split
  · next h => simp only [idx,h,if_true]; omega
  · split
    · next h => exact Nat.le_of_eq (only_pure f hd hb h).2
    · exact hd

def indexed (P : Bool → Nat → Nat → Nat → Bool) : Bool :=
  [false,true].all fun f =>
    (List.range 14).all fun b =>
      (List.range (b+1)).all fun t =>
        (List.range (Band.slots f b + 1)).all fun j => P f j b t

theorem indexed_sound {P : Bool → Nat → Nat → Nat → Bool}
    (ok : indexed P = true) (f : Bool) {d b t : Nat}
    (hd : d ≤ 13) (hb : b ≤ d) (ht : t ≤ b) : P f (idx f d b) b t = true := by
  have h := checked_entry (checked_entry (checked_entry
    (List.all_eq_true.mp ok f (by cases f <;> simp)) (Nat.le_trans hb hd)) ht) (idx_le (b := b) f hd)
  exact h

def owed (L : Band.System) (f : Bool) (p : Band.Rate) (beta b c u D : Nat) : Int :=
  Band.rateOwed L f p b c u + Int.ofNat (2*beta*(D-u))

def checkPairs (L : Band.System) (R : Rebate) : Bool :=
  indexed fun f j b t =>
    let p := L.rates f j b t
    let a := refund R f j b t
    decide (Band.heavyFee L b ≤ p.q.raw ∧ a ≤ R.cap ∧ (b < 6 → R.cap ≤ p.q.clipped)) &&
    indexed fun g k c u =>
      let q := L.rates g k c u
      let w := refund R g k c u
      decide (owed L f p a b c u (upperD g k c) + owed L g q w c b t (upperD f j b) ≤
        Band.price p c + Band.price q b)

variable {L : Band.System} {R : Rebate} {d b t e c u : Nat}

theorem caps (ok : checkPairs L R = true) (f : Bool)
    (hd : d ≤ 13) (hb : b ≤ d) (ht : t ≤ b) :
    Band.heavyFee L b ≤ (entry L f d b t).q.raw ∧ rebateAt R f d b t ≤ R.cap ∧
    (b < 6 → R.cap ≤ (entry L f d b t).q.clipped) :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (indexed_sound ok f hd hb ht)).1

theorem pair_le (ok : checkPairs L R = true) (f g : Bool)
    (hd : d ≤ 13) (hb : b ≤ d) (ht : t ≤ b)
    (he : e ≤ 13) (hc : c ≤ e) (hu : u ≤ c) :
    let p := entry L f d b t
    let q := entry L g e c u
    owed L f p (rebateAt R f d b t) b c u e + owed L g q (rebateAt R g e c u) c b t d ≤
      Band.price p c + Band.price q b := by
  intro p q
  have h := of_decide_eq_true
    (indexed_sound (Bool.and_eq_true_iff.mp (indexed_sound ok f hd hb ht)).2 g he hc hu)
  refine Int.le_trans (Int.add_le_add ?_ ?_) h
  · exact Int.add_le_add (Int.le_refl _) (Int.ofNat_le.mpr (Nat.mul_le_mul_left _
      (Nat.sub_le_sub_right (degree_le g he hc) u)))
  · exact Int.add_le_add (Int.le_refl _) (Int.ofNat_le.mpr (Nat.mul_le_mul_left _
      (Nat.sub_le_sub_right (degree_le f hd hb) t)))

theorem mark_le (ok : Band.marks L = true) (f g : Bool)
    {z u : Nat} (hd : d ≤ 13) (hb : b ≤ d) (ht : t ≤ b)
    (hz : z ≤ 26) (hu : u ≤ 13) :
    let p := entry L f d b t
    p.q.raw*(z : Int) + p.q.clipped*Int.ofNat (z-2*u) ≤
      Band.allowance p f g + Int.ofNat (L.prices g z u) := by
  obtain ⟨small,check⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok g (by cases g <;> simp))
  have h := checked_entry (checked_entry (checked_entry
    (List.all_eq_true.mp check f (by cases f <;> simp)) (Nat.le_trans hb hd)) ht) (idx_le (b := b) f hd)
  exact Band.cover_sound h small hz hu

#print axioms pair_le
#print axioms mark_le
end Erdos151.Order67.G11.Pure
