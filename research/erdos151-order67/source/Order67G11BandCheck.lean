import Order67G11Packed
import Order67G11FlagTests

/-! Three prices on bare neighbours, according to bare degree below six,
six to ten, or at least eleven. The two orientations are compared together.
One more coefficient prices contact paths with both ends in the last class. -/
namespace Erdos151.Order67.G11.Band

structure Rate where
  q : Quote
  upperX : Int
  extra : Nat
  deriving Inhabited

abbrev Rates := Bool → Nat → Nat → Nat → Rate

structure System where
  mu : Nat
  nu : Nat
  rates : Rates
  prices : Bool → MarkLedger

def slots (f : Bool) (b : Nat) : Nat :=
  if b = 5 then 3 else if !f && 6 ≤ b && b < 13 then 1 else 0

def slot (f : Bool) (d b : Nat) : Nat :=
  if b = 5 then d-10 else if !f && 6 ≤ b && b < 13 && d == 13 then 1 else 0

def System.atRoot (L : System) (f : Bool) (d b t : Nat) : Rate :=
  L.rates f (slot f d b) b t

def every (L : System) (p : Bool → Nat → Nat → Rate → Bool) : Bool :=
  [false,true].all fun f =>
    (List.range 14).all fun b =>
      (List.range (b+1)).all fun t =>
        (List.range (slots f b + 1)).all fun i => p f b t (L.rates f i b t)

theorem every_sound {L : System} {p : Bool → Nat → Nat → Rate → Bool}
    (ok : every L p = true) (f : Bool) {d b t : Nat}
    (hd : d ≤ 13) (hb : b ≤ d) (ht : t ≤ b) : p f b t (L.atRoot f d b t) = true := by
  have hi : slot f d b ≤ slots f b := by
    by_cases h : b = 5
    · simp only [slot,slots,h,if_true]; omega
    · simp only [slot,slots,h,if_false]
      split
      · next hh =>
        have e := (Bool.and_eq_true_iff.mp hh).1
        exact Nat.le_of_eq (if_pos e).symm
      · exact Nat.zero_le _
  exact checked_entry (checked_entry (checked_entry
    (List.all_eq_true.mp ok f (by cases f <;> simp)) (Nat.le_trans hb hd)) ht) hi

def price (p : Rate) (b : Nat) : Int :=
  mixedPaid p.q b + if 11 ≤ b then p.upperX - p.q.upperH else 0

def rateOwed (L : System) (f : Bool) (p : Rate) (b c u : Nat) : Int :=
  mixedOwed p.q b c u + (if f then (L.nu : Int) else 0)*Int.ofNat (2*(c-1))

def heavyFee (L : System) (b : Nat) : Nat := if 11 ≤ b then L.mu else 0

def pairs (L : System) : Bool :=
  every L fun f b t p =>
    decide (heavyFee L b ≤ p.q.raw) &&
    every L fun g c u q =>
      decide (rateOwed L f p b c u + rateOwed L g q c b t ≤ price p c + price q b)

theorem pair_bound {L : System} (ok : pairs L = true) (f g : Bool) {d b t e c u : Nat}
    (hd : d ≤ 13) (hb : b ≤ d) (ht : t ≤ b)
    (he : e ≤ 13) (hc : c ≤ e) (hu : u ≤ c) :
    let p := L.atRoot f d b t
    let q := L.atRoot g e c u
    rateOwed L f p b c u + rateOwed L g q c b t ≤ price p c + price q b :=
  of_decide_eq_true (every_sound (Bool.and_eq_true_iff.mp (every_sound ok f hd hb ht)).2 g he hc hu)

theorem fee_bound {L : System} (ok : pairs L = true) (f : Bool) {d b t : Nat}
    (hd : d ≤ 13) (hb : b ≤ d) (ht : t ≤ b) :
    heavyFee L b ≤ (L.atRoot f d b t).q.raw :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (every_sound ok f hd hb ht)).1

/- The same 378 linear inequalities have to hold for every marked row.
First compare the two packed vectors, then project to any required digit. -/
section Marks
open Packed

def allZ (i : Nat) := i/14
def allW (i : Nat) := i/14-2*(i%14)
def allP (P : MarkLedger) (i : Nat) := P (i/14) (i%14)
def limit : Nat := 2^44

def cover (a c : Nat) (m : Int) (P : MarkLedger) : Bool :=
  decide (a*26 + c*26 + (-m).toNat < unit ∧ m.toNat + limit < unit) &&
  leTest 378 (a * pack 378 allZ + c * pack 378 allW + (-m).toNat * pack 378 (fun _ => 1))
    (m.toNat * pack 378 (fun _ => 1) + pack 378 (allP P))

def bounded (P : MarkLedger) : Bool :=
  (List.range 378).all fun i => decide (allP P i ≤ limit)

theorem cover_sound {a c : Nat} {m : Int} {P : MarkLedger} {z t : Nat}
    (ok : cover a c m P = true) (small : bounded P = true) (hz : z ≤ 26) (ht : t ≤ 13) :
    a*(z : Int) + c*Int.ofNat (z-2*t) ≤ m + Int.ofNat (P z t) := by
  obtain ⟨bd,cmp⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨l,r⟩ := of_decide_eq_true bd
  let f i := a*allZ i + c*allW i + (-m).toNat
  let g i := m.toNat + allP P i
  have h1 (i : Nat) (hi : i < 378) : f i < unit := by
    apply Nat.lt_of_le_of_lt _ l
    apply Nat.add_le_add _ (Nat.le_refl _)
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by unfold allZ; omega))
      (Nat.mul_le_mul_left _ (by unfold allW; omega))
  have h2 (i : Nat) (hi : i < 378) : g i < unit :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (of_decide_eq_true
      (List.all_eq_true.mp small i (List.mem_range.mpr hi))) _) r
  have packed : leTest 378 (pack 378 f) (pack 378 g) = true := by
    unfold f g
    rw [pack_add,pack_add,pack_mul _ a,pack_mul _ c,pack_const _ (-m).toNat,pack_add,pack_const _ m.toNat]
    exact cmp
  have h := le_sound 378 f g h1 h2 packed (14*z+t) (by omega)
  simp only [f,g,allZ,allW,allP,show (14*z+t)/14=z by omega,show (14*z+t)%14=t by omega] at h
  rw [Int.ofNat_eq_natCast,Int.ofNat_eq_natCast,← Int.natCast_mul,← Int.natCast_mul]
  omega

def allowance (p : Rate) (f g : Bool) : Int :=
  p.q.marked + Int.ofNat (if f && !g then p.extra else 0)

def marks (L : System) : Bool :=
  [false,true].all fun g =>
    bounded (L.prices g) && every L fun f _ _ p =>
      cover p.q.raw p.q.clipped (allowance p f g) (L.prices g)

theorem mark_bound {L : System} (ok : marks L = true) (f g : Bool)
    {d b t z u : Nat} (hd : d ≤ 13) (hb : b ≤ d) (ht : t ≤ b)
    (hz : z ≤ 26) (hu : u ≤ 13) :
    let p := L.atRoot f d b t
    p.q.raw*(z : Int) + p.q.clipped*Int.ofNat (z-2*u) ≤
      allowance p f g + Int.ofNat (L.prices g z u) := by
  obtain ⟨small,check⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok g (by cases g <;> simp))
  exact cover_sound (every_sound check f hd hb ht) small hz hu

end Marks

#print axioms pair_bound
#print axioms mark_bound
end Erdos151.Order67.G11.Band
