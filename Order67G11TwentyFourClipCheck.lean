import Order67G11TwentyFourClipData
import Order67G11PureCheck

/-! Verify the signed clipped contribution at every marked incidence.
The negative part moves to the payment side before packing, and both
sides are bounded below the guard bit. -/
namespace Erdos151.Order67.G11.TwentyFour.Clip
open Packed Band
open Erdos151.Order67.G11.Pure (entry idx idx_le)

def twice (i : Nat) : Nat := 2*(i%14)

def cover (a c : Nat) (m : Int) (P : MarkLedger) : Bool :=
  decide (a*26 + c*26 + (-m).toNat < unit ∧ m.toNat + limit + c*26 < unit) &&
  leTest 378 (a * pack 378 allZ + c * pack 378 allZ + (-m).toNat * pack 378 (fun _ => 1))
    (m.toNat * pack 378 (fun _ => 1) + pack 378 (allP P) + c * pack 378 twice)

theorem cover_sound {a c : Nat} {m : Int} {P : MarkLedger} {z t : Nat}
    (ok : cover a c m P = true) (small : bounded P = true) (hz : z ≤ 26) (ht : t ≤ 13) :
    a*(z : Int) + c*((z : Int)-2*t) ≤ m + Int.ofNat (P z t) := by
  obtain ⟨bd,cmp⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨l,r⟩ := of_decide_eq_true bd
  let f i := a*allZ i + c*allZ i + (-m).toNat
  let g i := m.toNat + allP P i + c*twice i
  have h1 (i : Nat) (hi : i < 378) : f i < unit := by
    apply Nat.lt_of_le_of_lt _ l
    apply Nat.add_le_add _ (Nat.le_refl _)
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by unfold allZ; omega))
      (Nat.mul_le_mul_left _ (by unfold allZ; omega))
  have h2 (i : Nat) (hi : i < 378) : g i < unit :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_left (of_decide_eq_true
      (List.all_eq_true.mp small i (List.mem_range.mpr hi))) _) (Nat.mul_le_mul_left _ (by unfold twice; omega))) r
  have packed : leTest 378 (pack 378 f) (pack 378 g) = true := by
    unfold f g
    rw [pack_add,pack_add,pack_mul _ a,pack_mul _ c,pack_const _ (-m).toNat,pack_add,pack_add,pack_const _ m.toNat,pack_mul _ c]
    exact cmp
  have h := le_sound 378 f g h1 h2 packed (14*z+t) (by omega)
  simp only [f,g,allZ,twice,allP,show (14*z+t)/14=z by omega,show (14*z+t)%14=t by omega] at h
  rw [Int.mul_sub,← Int.natCast_mul,← Int.natCast_mul,show (2 : Int)*t = ↑(2*t) by simp,← Int.natCast_mul,Int.ofNat_eq_natCast]
  omega

def marks (L : System) : Bool :=
  [false,true].all fun g =>
    bounded (L.prices g) && every L fun f _ _ p =>
      cover p.q.raw p.q.clipped (allowance p f g) (L.prices g)

theorem mark_le {L : System} {d b t : Nat} (ok : marks L = true) (f g : Bool)
    {z u : Nat} (hd : d ≤ 13) (hb : b ≤ d) (ht : t ≤ b)
    (hz : z ≤ 26) (hu : u ≤ 13) :
    let p := entry L f d b t
    p.q.raw*(z : Int) + p.q.clipped*((z : Int)-2*u) ≤
      Band.allowance p f g + Int.ofNat (L.prices g z u) := by
  obtain ⟨small,check⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok g (by cases g <;> simp))
  have h := checked_entry (checked_entry (checked_entry
    (List.all_eq_true.mp check f (by cases f <;> simp)) (Nat.le_trans hb hd)) ht) (idx_le (b := b) f hd)
  exact cover_sound h small hz hu

#print axioms mark_le
end Erdos151.Order67.G11.TwentyFour.Clip
