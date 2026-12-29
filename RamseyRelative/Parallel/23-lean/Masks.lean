import Obstruction

/-!
Seven sites after deleting xv. The switch e inserts xu.
All finite checks here use ordinary kernel reduction.
-/

namespace Erdos151.RamseyRelative.Repair
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Direct Site

def edited (e : Bool) : Site → Site → Bool
  | x, y | y, x | y, z | z, y
  | z, v | v, z | y, t | t, y
  | u, v | v, u | v, w | w, v
  | w, t | t, w | t, u | u, t => true
  | x, u | u, x => e
  | _, _ => false

abbrev Link (e : Bool) (a b : Site) : Prop := edited e a b = true

/-- Compare with the old relation only here. Neither graph is defined via Adj. -/
theorem link_edits (e : Bool) (a b : Site) :
    Link e a b ↔
      (Adj a b ∧ ¬ (a = x ∧ b = v ∨ a = v ∧ b = x)) ∨
      (e = true ∧ (a = x ∧ b = u ∨ a = u ∧ b = x)) := by
  cases a <;> cases b <;> cases e <;> decide

theorem link_symm (e : Bool) (a b : Site) : Link e a b → Link e b a := by
  cases a <;> cases b <;> cases e <;> decide

theorem link_irr (e : Bool) (a : Site) : ¬ Link e a a := by
  cases a <;> cases e <;> decide

private theorem all_sites (p : Site → Bool) (ok : sites.labels.all p = true)
    (s : Site) : p s = true :=
  List.all_eq_true.mp ok s (sites.covers s)

theorem link_triangle (e : Bool) : TriangleFreeOn (Link e) (fun _ => True) := by
  have table : ∀ k : Bool, (sites.labels.all fun a => sites.labels.all fun b =>
      sites.labels.all fun c => decide (Link k a b → Link k b c → ¬ Link k c a)) = true := by
    decide +kernel
  intro a b c _ _ _
  change Link e a b → Link e b c → ¬ Link e c a
  exact of_decide_eq_true (all_sites _ (all_sites _ (all_sites _ (table e) a) b) c)

def bits (a b c d f g h : Bool) : Site → Bool
  | x => a
  | y => b
  | z => c
  | u => d
  | v => f
  | w => g
  | t => h

def allowed (e : Bool) (M : Site → Bool) : Bool :=
  sites.labels.all fun a => sites.labels.all fun b =>
    decide (M a = true → M b = true → ¬ Link e a b)

theorem allowed_iff (e : Bool) (M : Site → Bool) :
    allowed e M = true ↔ Independent (Link e) (fun s => M s = true) := by
  constructor
  · intro ok a b
    exact of_decide_eq_true (all_sites _ (all_sites _ ok a) b)
  · intro ind
    exact List.all_eq_true.mpr fun a _ => List.all_eq_true.mpr fun b _ =>
      decide_eq_true (ind a b)

def size (M : Site → Bool) : Nat :=
  sites.labels.foldr (fun a n => (M a).toNat + n) 0

/-- A pair uses a position with a top test. A triple contains a pair
paying a near test. Only one mask can need the lower test. -/
abbrev Pattern (e : Bool) (M : Site → Bool) : Prop :=
  size M ≤ 1 ∨
  (size M = 2 ∧ (M x = true ∨ M z = true ∨ M u = true ∨ M v = true ∨ M w = true)) ∨
  (size M = 3 ∧ ((M x = true ∧ M z = true) ∨ (M x = true ∧ M v = true) ∨
    (M u = true ∧ M w = true))) ∨
  (size M = 4 ∧ e = false ∧ M x = true ∧ M z = true ∧ M u = true ∧ M w = true)

set_option maxHeartbeats 2000000 in
theorem mask_table : ∀ e a b c d f g h : Bool,
    allowed e (bits a b c d f g h) = true → Pattern e (bits a b c d f g h) := by
  decide +kernel

private def sumBit (f : Bool → Nat) : Nat := f false + f true

def census (e : Bool) : Nat :=
  sumBit fun a => sumBit fun b => sumBit fun c => sumBit fun d =>
    sumBit fun f => sumBit fun g => sumBit fun h => (allowed e (bits a b c d f g h)).toNat

set_option maxHeartbeats 2000000 in
theorem mask_counts : census false = 29 ∧ census true = 25 := by decide +kernel

theorem masks {e : Bool} {S : Site → Prop} (ind : Independent (Link e) S) :
    sites.card S ≤ 1 ∨
    (sites.card S = 2 ∧ (S x ∨ S z ∨ S u ∨ S v ∨ S w)) ∨
    (sites.card S = 3 ∧ ((S x ∧ S z) ∨ (S x ∧ S v) ∨ (S u ∧ S w))) ∨
    (sites.card S = 4 ∧ e = false ∧ S x ∧ S z ∧ S u ∧ S w) := by
  classical
  let M : Site → Bool := fun a => decide (S a)
  have eq : bits (M x) (M y) (M z) (M u) (M v) (M w) (M t) = M := by
    funext a
    cases a <;> rfl
  have ok : allowed e M = true := (allowed_iff _ _).mpr (by simpa [M] using ind)
  have rule := mask_table e (M x) (M y) (M z) (M u) (M v) (M w) (M t)
  rw [eq] at rule
  have sz : size M = sites.card S := by
    have val (a : Site) : (M a).toNat = if S a then 1 else 0 := by
      by_cases ha : S a <;> simp [M, ha]
    simp only [size, sites, Enumeration.card, weight, List.foldr_cons, List.foldr_nil, val]
  simpa only [Pattern, sz, M, decide_eq_true_eq] using rule ok

def ExactRank (e : Bool) (k : Nat) : Prop :=
  (∀ S, Independent (Link e) S → sites.card S ≤ k) ∧
  ∃ S, Independent (Link e) S ∧ sites.card S = k

theorem inserted_rank : ExactRank true 3 := by
  constructor
  · intro S ind
    rcases masks ind with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩
    · omega
    · omega
    · omega
    · cases h
  · refine ⟨fun s => s = x ∨ s = z ∨ s = t, ?_, ?_⟩
    · rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) <;> decide
    · simp [sites, Enumeration.card]

theorem deleted_rank : ExactRank false 4 := by
  constructor
  · intro S ind
    rcases masks ind with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · refine ⟨fun s => s = x ∨ s = z ∨ s = u ∨ s = w, ?_, ?_⟩
    · rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide
    · simp [sites, Enumeration.card]

end Erdos151.RamseyRelative.Repair
