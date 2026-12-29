import Init

/-! Safe traces after edge erasure, mark accounting and the finite numerical
    part of the incidence bound. No graph enumeration or Ramsey oracle. -/
namespace Erdos151.RamseyRelative.Trim98

section Erasure

variable {E : Type}
-- A clause is the predicate on edges given by a triangle. A trace selects
-- exactly the edges with both ends in the chosen vertex set, even after edits.
def Intact (g t : E → Prop) : Prop := ∀ e, t e → g e

def Supported (ts : (E → Prop) → Prop) (g : E → Prop) (e : E) : Prop :=
  ∃ t, ts t ∧ t e ∧ Intact g t

def Safe (ts : (E → Prop) → Prop) (g sel : E → Prop) : Prop :=
  (∀ e, sel e → g e → Supported ts g e) ∧
  (∀ t, ts t → Intact g t → ¬ Intact sel t)

/-- Erase positives. Every touched intact triangle has both signs.
    All assigned edges were supported, and signs are disjoint. -/
theorem peel {ts : (E → Prop) → Prop} {g pos neg sel : E → Prop}
    (old : ∀ e, pos e → Supported ts g e)
    (disj : ∀ e, neg e → ¬ pos e)
    (split : ∀ t, ts t → Intact g t →
      (∃ e, t e ∧ (pos e ∨ neg e)) →
      (∃ e, t e ∧ pos e) ∧ (∃ e, t e ∧ neg e))
    (safe : Safe ts (fun e => g e ∧ ¬ pos e) sel) : Safe ts g sel := by
  constructor
  · intro e he hg
    by_cases hp : pos e
    · exact old e hp
    obtain ⟨t, ht, hem, hall⟩ := safe.1 e he ⟨hg, hp⟩
    exact ⟨t, ht, hem, fun f hf => (hall f hf).1⟩
  · intro t ht hall hsel
    by_cases touch : ∃ e, t e ∧ (pos e ∨ neg e)
    · obtain ⟨f, hf, hn⟩ := (split t ht hall touch).2
      obtain ⟨u, hu, hfu, live⟩ := safe.1 f (hsel f hf) ⟨hall f hf, disj f hn⟩
      obtain ⟨p, hpu, hp⟩ :=
        (split u hu (fun e he => (live e he).1) ⟨f, hfu, Or.inr hn⟩).1
      exact (live p hpu).2 hp
    · exact safe.2 t ht (fun e he => ⟨hall e he,
        fun hp => touch ⟨e, he, Or.inl hp⟩⟩) hsel

end Erasure

/-- Double counting the original marks meeting D and the surviving copies.
    'lost' counts old-old demotions in addition to marks meeting D. -/
theorem ledger (d j σ heavy s bonus meet lost old host output : Nat)
    (degree : 5*d + σ + bonus ≤ 2*meet)
    (before : host = meet + lost + old)
    (after : output + s*heavy ≤ old + (j+1)*σ)
    (minimal : host ≤ output) :
    5*d + bonus + 2*lost + 2*(s*heavy) ≤ (2*j+1)*σ := by
  rw [Nat.add_mul, Nat.one_mul] at after
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  omega

/-- 'cost' counts removed original marks up to the peeled single-root graph.
    Deleting old vertices and peeling again may remove marks and root spokes.
    A copy deletion debit and further last-support losses are included in 'trim'. -/
theorem budget (j k k' cost drop trim host single reduced output : Nat)
    (before : host = cost + single)
    (middle : single = drop + reduced)
    (after : output + trim ≤ reduced + j*k')
    (minimal : host ≤ output) (le : k' ≤ k) :
    cost + drop + j*(k-k') + trim ≤ j*k := by
  have h := congrArg (fun z => j*z) (Nat.sub_add_cancel le)
  rw [Nat.mul_add] at h
  omega

/-- The numerical projection in Density.md. -/
def price : List Nat :=
  [0, 5, 10, 14, 17, 21, 24, 28, 31, 34, 38, 41, 45, 48, 51, 55, 58]

def q (d : Nat) : Nat := (d-1)*(d-1)/4 + 1
def row (a : Nat) : Bool :=
  let m := price[a]! - 1
  let h := a - m/5
  let top := 2*m - 6*a - h
  decide (0 < h ∧ m ≤ price[a-1]! + 3 ∧ 7 ≤ top ∧
          7*a + 3*h + q top + 4 < 3*m)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem density_rows : (List.range 14).all (fun i => row (i+3)) = true := by
  decide +kernel

/-- For three active rows the one-contact test rules out three nines.
    For any other split the maximum or the small row test is enough. -/
theorem three_rows (a b c k : Nat) (sum : k = a+b+c)
    (ord : a ≤ b ∧ b ≤ c) (copy : 45+c ≤ 2*k)
    (nine : a ≤ 9 → 45+10 ≤ 2*k) : 28 ≤ k := by
  omega

theorem four_rows (a b c d k : Nat) (sum : k = a+b+c+d)
    (ord : a ≤ b ∧ b ≤ c ∧ c ≤ d)
    (small : a ≤ 7 → 41+20 ≤ 2*k) : 31 ≤ k := by
  omega

#print axioms peel
#print axioms ledger
#print axioms budget
#print axioms density_rows
#print axioms three_rows
#print axioms four_rows

end Erdos151.RamseyRelative.Trim98
