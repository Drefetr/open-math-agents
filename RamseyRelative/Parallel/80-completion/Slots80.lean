prelude
import Init.RCases
import Init.ByCases
import Init.Data.List.Lemmas
import Init.Data.Nat.Lemmas

/-!
# Covering Boolean words by slot traces

Each trace uses `none` for an unrestricted slot and `some b` for a slot
fixed to b. The cover can overlap. A list of distinct traces gives the
bound on distinct traces directly.
-/

namespace RamseyRelative.Slots80

abbrev Trace := List (Option Bool)

def Fits : Trace → List Bool → Prop
  | [], [] => True
  | none :: u, _ :: w => Fits u w
  | some a :: u, b :: w => a = b ∧ Fits u w
  | _, _ => False

def Covers (k : Nat) (ts : List Trace) : Prop :=
  ∀ w : List Bool, w.length = k → ∃ u ∈ ts, Fits u w

def specified : Trace → Nat
  | [] => 0
  | none :: u => specified u
  | some _ :: u => specified u + 1

def volume : Trace → Nat
  | [] => 1
  | none :: u => volume u + volume u
  | some _ :: u => volume u

def mass : List Trace → Nat
  | [] => 0
  | u :: ts => mass ts + volume u

/-- Keep compatible nonempty traces and drop the first coordinate. -/
def restrict (b : Bool) : List Trace → List Trace
  | [] => []
  | [] :: ts => restrict b ts
  | (none :: u) :: ts => u :: restrict b ts
  | (some a :: u) :: ts =>
    if a = b then u :: restrict b ts else restrict b ts

theorem restrict_fits (b : Bool) (w : List Bool) (ts : List Trace)
    (h : ∃ u ∈ ts, Fits u (b :: w)) :
    ∃ u ∈ restrict b ts, Fits u w := by
  induction ts with
  | nil => simp at h
  | cons u ts ih =>
    obtain ⟨v, hv, hw⟩ := h
    rcases List.mem_cons.mp hv with rfl | hmem
    · cases v with
      | nil => exact False.elim hw
      | cons a v =>
        cases a with
        | none => exact ⟨v, by simp [restrict], hw⟩
        | some a =>
          change a = b ∧ Fits v w at hw
          exact ⟨v, by simp [restrict, hw.1], hw.2⟩
    · obtain ⟨r, hr, hw'⟩ := ih ⟨v, hmem, hw⟩
      refine ⟨r, ?_, hw'⟩
      cases u with
      | nil => exact hr
      | cons a u =>
        cases a with
        | none => exact List.mem_cons.mpr (.inr hr)
        | some a =>
          by_cases ha : a = b <;> simp [restrict, ha, hr]

theorem restrict_mass (ts : List Trace) :
    mass (restrict false ts) + mass (restrict true ts) ≤ mass ts := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons u ts ih =>
    cases u with
    | nil => exact Nat.le.step ih
    | cons a u =>
      cases a with
      | none =>
        simp only [restrict, mass, volume]
        rw [Nat.add_add_add_comm]
        exact Nat.add_le_add_right ih _
      | some a =>
        cases a <;> simp [restrict, mass, volume, Nat.add_right_comm, ih]
        rw [← Nat.add_assoc]
        exact Nat.add_le_add_right ih _

theorem cover_mass (k : Nat) (ts : List Trace) (h : Covers k ts) :
    2 ^ k ≤ mass ts := by
  induction k generalizing ts with
  | zero =>
    obtain ⟨u, hu, hw⟩ := h [] rfl
    induction ts with
    | nil => simp at hu
    | cons a ts ih =>
      rcases List.mem_cons.mp hu with rfl | ht
      · cases u with
        | nil => exact Nat.succ_le_succ (Nat.zero_le _)
        | cons a u => cases a <;> exact False.elim hw
      · exact Nat.le_trans (ih (by
          intro w hw'
          cases List.length_eq_zero_iff.mp hw'
          exact ⟨u, ht, hw⟩) ht) (Nat.le_add_right _ _)
  | succ k ih =>
    have side (b : Bool) : 2 ^ k ≤ mass (restrict b ts) := by
      apply ih
      intro w hw
      exact restrict_fits b w ts (h (b :: w) (by simp [hw]))
    rw [Nat.pow_succ, Nat.mul_two]
    exact Nat.le_trans (Nat.add_le_add (side false) (side true)) (restrict_mass ts)

theorem volume_identity (u : Trace) :
    2 ^ specified u * volume u = 2 ^ u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    cases a with
    | none =>
      simp only [specified, volume, Nat.mul_add, ih, List.length_cons, Nat.pow_succ,
        Nat.mul_two]
    | some a =>
      simp only [specified, volume, List.length_cons, Nat.pow_succ]
      rw [Nat.mul_right_comm, ih]

theorem scaled_mass (k L : Nat) (ts : List Trace)
    (h : ∀ u ∈ ts, u.length = k ∧ L ≤ specified u) :
    2 ^ L * mass ts ≤ ts.length * 2 ^ k := by
  induction ts with
  | nil => simp [mass]
  | cons a ts ih =>
    have ha := h a (by simp)
    have hx := Nat.mul_le_mul_right (volume a)
      (Nat.pow_le_pow_right (by decide : 0 < 2) ha.2)
    rw [volume_identity, ha.1] at hx
    rw [mass, Nat.mul_add, List.length_cons, Nat.succ_mul]
    exact Nat.add_le_add (ih fun u hu => h u (List.mem_cons.mpr (.inr hu))) hx

theorem cover_count (k L : Nat) (ts : List Trace) (h : Covers k ts)
    (hs : ∀ u ∈ ts, u.length = k ∧ L ≤ specified u) :
    2 ^ L ≤ ts.length := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ k from Nat.pow_pos_iff.mpr (.inl (by decide)))
  exact Nat.le_trans (Nat.mul_le_mul_left _ (cover_mass k ts h)) (scaled_mass k L ts hs)

#print axioms cover_mass
#print axioms volume_identity
#print axioms cover_count

end RamseyRelative.Slots80
