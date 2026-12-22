import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold

/-! Sound spoke-domain relaxation and witness-preserving pruning.

The selected support and the source's spoke count are fixed in the first
lemma. Only selected spoke coordinates are raised to domain maxima. This
raises the raw grade allowance and lowers the marked deficit, so both row
budgets are relaxed. The pruning definitions below abstract the numerical
`tight_domains` pass: a value is retained if it has a local row witness at
the current coordinatewise maxima. -/

namespace Erdos151.Order67

open Finset

variable {Label Row : Type*}

/-- Sum a profile over a fixed finite support. -/
def spokeProfileSum (S : Finset Label) (profile : Label → Nat) : Nat :=
  ∑ i ∈ S, profile i

/-- The coordinatewise maximum of finite spoke domains. Empty domains have
maximum zero; witness-preservation below assumes the actual value belongs to
each domain and therefore never relies on an empty domain. -/
def spokeDomainMaximum (D : Label → Finset Nat) : Label → Nat :=
  fun i => (D i).sup (fun x : Nat => x)

/-- Raising every selected spoke to its domain maximum can only relax the raw
and marked terminal inequalities. `rawFixed` and `markedFixed` contain all
terms unaffected by the selected spoke vector, including the fixed source
spoke count and the fixed support. -/
theorem spoke_domain_max_relaxes_raw_and_marked
    (S : Finset Label) (D : Label → Finset Nat) (actual : Label → Nat)
    (baseGrade : Label → Nat) (rawFixed rawCap markedFixed markedCap : Nat)
    (hIn : ∀ i ∈ S, actual i ∈ D i)
    (hRaw : rawFixed ≤ rawCap + spokeProfileSum S (fun i => baseGrade i + actual i))
    (hMarked : markedFixed + spokeProfileSum S (fun i => 8 - actual i) ≤ markedCap) :
    rawFixed ≤ rawCap + spokeProfileSum S
        (fun i => baseGrade i + spokeDomainMaximum D i) ∧
      markedFixed + spokeProfileSum S (fun i => 8 - spokeDomainMaximum D i) ≤ markedCap := by
  have hTop (i : Label) (hi : i ∈ S) : actual i ≤ spokeDomainMaximum D i := by
    exact Finset.le_sup (f := fun x : Nat => x) (hIn i hi)
  have hRawSum : spokeProfileSum S (fun i => baseGrade i + actual i) ≤
      spokeProfileSum S (fun i => baseGrade i + spokeDomainMaximum D i) := by
    apply sum_le_sum
    intro i hi
    exact Nat.add_le_add_left (hTop i hi) (baseGrade i)
  have hMarkedSum : spokeProfileSum S (fun i => 8 - spokeDomainMaximum D i) ≤
      spokeProfileSum S (fun i => 8 - actual i) := by
    apply sum_le_sum
    intro i hi
    have htop := hTop i hi
    omega
  exact ⟨hRaw.trans (Nat.add_le_add_left hRawSum rawCap),
    (Nat.add_le_add_left hMarkedSum markedFixed).trans hMarked⟩

/-- Sum a profile on the support of one candidate row. -/
def spokeRowSum (support : Row → Finset Label) (profile : Label → Nat) (r : Row) : Nat :=
  spokeProfileSum (support r) profile

/-- One simultaneous domain-pruning pass. At checked label `i`, retain `c`
when it is exceptional or a row in its local pool meets its required sum at
the current domain maxima. Unchecked coordinates are unchanged. -/
noncomputable def spokeDomainPass [DecidableEq Label]
    (checked : Finset Label) (rowPool : Label → Nat → Finset Row)
    (support : Row → Finset Label) (required : Label → Row → Nat)
    (exceptional : Label → Nat → Prop) (D : Label → Finset Nat) : Label → Finset Nat := by
  classical
  exact fun i =>
    if i ∈ checked then
      (D i).filter fun c =>
        exceptional i c ∨ ∃ r ∈ rowPool i c,
          required i r ≤ spokeRowSum support (spokeDomainMaximum D) r
    else D i

/-- Actual-label witness condition: for every checked coordinate, either the
`h+c=6`-style exceptional clause holds, or some local row meets its required
support sum when evaluated at the actual spoke vector. -/
def SpokeDomainWitnesses [DecidableEq Label]
    (checked : Finset Label) (rowPool : Label → Nat → Finset Row)
    (support : Row → Finset Label) (required : Label → Row → Nat)
    (exceptional : Label → Nat → Prop) (actual : Label → Nat) : Prop :=
  ∀ i ∈ checked,
    exceptional i (actual i) ∨ ∃ r ∈ rowPool i (actual i),
      required i r ≤ spokeRowSum support actual r

/-- A simultaneous pass preserves every actual value with a witness at each
checked coordinate. The witness remains valid at domain maxima because every
actual coordinate lies in its current domain. -/
theorem spoke_domain_pass_preserves_actual [DecidableEq Label]
    (checked : Finset Label) (rowPool : Label → Nat → Finset Row)
    (support : Row → Finset Label) (required : Label → Row → Nat)
    (exceptional : Label → Nat → Prop) (D : Label → Finset Nat) (actual : Label → Nat)
    (hDomain : ∀ i, actual i ∈ D i)
    (hWitness : SpokeDomainWitnesses checked rowPool support required exceptional actual) :
    ∀ i, actual i ∈ spokeDomainPass checked rowPool support required exceptional D i := by
  classical
  intro i
  by_cases hi : i ∈ checked
  · rw [spokeDomainPass, if_pos hi]
    apply mem_filter.mpr
    refine ⟨hDomain i, ?_⟩
    rcases hWitness i hi with hExceptional | ⟨r, hr, hRequired⟩
    · exact Or.inl hExceptional
    · apply Or.inr
      refine ⟨r, hr, ?_⟩
      apply Nat.le_trans hRequired
      apply sum_le_sum
      intro j hj
      exact Finset.le_sup (f := fun x : Nat => x) (hDomain j)
  · rw [spokeDomainPass, if_neg hi]
    exact hDomain i

/-- Repeated simultaneous passes, matching the `while res != domains` loop in
`tight_domains`. -/
noncomputable def iterateSpokeDomainPass [DecidableEq Label]
    (checked : Finset Label) (rowPool : Label → Nat → Finset Row)
    (support : Row → Finset Label) (required : Label → Row → Nat)
    (exceptional : Label → Nat → Prop) : Nat → (Label → Finset Nat) → Label → Finset Nat
  | 0, D => D
  | k + 1, D =>
      spokeDomainPass checked rowPool support required exceptional
        (iterateSpokeDomainPass checked rowPool support required exceptional k D)

/-- The same actual label survives any finite number of simultaneous pruning
passes when each checked coordinate has a witness row at the actual profile. -/
theorem iterate_spoke_domain_pass_preserves_actual [DecidableEq Label]
    (checked : Finset Label) (rowPool : Label → Nat → Finset Row)
    (support : Row → Finset Label) (required : Label → Row → Nat)
    (exceptional : Label → Nat → Prop) (actual : Label → Nat)
    (hWitness : SpokeDomainWitnesses checked rowPool support required exceptional actual)
    (D : Label → Finset Nat) (hDomain : ∀ i, actual i ∈ D i) :
    ∀ k i, actual i ∈
      iterateSpokeDomainPass checked rowPool support required exceptional k D i := by
  intro k
  induction k generalizing D with
  | zero =>
      intro i
      exact hDomain i
  | succ k ih =>
      intro i
      exact spoke_domain_pass_preserves_actual checked rowPool support required exceptional
        (iterateSpokeDomainPass checked rowPool support required exceptional k D) actual
        (ih D hDomain) hWitness i

/-- Numerical correspondence to Python `tight_domains`: `domainTop` is
`tuple(map(max, domains))`, `rowPool i c` is `patterns(i,c)`,
`required i r` is the row's `required` threshold, and `support r` is its
independent support. The sum comparison is exactly
`sums[support] >= required`. The exceptional clause models `h+c == 6`. -/
theorem tight_domains_actual_label_survives
    [DecidableEq Label] (checked : Finset Label)
    (rowPool : Label → Nat → Finset Row) (support : Row → Finset Label)
    (required : Label → Row → Nat) (exceptional : Label → Nat → Prop)
    (actual : Label → Nat) (D : Label → Finset Nat)
    (hDomain : ∀ i, actual i ∈ D i)
    (hRows : SpokeDomainWitnesses checked rowPool support required exceptional actual) :
    ∀ k i, actual i ∈
      iterateSpokeDomainPass checked rowPool support required exceptional k D i :=
  iterate_spoke_domain_pass_preserves_actual checked rowPool support required exceptional
    actual hRows D hDomain

end Erdos151.Order67
