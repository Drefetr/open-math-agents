import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
The two pure-twelve deductions from the contact and guard counts
in Order67Colour29.md. The arguments below use only those counts.
-/
namespace Erdos151.Order67.G11.LowerTwelve
open Finset
open scoped Classical
variable {V : Type} {Z L : Finset V} {C D P : ℕ} {t : V → ℕ}

/-- Z consists of outsiders with zero bare contacts and L is the low set.
D is the total private deficit, P the number of high private outsiders.
A full anchor gives a distinct guard. Besides the guards we count
one marked anchor and any other members of Z. -/
structure Counts (Z L : Finset V) (C D P : ℕ) (t : V → ℕ) : Prop where
  size : Z.card ≤ 3
  floor : 166 ≤ C
  charge : C + 4*Z.card = 168 + 2*D + 2*P + 4*(Z \ L).card
  positive : 0 < Z.card → 1 ≤ D
  defect : 2*Z.card ≤ D + 2
  three : Z.card = 3 → 6 ≤ D
  guards : ∀ u ∈ Z, D ≤ 3 → Z ⊆ L →
    ∃ k : ℕ, 12 ≤ D + P + k ∧ t u + k + Z.card ≤ 13

theorem private_row (h : Counts Z L C D P t) {D₀ : ℕ} (bound : D₀ ≤ D+P) :
    492+2*D₀ ≤ 3*C := by
  have := h.size
  have := h.floor
  have := h.charge
  by_cases big : Z.card = 3
  · have := h.three big
    omega
  omega

def weight (i : ℕ) := min 2 (3-i)

private theorem many (h : Counts Z L C D P t) (small : C < 168) :
    Z ⊆ L ∧ (Z.card = 1 ∨ Z.card = 2) ∧ ∀ u ∈ Z, t u ≤ Z.card := by
  have := h.size
  have := h.charge
  have := h.floor
  have := h.defect
  have := h.positive (by omega)
  have := h.three
  have emp : (Z \ L).card = 0 := by omega
  have sub : Z ⊆ L := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp emp)
  refine ⟨sub,by omega,?_⟩
  intro u hu
  obtain ⟨k,v,b⟩ := h.guards u hu (by omega) sub
  omega

theorem alternative (h : Counts Z L C D P t) :
    168 ≤ C ∨ 2 ≤ ∑ v ∈ L, weight (t v) := by
  by_cases big : 168 ≤ C
  · exact Or.inl big
  right
  obtain ⟨sub,small,bound⟩ := many h (by omega)
  have aux (S : Finset V) (hS : S ⊆ Z) :
      S.card * (3-Z.card) ≤ ∑ v ∈ S, weight (t v) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert u S hu ih =>
      have e := bound u (hS (mem_insert_self _ _))
      have b := ih fun v hv => hS (mem_insert_of_mem hv)
      rw [card_insert_of_notMem hu,sum_insert hu,Nat.add_mul,Nat.one_mul]
      unfold weight at *
      omega
  have zz := aux Z Subset.rfl
  have eq : Z.card * (3-Z.card) = 2 := by
    rcases small with one|two
    · rw [one]
    · rw [two]
  rw [eq] at zz
  have sep : Disjoint Z (L \ Z) := disjoint_sdiff
  have split : Z ∪ (L \ Z) = L := union_sdiff_of_subset sub
  rw [← split,sum_union sep]
  omega

#print axioms private_row
#print axioms alternative
end Erdos151.Order67.G11.LowerTwelve
