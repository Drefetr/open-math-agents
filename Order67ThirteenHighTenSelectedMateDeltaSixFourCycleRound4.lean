import Order67ThirteenHighTenSelectedMateDeltaSixColumnsRound4
/-! Four bare columns over three selected highs force a bare four-cycle. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)}

private theorem bare_flip_four_cycle {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm, fun ⟨q,hqb,hqa⟩ => h.2 ⟨q,hqa,hqb⟩⟩

open Classical in
theorem thirteen_ten_four_columns_bare_four_cycle_round4
    {T R : Finset (Fin 67)} {w y : Fin 67}
    (hT5 : T.card = 5) (hwT : w ∈ T) (hyT : y ∈ T) (hyw : y ≠ w)
    (hR4 : R.card = 4)
    (hY : ∀ x ∈ R, Bare G y x)
    (hW : ∀ x ∈ R, ¬ Bare G w x)
    (hColumns : ∀ x ∈ R, 2 ≤ bareContacts G T x) :
    ∃ t ∈ (T.erase w).erase y, ∃ r₁ ∈ R, ∃ r₂ ∈ R,
      r₁ ≠ r₂ ∧ Bare G y r₁ ∧ Bare G y r₂ ∧
        Bare G t r₁ ∧ Bare G t r₂ := by
  let S := (T.erase w).erase y
  have hyTw : y ∈ T.erase w := mem_erase.mpr ⟨hyw,hyT⟩
  have hS3 : S.card = 3 := by
    change ((T.erase w).erase y).card = 3
    rw [card_erase_of_mem hyTw,card_erase_of_mem hwT]
    omega
  have hEach (x : Fin 67) (hx : x ∈ R) : 1 ≤ bareContacts G S x := by
    let F := T.filter (Bare G x)
    have hyF : y ∈ F := mem_filter.mpr ⟨hyT,bare_flip_four_cycle (hY x hx)⟩
    have hwF : w ∉ F := by
      intro hw
      exact hW x hx (bare_flip_four_cycle (mem_filter.mp hw).2)
    have hSub : F.erase y ⊆ S.filter (Bare G x) := by
      intro q hq
      have hqF := (mem_erase.mp hq).2
      have hqT := (mem_filter.mp hqF).1
      have hqw : q ≠ w := by intro he; subst q; exact hwF hqF
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hq).1,mem_erase.mpr ⟨hqw,hqT⟩⟩,(mem_filter.mp hqF).2⟩
    have hsubcard := card_le_card hSub
    rw [card_erase_of_mem hyF] at hsubcard
    have hCol := hColumns x hx
    change 1 ≤ (S.filter (Bare G x)).card
    change 2 ≤ F.card at hCol
    omega
  have hLower := sum_le_sum (s := R) (f := fun _ => (1 : ℕ)) hEach
  have hComm := sum_bareContacts_comm (G := G) R S
  have hSum : 4 ≤ ∑ t ∈ S, bareContacts G R t := by
    simp only [sum_const,smul_eq_mul] at hLower
    rw [hR4] at hLower
    omega
  have hExists : ∃ t ∈ S, 2 ≤ bareContacts G R t := by
    by_contra h
    have hBound (t : Fin 67) (ht : t ∈ S) : bareContacts G R t ≤ 1 := by
      by_contra hn
      exact h ⟨t,ht,by omega⟩
    have hUpper := sum_le_sum (s := S) (g := fun _ => (1 : ℕ)) hBound
    simp only [sum_const,smul_eq_mul] at hUpper
    rw [hS3] at hUpper
    omega
  obtain ⟨t,ht,ht2⟩ := hExists
  have hcard : 1 < (R.filter (Bare G t)).card := by
    change 1 < bareContacts G R t
    omega
  obtain ⟨r₁,hr₁,r₂,hr₂,hne⟩ := one_lt_card.mp hcard
  exact ⟨t,ht,r₁,(mem_filter.mp hr₁).1,r₂,(mem_filter.mp hr₂).1,hne,
    hY r₁ (mem_filter.mp hr₁).1,hY r₂ (mem_filter.mp hr₂).1,
    (mem_filter.mp hr₁).2,(mem_filter.mp hr₂).2⟩

#print axioms thirteen_ten_four_columns_bare_four_cycle_round4
end
end Erdos151.Order67.ElevenHighThirteen
