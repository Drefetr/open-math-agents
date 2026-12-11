import Order67ThirteenHighTwelveNoEightElevenASelectedLowsIncidence
import Order67ThirteenHighTwelveNoEightMarkedElevenLowContactBudget

/-! Graph-level simultaneous cost bound for eleven marked low rows. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)

open Classical in
theorem eleven_a_selected_lows_graph_budget
    {G : SimpleGraph (Fin 67)} {H A : Finset (Fin 67)} {p q : Fin 67}
    (hH : H.card = 13) (hA : A.card = 11) (hAsub : A ⊆ H)
    (hpH : p ∈ H) (hqH : q ∈ H) (hpq : p ≠ q)
    (hpA : p ∉ A) (hqA : q ∉ A)
    (R : Fin 67 → Finset (Fin 67)) (d : Fin 67 → ℕ)
    (hSub : ∀ a ∈ A, R a ⊆ lows H)
    (hEach : ∀ a ∈ A, (R a).card = 5)
    (hInc : ∀ a ∈ A, ∀ x ∈ R a, Bare G a x)
    (hBudget : ∀ a ∈ A, d a + (∑ x ∈ R a, bareContacts G H x) ≤ 7) :
    spokes G H p + spokes G H q + 2 + (∑ a ∈ A, d a) ≤ 22 := by
  let P : Finset (Fin 67) := {p,q}
  let T : Fin 67 → Finset (Fin 67) := fun x => H.filter (Bare G x)
  have hDisj : Disjoint A P := by
    apply Finset.disjoint_left.mpr
    intro a ha hp
    simp only [P, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    . exact hpA ha
    . exact hqA ha
  have hP : P.card ≤ 2 := by simp [P, hpq]
  have hL : (lows H).card = 54 := by simp [lows, card_sdiff, hH]
  have hInc' : ∀ a ∈ A, ∀ x ∈ R a, a ∈ T x := by
    intro a ha x hx
    have h := hInc a ha x hx
    exact mem_filter.mpr ⟨hAsub ha, ⟨h.1.symm, fun ⟨z, hxz, haz⟩ => h.2 ⟨z, haz, hxz⟩⟩⟩
  have hMain := eleven_a_selected_lows_incidence A P (lows H) R T hA hL hP hDisj hSub hEach hInc'
  have hWeight : (∑ x ∈ lows H, (P ∩ T x).card) = spokes G H p + spokes G H q := by
    have he (x : Fin 67) : (P ∩ T x).card = bareContacts G P x := by
      congr 1
      ext z
      simp only [P, T, bareContacts, mem_inter, mem_filter, mem_insert, mem_singleton]
      constructor
      . rintro ⟨hz, hzH, hxz⟩; exact ⟨hz, hxz⟩
      . rintro ⟨hz, hxz⟩
        have hzH : z ∈ H := by rcases hz with rfl | rfl <;> assumption
        exact ⟨hz, hzH, hxz⟩
    simp_rw [he]
    rw [sum_bareContacts_comm]
    simp [P, hpq, spokes, lows]
  have hUpper : (∑ a ∈ A, d a) +
      (∑ a ∈ A, ∑ x ∈ R a, ((T x).card - 1)) ≤ 22 := by
    have hPoint : ∀ a ∈ A, d a + (∑ x ∈ R a, ((T x).card - 1)) ≤ 2 := by
      intro a ha
      have hFive := hEach a ha
      have hPos : ∀ x ∈ R a, 1 ≤ (T x).card := by
        intro x hx
        exact card_pos.mpr ⟨a, hInc' a ha x hx⟩
      have hSum : (∑ x ∈ R a, ((T x).card - 1)) + 5 =
          ∑ x ∈ R a, bareContacts G H x := by
        have hPlus : (∑ x ∈ R a, (((T x).card - 1) + 1)) =
            ∑ x ∈ R a, bareContacts G H x := by
          apply sum_congr rfl
          intro x hx
          have hp := hPos x hx
          change (T x).card - 1 + 1 = (T x).card
          omega
        rw [sum_add_distrib, sum_const, smul_eq_mul, hFive] at hPlus
        simpa using hPlus
      have hb := hBudget a ha
      omega
    have hs := sum_le_sum hPoint
    rw [sum_add_distrib, sum_const, smul_eq_mul, hA] at hs
    omega
  rw [hWeight] at hMain
  omega

#print axioms eleven_a_selected_lows_graph_budget
end Erdos151.Order67
