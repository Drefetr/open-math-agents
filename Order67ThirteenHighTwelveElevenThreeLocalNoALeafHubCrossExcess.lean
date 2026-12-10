import Order67ThirteenHighTwelveElevenThreeLocalNoALeafTContacts

/-! Three selected externals force two excess units at four old highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
theorem rank_twelve_four_old_three_selected_crossings_force_two_excess
    {G : SimpleGraph (Fin 67)} {I D V : Finset (Fin 67)} {u : Fin 67}
    (hD4 : D.card = 4) (hV3 : V.card = 3) (huI : u ∈ I) (huV : u ∉ V)
    (hVI : V ⊆ I) (hBare : ∀ x ∈ D, Bare G u x)
    (hCross : ∀ x ∈ V, bareContacts G D x = 2) :
    2 ≤ ∑ x ∈ D, (bareContacts G I x - 2) := by
  have hOld : ∀ x ∈ D, bareContacts G V x + 1 ≤ bareContacts G I x := by
    intro x hx
    have hux := hBare x hx
    have hxu : Bare G x u := ⟨hux.1.symm, fun ⟨z, hxz, huz⟩ => hux.2 ⟨z, huz, hxz⟩⟩
    have hs : insert u V ⊆ I := insert_subset huI hVI
    have hh := card_le_card (filter_subset_filter (Bare G x) hs)
    change bareContacts G (insert u V) x ≤ bareContacts G I x at hh
    have he : bareContacts G (insert u V) x = bareContacts G V x + 1 := by
      simp [bareContacts, filter_insert, hxu, huV]
    omega
  have hSumOld := sum_le_sum hOld
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hD4] at hSumOld
  have hSumCross : (∑ x ∈ V, bareContacts G D x) = 6 := by
    calc
      _ = ∑ _x ∈ V, (2 : ℕ) := sum_congr rfl hCross
      _ = 6 := by simp [hV3]
  have hSwap := sum_bareContacts_comm (G := G) V D
  have hEach : ∀ x ∈ D, bareContacts G I x ≤ 2 + (bareContacts G I x - 2) := by
    intro x hx
    omega
  have hSumEx := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, hD4] at hSumEx
  omega

#print axioms rank_twelve_four_old_three_selected_crossings_force_two_excess
end Erdos151.Order67
