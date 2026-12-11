import Order67ThirteenHighTenSelectedMateDeltaFiveExcessTwoUniqueFourRound4
/-! At most one outsider can meet all three retained lows as well as the root. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {I E L : Finset (Fin 67)} {v : Fin 67}
open Classical in
theorem thirteen_ten_two_excess_unique_full_low_row_round4
    (hBudget : (∑ t ∈ E, (bareContacts G I t - 2)) ≤ 2)
    (hL3 : L.card = 3) (hLI : L ⊆ I) (hvI : v ∈ I) (hvL : v ∉ L)
    {a b : Fin 67} (ha : a ∈ E) (hb : b ∈ E)
    (hav : Bare G a v) (hbv : Bare G b v)
    (haL : ∀ t ∈ L, Bare G a t) (hbL : ∀ t ∈ L, Bare G b t) : a = b := by
  have hFour (q : Fin 67) (hqv : Bare G q v) (hqL : ∀ t ∈ L, Bare G q t) :
      4 ≤ bareContacts G I q := by
    have hsub : insert v L ⊆ I.filter (Bare G q) := by
      intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact mem_filter.mpr ⟨ hvI,hqv⟩
      · exact mem_filter.mpr ⟨ hLI ht,hqL t ht⟩
    have hc := card_le_card hsub
    rw [card_insert_of_notMem hvL,hL3] at hc
    change 4 ≤ bareContacts G I q at hc
    exact hc
  exact thirteen_ten_excess_two_at_most_one_four_round4 hBudget ha hb (hFour a hav haL) (hFour b hbv hbL)
#print axioms thirteen_ten_two_excess_unique_full_low_row_round4
end
end Erdos151.Order67.ElevenHighThirteen
