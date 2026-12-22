import Order67ThirteenHighTwelveNoEightElevenAIncidenceArithmetic

/-! The eleven selected low rows have total multiplicity 55. -/
namespace Erdos151.Order67
open Finset

open Classical in
theorem eleven_a_selected_lows_count
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (L : Finset β) (R : α → Finset β)
    (hA : A.card = 11) (hSub : ∀ a ∈ A, R a ⊆ L)
    (hEach : ∀ a ∈ A, (R a).card = 5) :
    (∑ x ∈ L, (A.filter (fun a => x ∈ R a)).card) = 55 := by
  calc
    _ = ∑ a ∈ A, (L.filter (fun x => x ∈ R a)).card := by
      simp only [Finset.card_eq_sum_ones, sum_filter]
      rw [sum_comm]
    _ = ∑ a ∈ A, (R a).card := by
      apply sum_congr rfl
      intro a ha
      have he : L.filter (fun x => x ∈ R a) = R a := by
        ext x; simp only [mem_filter]; exact ⟨fun hx => hx.2, fun hx => ⟨hSub a ha hx, hx⟩⟩
      rw [he]
    _ = 55 := by
      rw [sum_congr rfl hEach, sum_const, smul_eq_mul, hA]

#print axioms eleven_a_selected_lows_count
end Erdos151.Order67
