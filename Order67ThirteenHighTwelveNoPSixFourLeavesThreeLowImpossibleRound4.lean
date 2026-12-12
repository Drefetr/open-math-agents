import Order67ThirteenHighTwelveNoPSixFiveLeafEraseCapRound4

/-! Four leaves cannot be covered by three hub-adjacent lows of capacity two. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open Classical in
theorem rank_twelve_no_p_six_four_leaves_three_low_impossible_round4
    {G : SimpleGraph (Fin 67)} {B C : Finset (Fin 67)} {u : Fin 67}
    (hB4 : B.card = 4) (hC3 : C.card = 3) (huB : u ∉ B)
    (hHub : ∀ t ∈ C, Bare G t u)
    (hCap : ∀ t ∈ C, bareContacts G (insert u B) t ≤ 2)
    (hCover : ∀ w ∈ B, 1 ≤ bareContacts G C w) : False := by
  have hEach (t : Fin 67) (ht : t ∈ C) : bareContacts G B t ≤ 1 := by
    have he : (insert u B).filter (Bare G t) = insert u (B.filter (Bare G t)) := by
      ext x
      simp only [mem_filter,mem_insert]
      constructor
      · rintro ⟨(h | h),hb⟩
        · exact Or.inl h
        · exact Or.inr ⟨h,hb⟩
      · rintro (h | h)
        · subst x; exact ⟨Or.inl rfl,hHub t ht⟩
        · exact ⟨Or.inr h.1,h.2⟩
    have huNot : u ∉ B.filter (Bare G t) := fun hh => huB (mem_filter.mp hh).1
    have hc := hCap t ht
    change ((insert u B).filter (Bare G t)).card ≤ 2 at hc
    rw [he,card_insert_of_notMem huNot] at hc
    change bareContacts G B t + 1 ≤ 2 at hc
    omega
  have hLow := sum_le_sum hCover
  rw [sum_const,smul_eq_mul,hB4] at hLow
  have hHigh := sum_le_sum hEach
  rw [sum_const,smul_eq_mul,hC3] at hHigh
  rw [sum_bareContacts_comm] at hLow
  omega

#print axioms rank_twelve_no_p_six_four_leaves_three_low_impossible_round4
end Erdos151.Order67
