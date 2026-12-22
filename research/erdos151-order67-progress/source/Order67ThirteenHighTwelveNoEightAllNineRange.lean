import Order67ThirteenHighTwelveNoEightAllNineSixAImpossible
import Order67ThirteenHighTwelveNoEightAllNineNoTSmallExterior
import Order67ThirteenHighTwelveNoEightAllNineNoTLargeExterior
import Order67ThirteenHighTwelveNoEightAllNineElevenATerminal
import Order67ThirteenHighTwelveNoEightAllNineTenAImpossible
import Order67ThirteenHighTwelveNoEightAllNineEightAImpossible
import Order67ThirteenHighTwelveNoEightAllNineNineAMixed

/-! The all-grade-nine case has seven to nine seven-spoke highs and at least one six-spoke high. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_all_nine_a_range
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (haH : a ∈ H) (ha7 : spokes G H a = 7) :
    let A := H.filter (fun v => spokes G H v = 7)
    7 ≤ A.card ∧ A.card ≤ 9 ∧ ∃ p ∈ H, spokes G H p = 6 := by
  intro A
  have hEq : H.filter (fun v => bareDegree G v = 9 ∧ spokes G H v = 7) = A := by
    ext v
    simp only [A, mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hB v h.1, h.2⟩⟩
  have h6 := rank_twelve_no_eight_nine_seven_at_least_six ctx hH hAlpha hSp haH (hB a haH) ha7
  rw [hEq] at h6
  have h7 : 7 ≤ A.card := by
    by_contra! h
    exact rank_twelve_no_eight_all_nine_six_a_impossible ctx hH hAlpha hSp hB (hEq.symm ▸ (by omega : A.card = 6))
  have hSome : ∃ p ∈ H, spokes G H p = 6 := by
    by_contra! hn
    by_cases h9 : 9 ≤ A.card
    · exact rank_twelve_no_eight_all_nine_no_six_small_exterior_impossible ctx hH hAlpha hSp hB hn h9
    · exact rank_twelve_no_eight_all_nine_no_six_large_exterior_impossible ctx hH hAlpha hSp hB hn haH ha7
        (show A.card ≤ 8 by omega)
  have h11 := rank_twelve_no_eight_all_nine_at_most_eleven_a ctx hH hAlpha hSp hB
  change A.card ≤ 11 at h11
  refine ⟨h7, ?_, hSome⟩
  by_contra! h
  obtain ⟨p, hpH, hp6⟩ := hSome
  by_cases hA10 : A.card = 10
  · exact rank_twelve_no_eight_all_nine_ten_a_with_six_impossible ctx hH hAlpha hSp hB hpH hp6 hA10
  · exact rank_twelve_no_eight_all_nine_eleven_a_with_six_impossible ctx hH hAlpha hSp hB hpH hp6
      (show A.card = 11 by omega)

open Classical in
theorem rank_twelve_no_eight_all_nine_seven_or_nine_a
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (haH : a ∈ H) (ha7 : spokes G H a = 7) :
    let A := H.filter (fun v => spokes G H v = 7)
    A.card = 7 ∨ (A.card = 9 ∧ ∀ v ∈ H \ A, spokes G H v = 6) := by
  intro A
  obtain ⟨hLo, hHi, x, hxH, hx6⟩ := rank_twelve_no_eight_all_nine_a_range ctx hH hAlpha hSp hB haH ha7
  change 7 ≤ A.card at hLo
  change A.card ≤ 9 at hHi
  by_cases h7 : A.card = 7
  · exact Or.inl h7
  have h8 : A.card ≠ 8 := fun h => rank_twelve_no_eight_all_nine_eight_a_with_six_impossible ctx hH hAlpha hSp hB hxH hx6 h
  have h9 : A.card = 9 := by omega
  refine Or.inr ⟨h9, ?_⟩
  obtain ⟨hExterior, _, _, _, _⟩ := rank_twelve_no_eight_all_nine_exterior_types ctx hH hAlpha hSp hB (show 8 ≤ A.card by omega)
  intro v hv
  rw [hExterior] at hv
  rcases mem_union.mp hv with h | h
  · exact (mem_filter.mp h).2
  · obtain ⟨hvH, hv5⟩ := mem_filter.mp h
    exact (rank_twelve_no_eight_all_nine_nine_a_no_mixed_exterior ctx hH hAlpha hSp hB hxH hx6 hvH hv5 h9).elim

#print axioms rank_twelve_no_eight_all_nine_a_range
#print axioms rank_twelve_no_eight_all_nine_seven_or_nine_a
end Erdos151.Order67
