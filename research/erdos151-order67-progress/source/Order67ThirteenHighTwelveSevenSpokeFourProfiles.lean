import Order67ThirteenHighTwelveSevenSpokeThreeIsolateLabels

/-! Three isolates with a perfect matching on the other four hubs are impossible. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_seven_ten_component_classification_four_shapes
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h7 : (eightTenHighs G H).card = 7) :
    ∃ (k : ℕ) (size : Fin k → ℕ) (cycle : Fin k → Bool),
    ∃ e : (Σ c : Fin k, Fin (size c)) ≃ ↥(eightTenHighs G H),
      (∑ c, size c) = 7 ∧ (∀ c, 0 < size c) ∧ (∀ c, cycle c = true → 4 ≤ size c) ∧
      (∀ c (i j : Fin (size c)), i < j →
        (Bare G (e ⟨c,i⟩).val (e ⟨c,j⟩).val ↔
          j.val = i.val + 1 ∨ (cycle c = true ∧ i.val = 0 ∧ j.val + 1 = size c))) ∧
      (∀ c d (i : Fin (size c)) (j : Fin (size d)), c ≠ d → ¬ Bare G (e ⟨c,i⟩).val (e ⟨d,j⟩).val) ∧
      ((List.ofFn (fun c => (size c,cycle c))).Perm sevenTenP3FourIsolates ∨
       (List.ofFn (fun c => (size c,cycle c))).Perm sevenTenP3P2TwoIsolates ∨
       (List.ofFn (fun c => (size c,cycle c))).Perm sevenTenP5TwoIsolates ∨
       (List.ofFn (fun c => (size c,cycle c))).Perm sevenTenTwoP3OneIsolate) := by
  obtain ⟨k,size,cycle,e,hTotal,hPos,hCycle,hAdj,hSep,hShapes⟩ :=
    rank_twelve_seven_ten_component_classification_no_p2 ctx hH hAlpha h7
  refine ⟨k,size,cycle,e,hTotal,hPos,hCycle,hAdj,hSep,?_⟩
  rcases hShapes with h3 | h22 | h4 | h32 | h5 | h33 | hC4
  · exact Or.inl h3
  · obtain ⟨F⟩ := seven_ten_three_isolate_two_edge_frame size cycle e hTotal hAdj hSep h22
    exact (F.three_isolates_matching_impossible ctx hH hAlpha h7).elim
  · obtain ⟨F⟩ := seven_ten_three_isolate_single_component_frame (b := false) size cycle e hTotal hAdj hSep h4
    exact (F.three_isolates_matching_impossible ctx hH hAlpha h7).elim
  · exact Or.inr (Or.inl h32)
  · exact Or.inr (Or.inr (Or.inl h5))
  · exact Or.inr (Or.inr (Or.inr h33))
  · obtain ⟨F⟩ := seven_ten_three_isolate_single_component_frame (b := true) size cycle e hTotal hAdj hSep hC4
    exact (F.three_isolates_matching_impossible ctx hH hAlpha h7).elim

#print axioms rank_twelve_seven_ten_component_classification_four_shapes
end Erdos151.Order67.RankTwelveCrossing
