import Order67ThirteenHighTwelveSevenSpokeP5Impossible
import Order67ThirteenHighTwelveSevenSpokeTwoP3Impossible

/-! Two seven-hub component shapes remain after the path terminal contradictions. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_seven_ten_component_classification_two_shapes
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
       (List.ofFn (fun c => (size c,cycle c))).Perm sevenTenP3P2TwoIsolates) := by
  obtain ⟨k,size,cycle,e,hTotal,hPos,hCycle,hAdj,hSep,hShapes⟩ :=
    rank_twelve_seven_ten_component_classification_four_shapes ctx hH hAlpha h7
  refine ⟨k,size,cycle,e,hTotal,hPos,hCycle,hAdj,hSep,?_⟩
  rcases hShapes with h3 | h32 | h5 | h33
  · exact Or.inl h3
  · exact Or.inr h32
  · obtain ⟨F⟩ := five_path_isolate_frame_of_profile (n := 2) size cycle e (by omega) hAdj hSep h5
    exact (F.five_path_two_isolates_impossible ctx hH hAlpha h7).elim
  · obtain ⟨F⟩ := two_p3_isolate_frame_of_profile (n := 1) size cycle e hTotal (by decide) hAdj hSep h33
    exact (F.two_three_paths_one_isolate_impossible ctx hH hAlpha h7).elim

#print axioms rank_twelve_seven_ten_component_classification_two_shapes
end Erdos151.Order67.RankTwelveCrossing
