import Order67ThirteenHighTwelveEightTenComponentConversion
import Order67ThirteenHighTwelveEightTenC4Impossible
import Order67ThirteenHighTwelveEightTenFiniteBudget
import Order67ThirteenHighTwelveEightTenP5Impossible

/-! Apply the finite component classifier to the bare graph of the eight family highs. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_eight_ten_eight_component_classification
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) :
    ∃ (k : ℕ) (size : Fin k → ℕ) (cycle : Fin k → Bool),
    ∃ e : (Σ c : Fin k, Fin (size c)) ≃ ↥(eightTenHighs G H),
      (∑ c, size c) = 8 ∧ (∀ c, 0 < size c) ∧ (∀ c, cycle c = true → 4 ≤ size c) ∧
      (∀ c (i j : Fin (size c)), i < j →
        (Bare G (e ⟨c,i⟩).val (e ⟨c,j⟩).val ↔
          j.val = i.val + 1 ∨ (cycle c = true ∧ i.val = 0 ∧ j.val + 1 = size c))) ∧
      (∀ c d (i : Fin (size c)) (j : Fin (size d)), c ≠ d → ¬ Bare G (e ⟨c,i⟩).val (e ⟨d,j⟩).val) ∧
      (List.ofFn (fun c => (size c,cycle c))).Perm eightTenTwoP3TwoIsolates := by
  let P := eightTenHighs G H
  obtain ⟨k,size,cycle,e,hTotal,hPos,hCycle,hAdj,hSep⟩ := rank_twelve_eight_ten_component_index (G := G) (H := H)
  have hTotal8 : (∑ c, size c) = 8 := hTotal.trans h8
  let profile : EightTenComponentProfile := List.ofFn (fun j => (size j,cycle j))
  have hValid : eightTenComponentProfileValid profile := by
    intro p hp
    obtain ⟨c,rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨hPos c,hCycle c⟩
  have hSize : eightTenComponentVertexCount profile = 8 := by
    change ((List.ofFn (fun c => (size c,cycle c))).map Prod.fst).sum = 8
    rw [List.map_ofFn,List.sum_ofFn]
    exact hTotal8
  let f : (Σ c : Fin k, Fin (size c)) ≃ Fin 8 := finSigmaFinEquiv.trans (finCongr hTotal8)
  let g : Fin 8 ≃ P := f.symm.trans e
  let d (u : Fin 8) := eightTenDeficitAt profile u.val
  have hd (u : Fin 8) : d u ≤ max (2 - bareContacts G P (g u).val)
      (6 - highSupportWidth (Bare G) P (g u).val) := by
    obtain ⟨⟨c,i⟩,rfl⟩ := f.surjective u
    have hg : g (f ⟨c,i⟩) = e ⟨c,i⟩ := by simp [g]
    rw [hg]
    change max (2 - eightTenDegreeAt profile (finSigmaFinEquiv (n := size) ⟨c,i⟩).val)
      (6 - eightTenAlphaAt profile (finSigmaFinEquiv (n := size) ⟨c,i⟩).val) ≤ _
    apply max_le_max
    · exact Nat.sub_le_sub_left (eight_ten_component_internal_degree_cap size cycle e hAdj hSep c i) 2
    · apply Nat.sub_le_sub_left
      rw [eightTenAlphaAt_ofFn size cycle hTotal8 hPos hCycle ⟨c,i⟩]
      exact eight_ten_component_width_cap size cycle e hCycle hAdj ⟨c,i⟩
  obtain ⟨hD2,hBudget⟩ := rank_twelve_eight_ten_reindexed_budget ctx hH hAlpha g d hd
  have hFeasible := eightTenNumericallyFeasible_of_fin_budget (P := profile) d (fun _ => rfl) hD2 hBudget
  obtain h | h | h := eightTenNumericalProfiles_are_three_shapes profile hValid hSize hFeasible
  · obtain ⟨model⟩ := eight_ten_p5_frame_of_profile size cycle e hTotal8 hAdj hSep h
    exact (EightTenP5Frame.five_path_three_isolates_impossible model ctx hH hAlpha h8).elim
  · exact ⟨k,size,cycle,e,hTotal8,hPos,hCycle,hAdj,hSep,h⟩
  · obtain ⟨model⟩ := eight_ten_c4_frame_of_profile size cycle e hTotal8 hPos hAdj hSep h
    exact (EightTenC4Frame.four_cycle_four_isolates_impossible model ctx hH hAlpha h8).elim

#print axioms rank_twelve_eight_ten_eight_component_classification
end Erdos151.Order67.RankTwelveCrossing
