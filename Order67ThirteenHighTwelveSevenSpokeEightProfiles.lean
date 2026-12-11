import Order67ThirteenHighTwelveSevenSpokeComponentConversion
import Order67ThirteenHighTwelveEightTenFiniteBudget
import Order67ThirteenHighTwelveEightTenComponentIndex
import Order67ThirteenHighTwelveEightTenComponentDegree

/-! Apply the seven-high numerical classifier to an actual family of two-spoke hubs. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)
open Erdos151.Order67

open Classical in
theorem rank_twelve_seven_ten_eight_component_classification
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
      ((List.ofFn (fun c => (size c,cycle c))).Perm sevenTenP2FiveIsolates ∨
       (List.ofFn (fun c => (size c,cycle c))).Perm sevenTenP3FourIsolates ∨
       (List.ofFn (fun c => (size c,cycle c))).Perm sevenTenTwoP2ThreeIsolates ∨
       (List.ofFn (fun c => (size c,cycle c))).Perm sevenTenP4ThreeIsolates ∨
       (List.ofFn (fun c => (size c,cycle c))).Perm sevenTenP3P2TwoIsolates ∨
       (List.ofFn (fun c => (size c,cycle c))).Perm sevenTenP5TwoIsolates ∨
       (List.ofFn (fun c => (size c,cycle c))).Perm sevenTenTwoP3OneIsolate ∨
       (List.ofFn (fun c => (size c,cycle c))).Perm sevenTenC4ThreeIsolates) := by
  let P := eightTenHighs G H
  obtain ⟨k,size,cycle,e,hTotal,hPos,hCycle,hAdj,hSep⟩ := rank_twelve_eight_ten_component_index (G := G) (H := H)
  have hTotal7 : (∑ c, size c) = 7 := hTotal.trans h7
  let profile : SevenTenComponentProfile := List.ofFn (fun j => (size j,cycle j))
  have hValid : sevenTenComponentProfileValid profile := by
    intro p hp
    obtain ⟨c,rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨hPos c,hCycle c⟩
  have hSize : sevenTenComponentVertexCount profile = 7 := by
    change ((List.ofFn (fun c => (size c,cycle c))).map Prod.fst).sum = 7
    rw [List.map_ofFn,List.sum_ofFn]
    exact hTotal7
  let f : (Σ c : Fin k, Fin (size c)) ≃ Fin 7 := finSigmaFinEquiv.trans (finCongr hTotal7)
  let g : Fin 7 ≃ P := f.symm.trans e
  let d (u : Fin 7) := sevenTenDeficitAt profile u.val
  have hd (u : Fin 7) : d u ≤ max (2 - bareContacts G P (g u).val)
      (6 - highSupportWidth (Bare G) P (g u).val) := by
    obtain ⟨⟨c,i⟩,rfl⟩ := f.surjective u
    have hg : g (f ⟨c,i⟩) = e ⟨c,i⟩ := by simp [g]
    rw [hg]
    change max (2 - sevenTenDegreeAt profile (finSigmaFinEquiv (n := size) ⟨c,i⟩).val)
      (6 - sevenTenAlphaAt profile (finSigmaFinEquiv (n := size) ⟨c,i⟩).val) ≤ _
    apply max_le_max
    · exact Nat.sub_le_sub_left (eight_ten_component_internal_degree_cap size cycle e hAdj hSep c i) 2
    · apply Nat.sub_le_sub_left
      rw [sevenTenAlphaAt_ofFn size cycle hTotal7 hPos hCycle ⟨c,i⟩]
      exact eight_ten_component_width_cap size cycle e hCycle hAdj ⟨c,i⟩
  obtain ⟨hD2,hBudget⟩ := rank_twelve_eight_ten_reindexed_budget ctx hH hAlpha g d hd
  have hFeasible := sevenTenNumericallyFeasible_of_fin_budget (P := profile) d (fun _ => rfl) hD2 hBudget
  have hShapes := sevenTenNumericalProfiles_are_eight_shapes profile hValid hSize hFeasible
  refine ⟨k,size,cycle,e,hTotal7,hPos,hCycle,hAdj,hSep,?_⟩
  rcases hShapes with h1 | h2 | h3 | h4 | h5 | h6 | h7' | h8'
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7'))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h8'))))))

#print axioms rank_twelve_seven_ten_eight_component_classification
end Erdos151.Order67.RankTwelveCrossing