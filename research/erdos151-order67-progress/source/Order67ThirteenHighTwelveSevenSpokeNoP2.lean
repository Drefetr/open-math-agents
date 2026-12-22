import Order67ThirteenHighTwelveSevenSpokeEightProfiles
import Order67ThirteenHighTwelveSevenSpokeP2Pairs

/-! Remove the P2+5I profile from the actual seven-hub graph classification. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_seven_ten_component_classification_no_p2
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
       (List.ofFn (fun c => (size c,cycle c))).Perm sevenTenTwoP2ThreeIsolates ∨
       (List.ofFn (fun c => (size c,cycle c))).Perm sevenTenP4ThreeIsolates ∨
       (List.ofFn (fun c => (size c,cycle c))).Perm sevenTenP3P2TwoIsolates ∨
       (List.ofFn (fun c => (size c,cycle c))).Perm sevenTenP5TwoIsolates ∨
       (List.ofFn (fun c => (size c,cycle c))).Perm sevenTenTwoP3OneIsolate ∨
       (List.ofFn (fun c => (size c,cycle c))).Perm sevenTenC4ThreeIsolates) := by
  obtain ⟨k,size,cycle,e,hTotal,hPos,hCycle,hAdj,hSep,hShapes⟩ :=
    rank_twelve_seven_ten_eight_component_classification ctx hH hAlpha h7
  rcases hShapes with h1 | h2 | h3 | h4 | h5 | h6 | h7' | h8'
  · obtain ⟨F⟩ := seven_ten_p2_frame_of_profile size cycle e hTotal hPos hCycle hAdj hSep h1
    exact (seven_ten_p2_five_isolates_impossible ctx hH hAlpha F).elim
  · exact ⟨k,size,cycle,e,hTotal,hPos,hCycle,hAdj,hSep,Or.inl h2⟩
  · exact ⟨k,size,cycle,e,hTotal,hPos,hCycle,hAdj,hSep,Or.inr (Or.inl h3)⟩
  · exact ⟨k,size,cycle,e,hTotal,hPos,hCycle,hAdj,hSep,Or.inr (Or.inr (Or.inl h4))⟩
  · exact ⟨k,size,cycle,e,hTotal,hPos,hCycle,hAdj,hSep,Or.inr (Or.inr (Or.inr (Or.inl h5)))⟩
  · exact ⟨k,size,cycle,e,hTotal,hPos,hCycle,hAdj,hSep,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))⟩
  · exact ⟨k,size,cycle,e,hTotal,hPos,hCycle,hAdj,hSep,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7')))))⟩
  · exact ⟨k,size,cycle,e,hTotal,hPos,hCycle,hAdj,hSep,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h8')))))⟩

#print axioms rank_twelve_seven_ten_component_classification_no_p2
end Erdos151.Order67.RankTwelveCrossing