import Order67ThirteenHighTwelveSeventeenFortyOneExcluded
import Order67ThirteenHighTwelveFortyTwoEdgesImpossible
import Order67ThirteenHighTwelveRegularReservoirCycles

/-! Exclude a seventeen-vertex safe-five reservoir and its regular three-mark caller. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem safe_five_independent_four_reservoir_card_le_sixteen {n : Nat} {G : SimpleGraph (Fin n)}
    {D : Finset (Fin n)} (hG : G.CliqueFree 4)
    (hi : ∀ T ⊆ D, G.IsIndepSet T → T.card ≤ 4) (hs : ∀ T ⊆ D, Safe G T → T.card ≤ 5) :
    D.card ≤ 16 := by
  by_contra! hLarge
  obtain ⟨R,hR,h17⟩ := exists_subset_card_eq (show 17 ≤ D.card by omega)
  obtain ⟨B,_,hB⟩ := safe_five_seventeen_model_of_reservoir hG hi hs hR h17
  exact hB.edge_cases.elim hB.no_forty_one_edges hB.forty_two_edges_impossible

theorem rank_twelve_original_regular_three_marks_impossible {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13) (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    (H.filter (fun z => spokes G H z = 8)).card = 3 →
      ¬ ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7 := by
  intro H hm hRows
  obtain ⟨_,S,D,_,_,_,_,_,h17,_,hi,hs,_⟩ :=
    AfterIsolation.rank_twelve_original_regular_split_seventeen hG hc hn ha hm hRows
  have hh := safe_five_independent_four_reservoir_card_le_sixteen hG hi hs
  omega

#print axioms safe_five_independent_four_reservoir_card_le_sixteen
#print axioms rank_twelve_original_regular_three_marks_impossible
end Erdos151.Order67
