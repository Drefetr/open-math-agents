import Order67ThirteenHighPositiveWidthCutoff
import Order67ThirteenHighTwelvePositiveNineCorePresentation
import Order67ThirteenHighTwelveMixedRegularGradeFloor
import Order67ThirteenHighTwelveThreeMarksSixSpokesExcluded
import Order67ThirteenHighTwelveThreeMarksSmallDegree

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

def RankTwelveProofCatalogueCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
  let m := (H.filter fun z => spokes G H z = 8).card
  RankTwelvePositiveWidthCuts G ∧ (1 ≤ m → HighCut.PositiveNineCorePresentation G H) ∧
    (m = 3 → (∃ z ∈ H, spokes G H z ≠ 8 ∧ 6 ≤ spokes G H z ∧ bareContacts G H z ≤ 3) ∧
      ((∀ z ∈ H, spokes G H z ≠ 8 → bareContacts G H z = 2) →
        (∀ z ∈ H, 8 ≤ bareDegree G z ∧ bareDegree G z ≤ 9) ∧
        (∃ z ∈ H, spokes G H z = 6 ∧ bareDegree G z = 8)) ∧
      ((∀ z ∈ H, bareDegree G z ≤ 9) → (∀ z ∈ H, spokes G H z ≠ 8 → spokes G H z ≤ 6) →
        (∀ z ∈ H, bareDegree G z = 9 → spokes G H z = 6) → False))

theorem rank_twelve_original_proof_catalogue_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) : RankTwelveProofCatalogueCuts G := by
  refine ⟨rank_twelve_original_positive_width_cuts hG hc hn ha,
    HighCut.rank_twelve_original_positive_nine_core hG hc hn ha,?_⟩
  intro hm
  exact ⟨AfterIsolation.rank_twelve_original_three_marks_small_unmarked_degree hG hc hn ha hm,
    AfterIsolation.rank_twelve_original_two_regular_grades_eight_nine hG hc hn ha hm,
    AfterIsolation.rank_twelve_original_three_marks_six_spokes_impossible hG hc hn ha hm⟩

#print axioms rank_twelve_original_proof_catalogue_cuts
end Erdos151.Order67
