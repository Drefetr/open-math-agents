import Order67ThirteenHighTwelvePositiveNineCoreCovered
import Order67ThirteenHighTwelveAtMostThreeMarks

namespace Erdos151.Order67.HighCut
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

def PositiveNineCorePresentation (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) : Prop :=
    let M := H.filter fun u => spokes G H u = 8
    ∃ (X : Finset (Fin 67)) (k : Fin 1897) (e : Fin 9 ↪ Fin 67)
      (f : Fin (4 - M.card) ↪ Fin 67)
      (rows : Fin (4 - M.card) → Finset (Fin 9))
      (edges : Fin (4 - M.card) → Fin (4 - M.card) → Bool),
      X ⊆ H \ M ∧ X.card = 9 ∧ univ.map e = X ∧
      (∀ i j, (atlasGraphAtNine k).Adj i j ↔ Bare G (e i) (e j)) ∧
      univ.map f = (H \ X) \ M ∧
      (∀ i j, j ∈ rows i ↔ Bare G (f i) (e j)) ∧
      (∀ i j, edges i j = true ↔ Bare G (f i) (f j)) ∧
      (∀ u ∈ M, ∀ v ∈ H, ¬ Bare G u v) ∧
      (∀ i, AtlasIndependentMask (atlasGraphAtNine k) (rows i)) ∧
      (∀ i j, edges i j = true → Disjoint (rows i) (rows j)) ∧
      (∀ i j k, edges i j = true → edges j k = true → edges k i = true → False)

theorem rank_twelve_original_positive_nine_core {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    1 ≤ (H.filter fun z => spokes G H z = 8).card → PositiveNineCorePresentation G H := by
  intro H hm
  have h := AfterIsolation.original_graph_after_isolation hG hc hn ha hm
  have hThree := thirteen_high_rank_twelve_eight_spoke_count_le_three hG hc hn ha
  exact positive_marks_nine_core_covered (G := G) (H := H) hc h (hThree.trans (by decide))

#print axioms rank_twelve_original_positive_nine_core
end Erdos151.Order67.HighCut
