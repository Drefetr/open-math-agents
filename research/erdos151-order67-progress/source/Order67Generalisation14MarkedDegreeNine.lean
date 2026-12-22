import Order67Generalisation14OriginalColourExclusion
import Order67Generalisation14DegreeEightAdapter

/-! A noncolourable marked graph has a vertex of marked degree at least nine. -/
namespace Erdos151.Order67.G14
open Finset SimpleGraph Residual RootedColoring
open scoped Classical

theorem marked_degree_at_least_nine_of_grade_cap (G : SimpleGraph (Fin 67)) (hG : G.CliqueFree 4)
    (hc : highCount G≤13) (hn : ∀ T, Safe G T → T.card≤13) (hg : ∀ v, bareDegree G v≤10) :
    ∃ v, 9≤(nonbareGraph G (Function.Embedding.refl _)).degree v := by
  by_contra! h
  let B := nonbareGraph G (Function.Embedding.refl (Fin 67))
  have hB : B.CliqueFree 4 := hG.anti (show B ≤ G from nonbareGraph_le G (Function.Embedding.refl _))
  apply noncolourable_of_grade_at_most_ten G hG hc hn hg
  apply goodEdgeColoring_of_degree_eight (nonbareGraph G (Function.Embedding.refl _)) hB
  intro v
  exact Nat.le_of_lt_succ (h v)

theorem rank_ten_eleven_nine_marked_at_low (G : SimpleGraph (Fin 67)) (hG : G.CliqueFree 4)
    (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=10 ∨ G.indepNum=11) :
    ∃ v, 9≤(nonbareGraph G (Function.Embedding.refl _)).degree v ∧ bareDegree G v≤4 := by
  have hg (v : Fin 67) : bareDegree G v≤10 := by
    rcases ha with h|h
    · exact (bare_degree_le_independence_number G v).trans_eq h
    · exact thirteen_high_rank_eleven_bare_degree_le_ten_round4 hG hc hn h v
  obtain ⟨v,hv⟩ := marked_degree_at_least_nine_of_grade_cap G hG hc.le hn hg
  have split := ordinary_degree_split G v
  have cap : G.degree v≤13 := by
    simpa using hn _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  exact ⟨v,hv,by omega⟩

#print axioms rank_ten_eleven_nine_marked_at_low
#print axioms marked_degree_at_least_nine_of_grade_cap
end Erdos151.Order67.G14
