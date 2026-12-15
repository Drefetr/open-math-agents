import Order67Generalisation14OriginalColourExclusion
import Order67Generalisation14MinimalCore

/-! A physical noncolourable core is supported on low vertices at both lower ranks. -/
namespace Erdos151.Order67.G14
open Finset SimpleGraph Residual RootedColoring
open scoped Classical

theorem rank_ten_eleven_low_ramsey_core (G : SimpleGraph (Fin 67)) (hG : G.CliqueFree 4)
    (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=10 ∨ G.indepNum=11) :
    ∃ Q : SimpleGraph (Fin 67), Q ≤ nonbareGraph G (Function.Embedding.refl _) ∧ Q.CliqueFree 4 ∧
      NoGoodColour Q ∧ (∀ J : SimpleGraph (Fin 67), J ≤ Q → J.edgeFinset.card < Q.edgeFinset.card →
        ∃ c, GoodEdgeColoring J c) ∧ ∀ v, 0<Q.degree v → 8≤Q.degree v ∧ bareDegree G v≤5 := by
  classical
  let B := nonbareGraph G (Function.Embedding.refl (Fin 67))
  have hSub : B≤G := nonbareGraph_le G (Function.Embedding.refl _)
  have hno : NoGoodColour B := rank_ten_eleven_original_noncolourable G hG hc hn ha
  obtain ⟨Q,hQ,h4,hR,hMin,hD⟩ := exists_minimal_uncolourable_core (hG.anti hSub) hno
  refine ⟨Q,hQ,h4,hR,hMin,?_⟩
  intro v hp
  have hd := hD v hp
  have hq := Q.degree_le_of_le (v:=v) hQ
  have hs := ordinary_degree_split G v
  have bound : G.degree v≤13 := by
    simpa using hn (G.neighborFinset v) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  change B.degree v + bareDegree G v = G.degree v at hs
  exact ⟨hd,by omega⟩

#print axioms rank_ten_eleven_low_ramsey_core
end Erdos151.Order67.G14