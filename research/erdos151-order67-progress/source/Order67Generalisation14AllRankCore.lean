import Order67Generalisation14PhysicalCoreSize
import Order67Generalisation14ColourableCutoff

/-! The marked-core constraints hold in the original graph at every remaining independence rank. -/
namespace Erdos151.Order67.G14
open Finset SimpleGraph Residual RootedColoring
open scoped Classical

theorem original_counterexample_large_marked_core (G : SimpleGraph (Fin 67)) (hG : G.CliqueFree 4)
    (hc : highCount G≤13) (hn : ∀ T, Safe G T → T.card≤13) :
    ∃ Q : SimpleGraph (Fin 67), Q≤nonbareGraph G (Function.Embedding.refl _) ∧ Q.CliqueFree 4 ∧
      NoGoodColour Q ∧ 14≤(G11Core.active Q).card ∧ 57≤Q.edgeFinset.card ∧
      (∀ v∈G11Core.active Q, 8≤Q.degree v ∧ bareDegree G v≤5) ∧
      ∃ v∈G11Core.active Q, 9≤Q.degree v ∧ bareDegree G v≤4 := by
  classical
  let B := nonbareGraph G (Function.Embedding.refl (Fin 67))
  have no : NoGoodColour B := by
    intro good
    obtain ⟨T,h14,hs⟩ := safe_fourteen_of_colourable_at_most_thirteen_high G hG hc good
    have h13 := hn T hs
    omega
  have sub : B≤G := nonbareGraph_le G (Function.Embedding.refl _)
  obtain ⟨Q,hSub,h4,hQ,_,d⟩ := exists_minimal_uncolourable_core (hG.anti sub) no
  have active := G11Core.fourteen_active_of_uncolourable Q h4 hQ d
  have row (v : Fin 67) (hv : v∈G11Core.active Q) : 8≤Q.degree v :=
    d v (mem_filter.mp hv).2
  obtain ⟨edges,v,hm,nine⟩ := edge_count_of_ramsey_core Q h4 hQ active row
  have bound (x : Fin 67) : Q.degree x+bareDegree G x≤13 := by
    have degree := Q.degree_le_of_le (v:=x) hSub
    have split := ordinary_degree_split G x
    change B.degree x+bareDegree G x=G.degree x at split
    have cap : G.degree x≤13 := by simpa using hn _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
    omega
  exact ⟨Q,hSub,h4,hQ,active,edges,fun x hx => ⟨row x hx,by have := bound x; have := row x hx; omega⟩,
    v,hm,nine,by have := bound v; omega⟩

#print axioms original_counterexample_large_marked_core
end Erdos151.Order67.G14