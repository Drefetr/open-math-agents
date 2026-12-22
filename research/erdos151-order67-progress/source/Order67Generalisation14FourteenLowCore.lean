import Order67Generalisation11CoreOrderFourteen
import Order67Generalisation14LowRamseyCore

namespace Erdos151.Order67.G14
open Finset SimpleGraph Residual
open scoped Classical

theorem rank_ten_eleven_fourteen_low_ramsey_core (G : SimpleGraph (Fin 67)) (hG : G.CliqueFree 4)
    (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=10 ∨ G.indepNum=11) :
    ∃ Q : SimpleGraph (Fin 67), Q ≤ nonbareGraph G (Function.Embedding.refl _) ∧ Q.CliqueFree 4 ∧
      NoGoodColour Q ∧ 14≤(G11Core.active Q).card ∧
      ∀ v∈G11Core.active Q, 8≤Q.degree v ∧ bareDegree G v≤5 := by
  obtain ⟨Q,hQ,h4,hR,_,hd⟩ := rank_ten_eleven_low_ramsey_core G hG hc hn ha
  exact ⟨Q,hQ,h4,hR,G11Core.fourteen_active_of_uncolourable Q h4 hR (fun v hv => (hd v hv).1),
    fun v hv => hd v (mem_filter.mp hv).2⟩

#print axioms rank_ten_eleven_fourteen_low_ramsey_core
end Erdos151.Order67.G14