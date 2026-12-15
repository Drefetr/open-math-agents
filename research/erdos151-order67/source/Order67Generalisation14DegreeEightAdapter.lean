import Order67Generalisation14DegreeEightProof
import RootedSpokeExtension

namespace Erdos151.Order67.G14

open Erdos151.RootedColoring (GoodEdgeColoring)

/-- Adapt the upstream coloring on unordered pairs to our symmetric ordered-pair predicate. -/
theorem goodEdgeColoring_of_degree_eight {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hdeg : ∀ v, G.degree v ≤ 8) :
    ∃ color : Fin n → Fin n → Bool, GoodEdgeColoring G color := by
  classical
  obtain ⟨c, hc⟩ := DegreeEight.triangleEdgeColorable_of_max_degree_eight G hG (by
    simpa only [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] using hdeg)
  let color (a b : Fin n) := c s(a,b)
  have hsymm (a b : Fin n) : color a b = color b a := congrArg c Sym2.eq_swap
  refine ⟨color, hsymm, ?_⟩
  rintro a b d hab hbd hda ⟨hfirst, hsecond⟩
  have htriangle : G.IsNClique 3 {a,b,d} :=
    SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hda.symm, hbd⟩
  have same {x y : Fin n} (hx : x ∈ ({a,b,d} : Finset (Fin n)))
      (hy : y ∈ ({a,b,d} : Finset (Fin n))) (hne : x ≠ y) : color x y = color a b := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hne rfl).elim
    · rfl
    · exact (hsymm _ _).trans (hfirst.trans hsecond).symm
    · exact hsymm _ _
    · exact (hne rfl).elim
    · exact hfirst.symm
    · exact (hfirst.trans hsecond).symm
    · exact (hsymm _ _).trans hfirst.symm
    · exact (hne rfl).elim
  obtain ⟨⟨x, hx, y, hy, hxy, ht⟩, ⟨u, hu, v, hv, huv, hf⟩⟩ := hc {a,b,d} htriangle
  change color x y = true at ht
  change color u v = false at hf
  have hbad : true = false := ht.symm.trans ((same hx hy hxy).trans ((same hu hv huv).symm.trans hf))
  cases hbad

#print axioms goodEdgeColoring_of_degree_eight
end Erdos151.Order67.G14