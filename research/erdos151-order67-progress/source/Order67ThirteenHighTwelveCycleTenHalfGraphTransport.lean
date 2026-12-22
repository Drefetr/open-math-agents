import Mathlib.Combinatorics.SimpleGraph.Clique
import Order67ThirteenHighTwelveCycleTenHalfUnique

namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open scoped Classical

theorem cycle_ten_graph_halves_missing_vertex_unique
    (G : SimpleGraph (Fin 67)) (f : Fin 10 → Fin 67) (hf : Function.Injective f)
    (hEdges : ∀ i j, cycle10Adj i j → G.Adj (f i) (f j))
    (A B : Finset (Fin 10)) (i : Fin 10)
    (hAc : A.card = 5) (hBc : B.card = 5)
    (hAi : G.IsIndepSet (A.image f : Finset (Fin 67)))
    (hBi : G.IsIndepSet (B.image f : Finset (Fin 67)))
    (hiA : i ∉ A) (hiB : i ∉ B) : A.image f = B.image f := by
  have hA : cycle10Independent A := by
    intro a ha b hb hab hAdj
    exact hAi (mem_image_of_mem f ha) (mem_image_of_mem f hb)
      (fun h => hab (hf h)) (hEdges a b hAdj)
  have hB : cycle10Independent B := by
    intro a ha b hb hab hAdj
    exact hBi (mem_image_of_mem f ha) (mem_image_of_mem f hb)
      (fun h => hab (hf h)) (hEdges a b hAdj)
  rw [cycle_ten_independent_five_missing_vertex_unique A B i hAc hBc hA hB hiA hiB]

#print axioms cycle_ten_graph_halves_missing_vertex_unique
end Erdos151.Order67.AfterIsolation
