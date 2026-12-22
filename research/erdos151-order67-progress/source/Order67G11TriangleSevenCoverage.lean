import Order67G11TriangleSevenAverage
import Order67G11TriangleSevenShort
import Order67G11TriangleSevenData

/-! Propagate the order-26 and order-27 improvements through the triangle-free degree recurrence. -/
namespace Erdos151.Order67.G11.TriangleSeven
open TriangleFloor Finset SimpleGraph
open scoped Classical

theorem cover8 : Scalar.Covers (Feasible 8) sevenFloors8 := by
  intro n E hf
  by_cases h : 27 = n
  · subst n
    exact ⟨59, rfl, lift8 hf⟩
  unfold sevenFloors8
  rw [List.getElem?_set_ne h]
  by_cases g : 26 = n
  · subst n
    exact ⟨52,rfl,lift826 hf⟩
  rw [List.getElem?_set_ne g]
  exact lifted_triangle_covered (by decide : 8 ≤ 13) hf

theorem seven_covered {s : Nat} (hs : s ≤ 13) :
    Scalar.Covers (Feasible s) (sevenRow s) := by
  have cover9 : Scalar.Covers (Feasible 9) sevenFloors9 :=
    rank_covers (lifted_inputs 8 sevenFloors8 cover8) checked9
  have cover10 : Scalar.Covers (Feasible 10) sevenFloors10 :=
    rank_covers (lifted_inputs 9 sevenFloors9 cover9) checked10
  have cover11 : Scalar.Covers (Feasible 11) sevenFloors11 :=
    rank_covers (lifted_inputs 10 sevenFloors10 cover10) checked11
  have cover12 : Scalar.Covers (Feasible 12) sevenFloors12 :=
    rank_covers (lifted_inputs 11 sevenFloors11 cover11) checked12
  have cover13 : Scalar.Covers (Feasible 13) sevenFloors13 :=
    rank_covers (lifted_inputs 12 sevenFloors12 cover12) checked13
  interval_cases s <;> intro n E hf
  · exact lifted_triangle_covered (by decide : 0 ≤ 13) hf
  · exact lifted_triangle_covered (by decide : 1 ≤ 13) hf
  · exact lifted_triangle_covered (by decide : 2 ≤ 13) hf
  · exact lifted_triangle_covered (by decide : 3 ≤ 13) hf
  · exact lifted_triangle_covered (by decide : 4 ≤ 13) hf
  · exact lifted_triangle_covered (by decide : 5 ≤ 13) hf
  · exact lifted_triangle_covered (by decide : 6 ≤ 13) hf
  · exact lifted_triangle_covered (by decide : 7 ≤ 13) hf
  · exact cover8 hf
  · exact cover9 hf
  · exact cover10 hf
  · exact cover11 hf
  · exact cover12 hf
  · exact cover13 hf

theorem seven_graph_bound {n s : Nat} (hs : s ≤ 13) (G : SimpleGraph (Fin n))
    (ht : G.CliqueFree 3)
    (hc : ∀ T : Finset (Fin n), G.IsIndepSet T → T.card ≤ s) :
    ∃ t, (sevenRow s)[n]? = some t ∧ t ≤ G.edgeFinset.card :=
  seven_covered hs (show Feasible s n _ from ⟨G, ht, hc, rfl⟩)

theorem seven67 (G : SimpleGraph (Fin 67)) (ht : G.CliqueFree 3)
    (hc : ∀ T : Finset (Fin 67), G.IsIndepSet T → T.card ≤ 13) :
    325 ≤ G.edgeFinset.card := by
  obtain ⟨t,hf,he⟩ := seven_graph_bound (by decide : 13 ≤ 13) G ht hc
  change some 325 = some t at hf
  exact Option.some.inj hf ▸ he

#print axioms seven_covered
#print axioms seven67
end Erdos151.Order67.G11.TriangleSeven
