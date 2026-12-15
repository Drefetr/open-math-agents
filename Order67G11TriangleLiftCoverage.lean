import Order67G11TriangleLiftData
import Order67G11TriangleLift

/-! Propagate the local triangle-free improvements via the degree-sum recurrence. -/
namespace Erdos151.Order67.G11
open TriangleFloor Finset SimpleGraph
open scoped Classical

private theorem lifted_inputs (s : Nat) (prev : List Nat) (old : Scalar.Covers (Feasible s) prev) :
    RowInputs (Feasible (s+1)) (s+1) prev := by
  constructor
  · intro n E m h hm
    obtain ⟨G,hG,hc,_⟩ := h
    let e : Fin m ↪ Fin n := Fin.castLEEmb hm
    refine ⟨_,G.comap e,hG.comap (Embedding.comap e G).isContained,?_,rfl⟩
    intro T hT
    have hi : G.IsIndepSet (↑(T.map e) : Set (Fin n)) := by
      intro a ha b hb hne hadj
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
      exact hT hi hj (fun eq => hne (congrArg e eq)) hadj
    simpa using hc (T.map e) hi
  · intro n E h
    obtain ⟨G,hG,hc,rfl⟩ := h
    have hSum := sum_le_sum (s:=univ) (g:=fun _ : Fin n => s+1)
      (fun v _ => (degree_bounds G hG hc v).trans (min_le_left _ _))
    simpa only [G.sum_degrees_eq_twice_card_edges,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using hSum
  · intro n E hn h
    obtain ⟨G,hG,hc,_⟩ := h
    let v : Fin n := ⟨0,hn⟩
    obtain ⟨_,hF,_⟩ := physical_degree_deletion G hG hc v
    obtain ⟨f,hf,_⟩ := old hF
    exact has_pair_of_degree (degree_bounds G hG hc v) hf
  · intro n E r _ h hall
    obtain ⟨G,hG,hc,rfl⟩ := h
    apply Generalisation10.simple_graph_scalar_sum
    intro v
    obtain ⟨e,hF,heq⟩ := physical_degree_deletion G hG hc v
    obtain ⟨f,hf,hfe⟩ := old hF
    have hnum := degree_inequality hall (degree_bounds G hG hc v) hf
    omega

private theorem cover5 : Scalar.Covers (Feasible 5) lifted5 := by
  intro n E hf
  by_cases h : 14 = n
  · subst n
    exact ⟨20, rfl, lift5 hf⟩
  · unfold lifted5
    rw [List.getElem?_set_ne h]
    exact triangle_covered (by decide : 5 ≤ 13) hf

private theorem cover6 : Scalar.Covers (Feasible 6) lifted6 := by
  intro n E hf
  by_cases h : 17 = n
  · subst n
    exact ⟨25, rfl, lift6 hf⟩
  · unfold lifted6
    rw [List.getElem?_set_ne h]
    exact rank_covers (lifted_inputs 5 lifted5 cover5) lifted6_checked hf

theorem lifted_triangle_covered {s : Nat} (hs : s ≤ 13) :
    Scalar.Covers (Feasible s) (liftedTriangleRow s) := by
  have cover7 : Scalar.Covers (Feasible 7) lifted7 :=
    rank_covers (lifted_inputs 6 lifted6 cover6) lifted7_checked
  have cover8 : Scalar.Covers (Feasible 8) lifted8 :=
    rank_covers (lifted_inputs 7 lifted7 cover7) lifted8_checked
  have cover9 : Scalar.Covers (Feasible 9) lifted9 :=
    rank_covers (lifted_inputs 8 lifted8 cover8) lifted9_checked
  have cover10 : Scalar.Covers (Feasible 10) lifted10 :=
    rank_covers (lifted_inputs 9 lifted9 cover9) lifted10_checked
  have cover11 : Scalar.Covers (Feasible 11) lifted11 :=
    rank_covers (lifted_inputs 10 lifted10 cover10) lifted11_checked
  have cover12 : Scalar.Covers (Feasible 12) lifted12 :=
    rank_covers (lifted_inputs 11 lifted11 cover11) lifted12_checked
  have cover13 : Scalar.Covers (Feasible 13) lifted13 :=
    rank_covers (lifted_inputs 12 lifted12 cover12) lifted13_checked
  interval_cases s <;> intro n E hf
  · exact triangle_covered (by decide : 0 ≤ 13) hf
  · exact triangle_covered (by decide : 1 ≤ 13) hf
  · exact triangle_covered (by decide : 2 ≤ 13) hf
  · exact triangle_covered (by decide : 3 ≤ 13) hf
  · exact triangle_covered (by decide : 4 ≤ 13) hf
  · exact cover5 hf
  · exact cover6 hf
  · exact cover7 hf
  · exact cover8 hf
  · exact cover9 hf
  · exact cover10 hf
  · exact cover11 hf
  · exact cover12 hf
  · exact cover13 hf

theorem lifted_triangle_graph_bound {n s : Nat} (hs : s ≤ 13) (G : SimpleGraph (Fin n))
    (ht : G.CliqueFree 3)
    (hc : ∀ T : Finset (Fin n), G.IsIndepSet T → T.card ≤ s) :
    ∃ t, (liftedTriangleRow s)[n]? = some t ∧ t ≤ G.edgeFinset.card :=
  lifted_triangle_covered hs (show Feasible s n _ from ⟨G, ht, hc, rfl⟩)

theorem lifted60 (G : SimpleGraph (Fin 60)) (ht : G.CliqueFree 3)
    (hc : ∀ T : Finset (Fin 60), G.IsIndepSet T → T.card ≤ 12) :
    276 ≤ G.edgeFinset.card := by
  obtain ⟨t,hf,he⟩ := lifted_triangle_graph_bound (by decide : 12 ≤ 13) G ht hc
  rw [lifted_lookups.1] at hf
  exact Option.some.inj hf ▸ he

theorem lifted67 (G : SimpleGraph (Fin 67)) (ht : G.CliqueFree 3)
    (hc : ∀ T : Finset (Fin 67), G.IsIndepSet T → T.card ≤ 13) :
    324 ≤ G.edgeFinset.card := by
  obtain ⟨t,hf,he⟩ := lifted_triangle_graph_bound (by decide : 13 ≤ 13) G ht hc
  rw [lifted_lookups.2] at hf
  exact Option.some.inj hf ▸ he

#print axioms lifted_triangle_covered
#print axioms lifted60
#print axioms lifted67
end Erdos151.Order67.G11
