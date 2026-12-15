import Order67Generalisation11TriangleDeletion
import Order67G11TriangleValues
import Mathlib.Tactic.IntervalCases
import Order67Generalisation11TriangleInduction

/-! Elementary triangle-free density inputs, obtained at every admissible order. -/
namespace Erdos151.Order67.TriangleFloor
open Finset SimpleGraph
open scoped Classical

private theorem zero_covers : Scalar.Covers (Feasible 0) [0] := by
  intro n E h
  obtain ⟨G,_,hs,_⟩ := h
  have he : n=0 := by
    by_contra! hp
    let v : Fin n := ⟨0,by omega⟩
    have hi : G.IsIndepSet (↑({v} : Finset (Fin n)) : Set (Fin n)) := by simp
    have h := hs _ hi
    simp at h
  subst n
  exact ⟨0,rfl,Nat.zero_le _⟩

private theorem physical_row (s : Nat) (prev : List Nat) (old : Scalar.Covers (Feasible s) prev) :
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

theorem all_triangle_ranks {s : Nat} (hs : s ≤ 13) :
    Scalar.Covers (Feasible s) (G11.triangleRow s) := by
  have h1 : Scalar.Covers (Feasible 1) floors1 := rank_covers (physical_row 0 [0] zero_covers) rank_1_verified
  have h2 : Scalar.Covers (Feasible 2) floors2 := rank_covers (physical_row 1 floors1 h1) rank_2_verified
  have h3 : Scalar.Covers (Feasible 3) floors3 := rank_covers (physical_row 2 floors2 h2) rank_3_verified
  have h4 : Scalar.Covers (Feasible 4) floors4 := rank_covers (physical_row 3 floors3 h3) rank_4_verified
  have h5 : Scalar.Covers (Feasible 5) floors5 := rank_covers (physical_row 4 floors4 h4) rank_5_verified
  have h6 : Scalar.Covers (Feasible 6) floors6 := rank_covers (physical_row 5 floors5 h5) rank_6_verified
  have h7 : Scalar.Covers (Feasible 7) floors7 := rank_covers (physical_row 6 floors6 h6) rank_7_verified
  have h8 : Scalar.Covers (Feasible 8) floors8 := rank_covers (physical_row 7 floors7 h7) rank_8_verified
  have h9 : Scalar.Covers (Feasible 9) floors9 := rank_covers (physical_row 8 floors8 h8) rank_9_verified
  have h10 : Scalar.Covers (Feasible 10) floors10 := rank_covers (physical_row 9 floors9 h9) rank_10_verified
  have h11 : Scalar.Covers (Feasible 11) floors11 := rank_covers (physical_row 10 floors10 h10) rank_11_verified
  have h12 : Scalar.Covers (Feasible 12) floors12 := rank_covers (physical_row 11 floors11 h11) rank_12_verified
  have h13 : Scalar.Covers (Feasible 13) floors13 := rank_covers (physical_row 12 floors12 h12) rank_13_verified
  interval_cases s <;> intro n E h
  · exact zero_covers h
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h
  · exact h5 h
  · exact h6 h
  · exact h7 h
  · exact h8 h
  · exact h9 h
  · exact h10 h
  · exact h11 h
  · exact h12 h
  · exact h13 h

theorem elementary_triangle_floors :
    Scalar.Covers (Feasible 11) floors11 ∧ Scalar.Covers (Feasible 12) floors12 ∧
      Scalar.Covers (Feasible 13) floors13 :=
  ⟨all_triangle_ranks (by decide : 11 ≤ 13), all_triangle_ranks (by decide : 12 ≤ 13),
    all_triangle_ranks (le_refl 13)⟩

theorem triangle_free_order_sixty_seven_edges_ge_318 (G : SimpleGraph (Fin 67))
    (hG : G.CliqueFree 3) (hI : ∀ T : Finset (Fin 67), G.IsIndepSet T → T.card≤13) :
    318 ≤ G.edgeFinset.card := by
  obtain ⟨e,he,hE⟩ := elementary_triangle_floors.2.2
    (show Feasible 13 67 _ from ⟨G,hG,hI,rfl⟩)
  rw [elementary_lookups.1] at he
  exact Option.some.inj he ▸ hE

#print axioms all_triangle_ranks
#print axioms elementary_triangle_floors
#print axioms triangle_free_order_sixty_seven_edges_ge_318
end Erdos151.Order67.TriangleFloor
