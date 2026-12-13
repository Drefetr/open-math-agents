import Order67Generalisation10ScalarThirteen
import Order67Generalisation10ScalarSumTerra
import Order67PrivateGroups

/-! Reduce both scalar conclusions to the physical retained-neighbour deletion inequality. -/
namespace Erdos151.Order67.Scalar
open SimpleGraph Finset
open scoped Classical

def Feasible (s n E : Nat) : Prop :=
  ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧ (∀ T, Safe G T → T.card ≤ s) ∧ G.edgeFinset.card=E

def RetainedRootDeletion : Prop :=
  ∀ {s n : Nat} (G : SimpleGraph (Fin n)), G.CliqueFree 4 → (∀ T, Safe G T → T.card ≤ s+1) →
    ∀ v, ∃ k≤G.degree v, ∃ E, Feasible s (lowerOrder n (G.degree v) k) E ∧
      (∑ y ∈ G.neighborFinset v,G.degree y)+E ≤
        G.edgeFinset.card+s*k+((G.degree v-k)*(k-1))/2

private theorem zero_covers : Covers (Feasible 0) [0] := by
  intro n E h
  obtain ⟨G,_,hs,_⟩ := h
  have he : n=0 := by
    by_contra! hh
    let v : Fin n := ⟨0,by omega⟩
    have hi : G.IsIndepSet (↑({v} : Finset (Fin n)) : Set (Fin n)) := by simp
    have h := hs _ (safe_of_isIndepSet hi)
    simp at h
  subst n
  exact ⟨0,rfl,Nat.zero_le _⟩

private theorem graph_row_inputs (del : RetainedRootDeletion) (s : Nat) (prev : List Nat)
    (old : Covers (Feasible s) prev) : RowInputs (Feasible (s+1)) (s+1) prev := by
  have degreeBounds {n : Nat} {G : SimpleGraph (Fin n)} (hG : G.CliqueFree 4)
      (hs : ∀ T, Safe G T → T.card ≤ s+1) (v : Fin n) : G.degree v ≤ min (s+1) (n-1) := by
    have hu := hs _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
    rw [G.card_neighborFinset_eq_degree] at hu
    have hn : G.degree v<n := by simpa using G.degree_lt_card_verts v
    exact le_min hu (by omega)
  constructor
  · intro n E m h hm
    obtain ⟨G,hG,hs,_⟩ := h
    let e : Fin m ↪ Fin n := Fin.castLEEmb hm
    refine ⟨_,G.comap e,hG.comap (Embedding.comap e G).isContained,?_,rfl⟩
    intro T hT
    simpa only [card_map] using hs (T.map e) (safe_map_comap e hT)
  · intro n E h
    obtain ⟨G,hG,hs,rfl⟩ := h
    have hsum : (∑ v : Fin n,G.degree v) ≤ ∑ _ : Fin n,(s+1) :=
      sum_le_sum (s:=univ) (g:=fun _ : Fin n => s+1) fun v _ => (degreeBounds hG hs v).trans (min_le_left _ _)
    simpa only [G.sum_degrees_eq_twice_card_edges,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      using hsum
  · intro n E hn h
    obtain ⟨G,hG,hs,_⟩ := h
    let v : Fin n := ⟨0,hn⟩
    obtain ⟨k,hk,t,ht,_⟩ := del G hG hs v
    obtain ⟨e,he,_⟩ := old ht
    exact hasPair_of_witness (degreeBounds hG hs v) hk he
  · intro n E r _ h hall
    obtain ⟨G,hG,hs,rfl⟩ := h
    apply Generalisation10.simple_graph_scalar_sum
    intro v
    obtain ⟨k,hk,t,ht,hr⟩ := del G hG hs v
    obtain ⟨e,he,hle⟩ := old ht
    have hnum := allPairs_inequality hall (degreeBounds hG hs v) hk he
    simp only [charge,Nat.add_sub_cancel] at hnum
    omega

theorem graph_order_and_edges_of_retained_root_deletion (del : RetainedRootDeletion) :
    (∀ {n : Nat} (G : SimpleGraph (Fin n)), G.CliqueFree 4 → (∀ T, Safe G T → T.card≤13) → n≤79) ∧
    (∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 → (∀ T, Safe G T → T.card≤13) → 300≤G.edgeFinset.card) := by
  have h := scalar_through_thirteen zero_covers (graph_row_inputs del)
  exact ⟨fun G hG hs => h.1 (show Feasible 13 _ _ from ⟨G,hG,hs,rfl⟩),
    fun G hG hs => h.2 ⟨G,hG,hs,rfl⟩⟩

#print axioms graph_order_and_edges_of_retained_root_deletion
end Erdos151.Order67.Scalar
