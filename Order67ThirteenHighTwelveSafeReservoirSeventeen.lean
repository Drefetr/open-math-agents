import Order67Reduction
import Order67FourFiveDensityEighteen
import Order67FourFiveDensitySeventeen

/-! A K₄-free reservoir with ordinary independence at most four and ambient safe number at most five has at most seventeen vertices. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

theorem safe_five_reservoir_neighborhood {n : Nat} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    (hG : G.CliqueFree 4) (hs : ∀ T ⊆ D, Safe G T → T.card ≤ 5) (v : Fin n) :
    (D.filter (G.Adj v)).card ≤ 5 := by
  classical
  have hSafe : Safe G (G.neighborFinset v) := Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v
  have hN : D.filter (G.Adj v) ⊆ G.neighborFinset v := fun z hz => (G.mem_neighborFinset v z).mpr (mem_filter.mp hz).2
  exact hs _ (filter_subset _ _) ⟨fun a ha b hb c hc => hSafe.1 a (hN ha) b (hN hb) c (hN hc),
    fun a ha b hb => hSafe.2 a (hN ha) b (hN hb)⟩

theorem safe_five_reservoir_induced_edge_bounds {n k d : Nat} {G : SimpleGraph (Fin n)}
    {D R : Finset (Fin n)} (hG : G.CliqueFree 4)
    (hi : ∀ T ⊆ D, G.IsIndepSet T → T.card ≤ 4) (hs : ∀ T ⊆ D, Safe G T → T.card ≤ 5)
    (hR : R ⊆ D) (hk : R.card = k)
    (hd : ∀ (B : SimpleGraph (Fin k)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 5 → d ≤ B.edgeFinset.card) :
    let edges := (G.induce (R : Set (Fin n))).edgeFinset.card
    d ≤ edges ∧ 2*edges ≤ 5*k := by
  classical
  let f : Fin k ≃ R := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hk)).symm
  let B := (G.induce (R : Set (Fin n))).comap f
  let iso : B ≃g G.induce (R : Set (Fin n)) := Iso.comap f _
  let outer : G.induce (R : Set (Fin n)) ↪g G := Embedding.comap (Function.Embedding.subtype _) G
  let emb : B ↪g G := iso.toEmbedding.trans outer
  have hMem (i : Fin k) : emb i ∈ D := hR (f i).property
  have hFree : B.CliqueFree 4 := hG.comap emb.isContained
  have hC : Bᶜ.CliqueFree 5 := by
    intro S hS
    have hInd : B.IsIndepSet S := by simpa only [isClique_compl] using hS.1
    have hSub : S.map emb.toEmbedding ⊆ D := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_map.mp hz
      exact hMem i
    have hMap : G.IsIndepSet (S.map emb.toEmbedding) := by
      intro a ha b hb hab hadj
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
      exact hInd hi hj (fun he => hab (congrArg emb he)) (emb.map_rel_iff.mp hadj)
    have hLim := hi _ hSub hMap
    rw [card_map,hS.2] at hLim
    omega
  have hDeg (i : Fin k) : B.degree i ≤ 5 := by
    have hSub : (B.neighborFinset i).map emb.toEmbedding ⊆ D.filter (G.Adj (emb i)) := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hz
      exact mem_filter.mpr ⟨hMem j,emb.map_rel_iff.mpr ((B.mem_neighborFinset i j).mp hj)⟩
    have hLe := (card_le_card hSub).trans (safe_five_reservoir_neighborhood hG hs (emb i))
    simpa only [card_map,B.card_neighborFinset_eq_degree] using hLe
  have hSum : (∑ i : Fin k, B.degree i) ≤ ∑ _i : Fin k, (5 : Nat) := sum_le_sum (fun i _ => hDeg i)
  rw [B.sum_degrees_eq_twice_card_edges,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hSum
  exact ⟨(hd B hFree hC).trans_eq iso.card_edgeFinset_eq,by rw [← iso.card_edgeFinset_eq]; omega⟩

theorem safe_five_independent_four_reservoir_card_le_seventeen {n : Nat} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    (hG : G.CliqueFree 4) (hi : ∀ T ⊆ D, G.IsIndepSet T → T.card ≤ 4)
    (hs : ∀ T ⊆ D, Safe G T → T.card ≤ 5) : D.card ≤ 17 := by
  by_contra! hn
  obtain ⟨R,hR,h18⟩ := exists_subset_card_eq (show 18 ≤ D.card by omega)
  obtain ⟨hFloor,hRoof⟩ := safe_five_reservoir_induced_edge_bounds hG hi hs hR h18
    (d := 48) (fun _ _ => residual_eighteen_edges_ge_48)
  omega

theorem safe_five_independent_four_seventeen_edges {n : Nat} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    (hG : G.CliqueFree 4) (hi : ∀ T ⊆ D, G.IsIndepSet T → T.card ≤ 4)
    (hs : ∀ T ⊆ D, Safe G T → T.card ≤ 5) (h17 : D.card = 17) :
    let edges := (G.induce (D : Set (Fin n))).edgeFinset.card
    edges = 41 ∨ edges = 42 := by
  obtain ⟨hFloor,hRoof⟩ := safe_five_reservoir_induced_edge_bounds hG hi hs (Subset.rfl : D ⊆ D) h17
    (d := 41) (fun _ _ => residual_seventeen_edges_ge_41)
  dsimp only
  omega

#print axioms safe_five_reservoir_neighborhood
#print axioms safe_five_reservoir_induced_edge_bounds
#print axioms safe_five_independent_four_reservoir_card_le_seventeen
#print axioms safe_five_independent_four_seventeen_edges
end Erdos151.Order67
