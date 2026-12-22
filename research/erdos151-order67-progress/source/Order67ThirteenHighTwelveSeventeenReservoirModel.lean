import Order67ThirteenHighTwelveSeventeenReservoirDegrees

/-! Relabel a real reservoir on seventeen vertices, transporting ambient safety in the required direction. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

structure SafeFiveSeventeen (B : SimpleGraph (Fin 17)) : Prop where
  fourFree : B.CliqueFree 4
  fiveFree : Bᶜ.CliqueFree 5
  safe : ∀ T, Safe B T → T.card ≤ 5

namespace SafeFiveSeventeen
theorem independent_le_four {B : SimpleGraph (Fin 17)} (h : SafeFiveSeventeen B)
    {T : Finset (Fin 17)} (hT : B.IsIndepSet T) : T.card ≤ 4 := by
  by_contra! hBig
  obtain ⟨U,hU,h5⟩ := exists_subset_card_eq (show 5 ≤ T.card by omega)
  apply h.fiveFree U
  refine ⟨?_,h5⟩
  rw [isClique_compl]
  intro i hi j hj hij
  exact hT (hU hi) (hU hj) hij

theorem degree_four_or_five {B : SimpleGraph (Fin 17)} (h : SafeFiveSeventeen B) (v : Fin 17) :
    B.degree v = 4 ∨ B.degree v = 5 := by
  classical
  have hh := safe_five_seventeen_all_degrees_four_or_five (D := univ) h.fourFree
    (fun _ _ => h.independent_le_four) (fun T _ => h.safe T) (by simp) (mem_univ v)
  have hEq : (univ : Finset (Fin 17)).filter (B.Adj v) = B.neighborFinset v := by
    ext i
    simp [B.mem_neighborFinset v i]
  rwa [hEq,B.card_neighborFinset_eq_degree] at hh

theorem edge_cases {B : SimpleGraph (Fin 17)} (h : SafeFiveSeventeen B) :
    B.edgeFinset.card = 41 ∨ B.edgeFinset.card = 42 := by
  classical
  have hFloor := residual_seventeen_edges_ge_41 h.fourFree h.fiveFree
  have hUpper : (∑ z : Fin 17, B.degree z) ≤ ∑ _z : Fin 17, (5 : Nat) :=
    sum_le_sum fun z _ => by rcases h.degree_four_or_five z with hz | hz <;> omega
  rw [B.sum_degrees_eq_twice_card_edges,sum_const,card_univ,Fintype.card_fin] at hUpper
  norm_num at hUpper
  omega
end SafeFiveSeventeen

theorem safe_five_seventeen_model_of_reservoir {n : Nat} {G : SimpleGraph (Fin n)} {R D : Finset (Fin n)}
    (hG : G.CliqueFree 4) (hi : ∀ T ⊆ D, G.IsIndepSet T → T.card ≤ 4)
    (hs : ∀ T ⊆ D, Safe G T → T.card ≤ 5) (hRD : R ⊆ D) (h17 : R.card = 17) :
    ∃ B : SimpleGraph (Fin 17), Nonempty (B ≃g G.induce (R : Set (Fin n))) ∧ SafeFiveSeventeen B := by
  classical
  let f : Fin 17 ≃ R := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using h17)).symm
  let B := (G.induce (R : Set (Fin n))).comap f
  let iso : B ≃g G.induce (R : Set (Fin n)) := Iso.comap f _
  let outer : G.induce (R : Set (Fin n)) ↪g G := Embedding.comap (Function.Embedding.subtype _) G
  let e : B ↪g G := iso.toEmbedding.trans outer
  have hD (T : Finset (Fin 17)) : T.map e.toEmbedding ⊆ D := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    exact hRD (f i).property
  refine ⟨B,⟨iso⟩,hG.comap e.isContained,?_,?_⟩
  · intro T ht
    have hI : B.IsIndepSet T := by simpa only [isClique_compl] using ht.1
    have hMap : G.IsIndepSet (T.map e.toEmbedding) := by
      intro a ha b hb hab hadj
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
      exact hI hi hj (fun he => hab (congrArg e he)) (e.map_rel_iff.mp hadj)
    have hLim := hi _ (hD T) hMap
    rw [card_map,ht.2] at hLim
    omega
  · intro T hSafe
    have hMap : Safe G (T.map e.toEmbedding) := by
      constructor
      · intro a ha b hb c hc ⟨hab,hac,hbc⟩
        obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
        obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
        obtain ⟨k,hk,rfl⟩ := mem_map.mp hc
        exact hSafe.1 i hi j hj k hk ⟨e.map_rel_iff.mp hab,e.map_rel_iff.mp hac,e.map_rel_iff.mp hbc⟩
      · intro a ha b hb hBare
        obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
        obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
        exact hSafe.2 i hi j hj ⟨e.map_rel_iff.mp hBare.1,fun ⟨w,hw,hv⟩ =>
          hBare.2 ⟨e w,e.map_rel_iff.mpr hw,e.map_rel_iff.mpr hv⟩⟩
    simpa only [card_map] using hs _ (hD T) hMap

#print axioms SafeFiveSeventeen.independent_le_four
#print axioms SafeFiveSeventeen.degree_four_or_five
#print axioms SafeFiveSeventeen.edge_cases
#print axioms safe_five_seventeen_model_of_reservoir
end Erdos151.Order67
