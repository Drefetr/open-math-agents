import Order67G11PairCompare

/-! The next square weight at order 66 follows already from
a single deletion, using the existing local certificate checker. -/
namespace Erdos151.Order67.G11.Frontier.Transfer
open Finset SimpleGraph Pair
open scoped Classical

def squareLimit (n e : Nat) :=
  if n = 66 ∧ e = 316 then 211 else limit n e .square

set_option maxRecDepth 32000 in
private theorem next_price : priced ⟨13,66,316,.square,211⟩ := by
  refine ⟨⟨16,396,-36,fun d => ⟨-9*(d : Int),0,0,0,9,0⟩⟩,?_⟩
  decide +kernel

private theorem next_bound {n e : Nat} (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3)
    (cap : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ 13)
    (edges : G.edgeFinset.card = e) (sz : n = 66) (edge : e = 316) :
    (∑ v, Shape.square.weight (G.degree v)) ≤ 211 := by
  subst n e
  exact bound_of_priced (s:=11) (by decide) next_price G ht cap edges

theorem weighted {n : Nat} (R : Finset (Fin n)) (J : SimpleGraph R) (ht : J.CliqueFree 3)
    (hc : ∀ T : Finset R, J.IsIndepSet T → T.card ≤ 13) :
    (∑ v, Shape.square.weight (J.degree v)) ≤ squareLimit R.card J.edgeFinset.card := by
  unfold squareLimit
  split
  · next h =>
    let f := R.equivFin.symm
    let K := J.comap f
    let i : K ≃g J := SimpleGraph.Iso.comap f J
    have hi (T : Finset (Fin R.card)) (ind : K.IsIndepSet T) : T.card ≤ 13 := by
      have hmap : J.IsIndepSet (T.map f.toEmbedding) := by
        intro a ha b hb ne g
        obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
        obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
        exact ind hx hy (fun eq => ne (congrArg f eq)) g
      simpa using hc _ hmap
    have tri := ht.comap i.toCopy.isContained
    rw [← Equiv.sum_comp i.toEquiv (fun x => Shape.square.weight (J.degree x))]
    exact le_trans (sum_le_sum fun v _ => le_of_eq (congrArg Shape.square.weight (i.degree_eq v)))
      (next_bound K tri hi i.card_edgeFinset_eq h.1 h.2)
  exact (reindex R J ht hc).2 .square

#print axioms weighted
end Erdos151.Order67.G11.Frontier.Transfer
