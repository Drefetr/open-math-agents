import Order67G11PairLoss
import Order67G11PairLimits

/-! Transport the pair certificates to a comparison graph on an arbitrary
retained set. Each cap uses the exact edge count of that graph. -/
namespace Erdos151.Order67.G11.Pair
open Finset SimpleGraph G12 TriangleFloor TriangleTwelve
open scoped Classical

variable {n : Nat} (G : SimpleGraph (Fin n)) (R : Finset (Fin n))

theorem reindex (J : SimpleGraph R) (ht : J.CliqueFree 3)
    (hc : ∀ T : Finset R, J.IsIndepSet T → T.card ≤ 13) :
    Feasible 13 R.card J.edgeFinset.card ∧
    ∀ k : Shape, (∑ x, k.weight (J.degree x)) ≤ limit R.card J.edgeFinset.card k := by
  let f := R.equivFin.symm
  let K := J.comap f
  let i : K ≃g J := SimpleGraph.Iso.comap f J
  have hi (T : Finset (Fin R.card)) (ind : K.IsIndepSet T) : T.card ≤ 13 := by
    have hmap : J.IsIndepSet (T.map f.toEmbedding) := by
      intro a ha b hb ne h
      obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
      exact ind hx hy (fun eq => ne (congrArg f eq)) h
    simpa using hc _ hmap
  have tri := ht.comap i.toCopy.isContained
  refine ⟨⟨K,tri,hi,i.card_edgeFinset_eq⟩,?_⟩
  intro k
  have price := limit_sound K tri hi k
  have edge : K.edgeFinset.card = J.edgeFinset.card := i.card_edgeFinset_eq
  rw [← Equiv.sum_comp i.toEquiv (fun x => k.weight (J.degree x))]
  exact le_trans (sum_le_sum fun v _ => le_of_eq (congrArg k.weight (i.degree_eq v)))
    (price.trans_eq (congrArg (fun e => limit R.card e k) edge))

def Fits (E : Nat) : Prop :=
  Feasible 13 R.card E ∧
  ∀ k : Shape, total G k ≤ limit R.card E k + k.step * removed G R

theorem fits_of_graph (hsub : highSet G ⊆ R) (hb : ∀ v, bareDegree G v ≤ 13)
    (J : SimpleGraph R) (ht : J.CliqueFree 3)
    (hc : ∀ T : Finset R, J.IsIndepSet T → T.card ≤ 13)
    (kept : ∀ x y : R, Bare G x.val y.val → J.Adj x y) :
    Fits G R J.edgeFinset.card := by
  obtain ⟨feasible,bound⟩ := reindex R J ht hc
  refine ⟨feasible,?_⟩
  intro k
  apply (loss_sum G R hsub hb k).trans
  apply Nat.add_le_add_right
  rw [Finset.sum_subtype R (fun _ => Iff.rfl) (fun v => k.weight (bareContacts G R v))]
  exact (sum_le_sum (fun x _ => k.mono (degree_inherit G R kept x))).trans (bound k)

#print axioms reindex
#print axioms fits_of_graph
end Erdos151.Order67.G11.Pair
