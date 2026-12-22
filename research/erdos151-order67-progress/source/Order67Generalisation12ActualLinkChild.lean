import Order67Generalisation12TailBound
import Order67Generalisation12PhysicalLink

/-! An actual deletion carries the same independent set, the link ledger and the high-count loss. -/
namespace Erdos151.Order67.Generalisation12.Luna
open Finset SimpleGraph LinkBounds
open scoped Classical

theorem actual_link_child {V : Type*} [Fintype V] [DecidableEq V] (L : LabelledGraph V)
    [DecidableRel L.graph.Adj] [DecidableRel L.forbidden.Adj] (v : V) (h4 : L.graph.CliqueFree 4)
    (s : Nat) (hs : ∀ A, Safe L A → A.card ≤ s) (hh : 2 ≤ markedDegree L v) :
    let h := markedDegree L v
    ∃ (e : Fin h ↪ V) (F : SimpleGraph (Fin h)) (A : Finset (Fin h)),
      (∀ z, (markedGraph L).Adj v z ↔ ∃ i, e i=z) ∧ L.graph.comap e ≤ F ∧ F.CliqueFree 3 ∧
      F.IsIndepSet A ∧ (∀ B : Finset (Fin h), F.IsIndepSet B → B.card≤A.card) ∧
      let k := A.card
      let δ := (h-1+(k-1))/k
      let m := F.edgeFinset.card
      let w := (F.induce ((univ \ A : Finset (Fin h)) : Set (Fin h))).edgeFinset.card
      let I := A.map e
      let R := rootDeletionVertices L.graph v I
      let J := induceLabelled L R
      (1≤k ∧ k<h ∧ δ≤k ∧ w+k*δ ≤ m ∧
        max ((h*δ+1)/2) (max (k*δ) (min ((3*h+1)/2) (h-1+(h-2-k)^2))) ≤ m) ∧
      (L.graph.induce ((L.graph.neighborFinset v \ I : Finset V) : Set V)).edgeFinset.card ≤ w ∧
      R.card=Fintype.card V-1-L.graph.degree v+k ∧
      highCount J+((highVertices L).filter (L.forbidden.Adj v)).card+
        (if 6≤L.forbidden.degree v then 1 else 0) ≤ highCount L ∧
      ∀ T, Safe J T → T.card+1 ≤ s := by
  classical
  intro h
  obtain ⟨e,row,ht⟩ := actual_marked_link L v h4
  obtain ⟨F,A,sub,tf,sat,ind,mx,old⟩ := choose_link (L.graph.comap e) ht
  let I := A.map e
  have marked (x : V) (hx : x∈I) : (markedGraph L).Adj v x := by
    obtain ⟨i,_,hi⟩ := mem_map.mp hx
    exact (row x).mpr ⟨i,hi⟩
  have near : I⊆L.graph.neighborFinset v :=
    fun x hx => (L.graph.mem_neighborFinset _ _).mpr (marked x hx).1
  have indep : L.graph.IsIndepSet I := by
    intro x hx y hy ne adj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
    exact old hi hj (fun he => ne (congrArg e he)) adj
  refine ⟨e,F,A,row,sub,tf,ind,mx,saturated_link_ledger F hh tf sat A ind mx,
    deleted_tail_bound L v e row F sub A,?_,
    root_deletion_high_budget L v I marked,root_deletion_child_safe_cap L s hs v I near indep marked⟩
  simpa only [I,card_map] using root_deletion_order L v I near

#print axioms actual_link_child
end Erdos151.Order67.Generalisation12.Luna
