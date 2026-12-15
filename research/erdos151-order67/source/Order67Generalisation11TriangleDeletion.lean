import Order67Generalisation10RootLunaLedger
import Order67Generalisation10ScalarSumTerra

/-! Delete a closed neighbourhood in an ordinary triangle-free graph. -/
namespace Erdos151.Order67.TriangleFloor
open Finset SimpleGraph
open scoped Classical

def Feasible (s n E : Nat) : Prop :=
  ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ (∀ T : Finset (Fin n), G.IsIndepSet T → T.card ≤ s) ∧
    G.edgeFinset.card = E

theorem degree_bounds {n s : Nat} (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3)
    (hc : ∀ T : Finset (Fin n), G.IsIndepSet T → T.card ≤ s) (v : Fin n) :
    G.degree v ≤ min s (n-1) := by
  have h := hc (G.neighborFinset v) (by simpa using G.isIndepSet_neighborSet_of_triangleFree ht v)
  rw [G.card_neighborFinset_eq_degree] at h
  have hh := G.degree_lt_card_verts v
  simp only [Fintype.card_fin] at hh
  exact le_min h (by omega)

theorem physical_degree_deletion {n s : Nat} (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3)
    (hc : ∀ T : Finset (Fin n), G.IsIndepSet T → T.card ≤ s+1) (v : Fin n) :
    ∃ E, Feasible s (n-1-G.degree v) E ∧
      (∑ y ∈ G.neighborFinset v, G.degree y) + E = G.edgeFinset.card := by
  classical
  let S := Gᶜ.neighborFinset v
  let N := G.neighborFinset v
  let q := n-1-G.degree v
  have hSc : S.card=q := by
    rw [show S=Gᶜ.neighborFinset v from rfl,Gᶜ.card_neighborFinset_eq_degree,G.degree_compl,Fintype.card_fin]
  let f : Fin q ≃ S := (Fintype.equivFinOfCardEq (by simp [hSc])).symm
  let e : Fin q ↪ Fin n := f.toEmbedding.trans (Function.Embedding.subtype _)
  let J := G.comap e
  letI : DecidableRel J.Adj := fun a b => Classical.propDecidable (J.Adj a b)
  have hJ : J.CliqueFree 3 := ht.comap (Embedding.comap e G).isContained
  have hEmb (i : Fin q) : e i ∈ S := (f i).property
  have hCap (T : Finset (Fin q)) (hi : J.IsIndepSet T) : T.card ≤ s := by
    let D := T.map e
    have hSub : D ⊆ S := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact hEmb i
    have hind : G.IsIndepSet (D : Set (Fin n)) := by
      intro a ha b hb hab hadj
      obtain ⟨i,hiT,rfl⟩ := mem_map.mp ha
      obtain ⟨j,hjT,rfl⟩ := mem_map.mp hb
      exact hi hiT hjT (fun he => hab (congrArg e he)) hadj
    have hMiss (x : Fin n) (hx : x∈D) : ¬G.Adj v x :=
      ((Gᶜ.mem_neighborFinset _ _).mp (hSub hx)).2
    have hv : v ∉ D := fun hx => Gᶜ.irrefl ((Gᶜ.mem_neighborFinset _ _).mp (hSub hx))
    have hI : G.IsIndepSet (↑(insert v D) : Set (Fin n)) := by
      intro a ha b hb hne hadj
      rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
      · exact hne rfl
      · exact hMiss _ hb hadj
      · exact hMiss _ ha hadj.symm
      · exact hind ha hb hne hadj
    have hSize := hc (insert v D) hI
    rw [card_insert_of_notMem hv] at hSize
    have hD : D.card=T.card := card_map _
    omega
  have hN : G.IsIndepSet (N : Set (Fin n)) := by simpa [N] using G.isIndepSet_neighborSet_of_triangleFree ht v
  have hBot : G.induce (N : Set (Fin n))=⊥ := by
    ext a b
    exact ⟨fun he => (hN a.property b.property (show (a:Fin n) ≠ (b:Fin n) from (show G.Adj (a:Fin n) (b:Fin n) from he).ne) he).elim,fun h => h.elim⟩
  have hZero : (G.induce (N : Set (Fin n))).edgeFinset.card=0 := by simp [hBot]
  have hRow (x : Fin n) (hx : x∈N) : G.degree x = 1+(S.filter (G.Adj x)).card := by
    have hz : N.filter (G.Adj x)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hyN,hxy⟩ := mem_filter.mp hy
      exact hN hx hyN hxy.ne hxy
    have h := residual_root_neighbor_degree G v x ((G.mem_neighborFinset _ _).mp hx)
    change G.degree x = 1+(N.filter (G.Adj x)).card+(S.filter (G.Adj x)).card at h
    simpa [hz] using h
  have hSum := sum_congr rfl hRow
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at hSum
  have hNcard : N.card = G.degree v := G.card_neighborFinset_eq_degree v
  have hParts := residual_root_edge_partition G v
  change G.edgeFinset.card = G.degree v + (G.induce (N : Set (Fin n))).edgeFinset.card +
    (G.induce (S : Set (Fin n))).edgeFinset.card + ∑ x ∈ N,(S.filter (G.Adj x)).card at hParts
  have hId : (∑ y ∈ N,G.degree y) + (G.induce (S : Set (Fin n))).edgeFinset.card = G.edgeFinset.card := by omega
  have iso : J ≃g G.induce (S : Set (Fin n)) := ⟨f,Iff.rfl⟩
  refine ⟨J.edgeFinset.card,⟨J,hJ,hCap,rfl⟩,?_⟩
  rw [iso.card_edgeFinset_eq]
  exact hId

#print axioms degree_bounds
#print axioms physical_degree_deletion
end Erdos151.Order67.TriangleFloor