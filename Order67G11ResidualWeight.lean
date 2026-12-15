import Order67G11TriangleLiftCoverage
import Order67G11Colour
import Order67Generalisation12DeletionLuna

/-! Weighted degree sums along arbitrary deletions from the original graph.
The bare label is always inherited from the ambient graph. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph RootedColoring Residual Generalisation12.Luna G11
open scoped Classical

variable {n : Nat} (G : SimpleGraph (Fin n)) (R : Finset (Fin n))

noncomputable def residualW : Nat :=
  2 * ((G.induce (R : Set (Fin n))).edgeFinset.card +
    ((labelOriginal G).forbidden.induce (R : Set (Fin n))).edgeFinset.card)

theorem residualW_sum :
    residualW G R = ∑ x ∈ R, ((R.filter (G.Adj x)).card + (R.filter (Bare G x)).card) := by
  rw [sum_add_distrib,residue_internal_degree_sum]
  have h := residue_internal_degree_sum (G := (labelOriginal G).forbidden) R
  unfold residualW
  rw [Nat.mul_add,← h]
  rfl

theorem residualW_univ :
    residualW G univ = ∑ v, (G.degree v + bareDegree G v) := by
  rw [residualW_sum]
  refine sum_congr rfl (fun v _ => ?_)
  rw [← G.card_neighborFinset_eq_degree]
  have h : univ.filter (G.Adj v) = G.neighborFinset v := by ext; simp
  rw [h]
  rfl

private theorem erase_one (v : Fin n) (hv : v ∈ R) :
    (G.induce (R : Set (Fin n))).edgeFinset.card =
    (G.induce (R.erase v : Set (Fin n))).edgeFinset.card + (R.filter (G.Adj v)).card := by
  have ins := edge_card_induce_insert G v (R.erase v) (notMem_erase v R)
  have neigh : (R.erase v).filter (G.Adj v) = R.filter (G.Adj v) := by
    ext x
    simp only [mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
  rwa [insert_erase hv,neigh] at ins

theorem residualW_step {v : Fin n} (hv : v ∈ R) :
    residualW G R = residualW G (R.erase v) +
      2 * ((R.filter (G.Adj v)).card + (R.filter (Bare G v)).card) := by
  have hf := erase_one (labelOriginal G).forbidden R v hv
  unfold residualW
  rw [erase_one G R v hv,hf]
  change 2 * (_ + (_ + (R.filter (Bare G v)).card)) = _
  omega

theorem residualW_balance :
    residualW G R + 2 * (∑ v ∈ Rᶜ, (G.degree v + bareDegree G v)) =
      residualW G univ + residualW G Rᶜ := by
  have hg := edge_delete_balance G Rᶜ
  have hf := edge_delete_balance (labelOriginal G).forbidden Rᶜ
  have hc : univ \ Rᶜ = R := by ext; simp
  rw [hc] at hg hf
  simp_rw [forbidden_degree_of_original] at hf
  rw [residualW_univ,sum_add_distrib,sum_add_distrib,G.sum_degrees_eq_twice_card_edges]
  have hsum := (labelOriginal G).forbidden.sum_degrees_eq_twice_card_edges
  simp_rw [forbidden_degree_of_original] at hsum
  unfold residualW
  omega

private theorem comparison_lower (J : SimpleGraph R) (ht : J.CliqueFree 3)
    (hc : ∀ T : Finset R, J.IsIndepSet T → T.card ≤ 13) :
    ∃ t, (liftedTriangleRow 13)[R.card]? = some t ∧ t ≤ J.edgeFinset.card := by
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
  obtain ⟨t,hr,he⟩ := lifted_triangle_graph_bound le_rfl K (ht.comap i.toCopy.isContained) hi
  exact ⟨t,hr,he.trans_eq i.card_edgeFinset_eq⟩

theorem residualW_lower (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (good : ∃ c, GoodEdgeColoring
      ((markedGraph (labelOriginal G)).induce (R : Set (Fin n))) c) :
    ∃ t, (liftedTriangleRow 13)[R.card]? = some t ∧ 4*t ≤ residualW G R := by
  let e : R ↪ Fin n := Function.Embedding.subtype _
  let L := induceLabelled (labelOriginal G) R
  have hmark : nonbareGraph G e = markedGraph L := by
    ext a b
    exact (show (markedGraph (labelOriginal G)).Adj a.val b.val ↔
      (nonbareGraph G (Function.Embedding.refl _)).Adj a.val b.val from by
        rw [marked_original_eq_nonbare]).symm
  obtain ⟨c,hc⟩ := good
  have h : GoodEdgeColoring (nonbareGraph G e) c := by rw [hmark]; exact hc
  let J := comparisonGraph G e c h.1
  have ind (b : Bool) (T : Finset R) (hi : (J b).IsIndepSet T) : T.card ≤ 13 := by
    have hs := ambientSafe_of_comparison_indep G e c h b T hi
    have safe : Generalisation12.Luna.Safe L T := by
      constructor
      · intro x hx y hy z hz p
        exact hs.2 hx hy hz p.1 p.2.2 p.2.1.symm
      · intro x hx y hy p
        exact hs.1 hx hy ⟨p.1,fun ⟨w,hxw,hyw⟩ => p.2 ⟨w,hxw.symm,hyw.symm⟩⟩
    simpa using cap _ (safe_induced_lift (labelOriginal G) R T safe)
  have lower (b : Bool) := comparison_lower R (J b) (comparisonGraph_cliqueFree G e c h b) (ind b)
  obtain ⟨t,ht,he⟩ := lower true
  obtain ⟨u,hu,hf⟩ := lower false
  have tu := Option.some.inj (ht.symm.trans hu)
  have counted := comparison_edges_add_nonbare G e c h.1
  have mark : (nonbareGraph G e).edgeFinset.card = (markedGraph L).edgeFinset.card :=
    congrArg (fun A : SimpleGraph R => A.edgeFinset.card) hmark
  have split := graph_edges_eq_forbidden_add_marked L
  change (J true).edgeFinset.card + (J false).edgeFinset.card +
    (nonbareGraph G e).edgeFinset.card = 2 * L.graph.edgeFinset.card at counted
  refine ⟨t,ht,?_⟩
  change 4*t ≤ 2*(L.graph.edgeFinset.card + L.forbidden.edgeFinset.card)
  omega

#print axioms residualW_univ
#print axioms residualW_step
#print axioms residualW_balance
#print axioms residualW_lower
end Erdos151.Order67.G11Core
