import Order67G11LeafLedger

/-! Comparison lower bound with a bonus for every original star
and a two-thirds allowance for each intact marked degree-two triangle root
that survives on the colouring domain. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph RootedColoring Residual Generalisation12.Luna G11 G12
open scoped Classical

variable {n s : Nat} {G : SimpleGraph (Fin n)} {x y z : Fin n} {R : Finset (Fin n)}

variable (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) {floors : List Nat}
    (covered : Scalar.Covers (TriangleFloor.Feasible 13) floors)

include covered in
private theorem leaf_comparison_lower (J : SimpleGraph R) (ht : J.CliqueFree 3)
    (hc : ∀ T : Finset R, J.IsIndepSet T → T.card ≤ 13) :
    ∃ t, floors[R.card]? = some t ∧ t ≤ J.edgeFinset.card := by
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
  obtain ⟨t,hr,he⟩ := covered (show TriangleFloor.Feasible 13 R.card _ from
    ⟨K,ht.comap i.toCopy.isContained,hi,rfl⟩)
  exact ⟨t,hr,he.trans_eq i.card_edgeFinset_eq⟩

include covered in
theorem residualW_leaf_lower (sub : quiet G ⊆ R) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (good : ∃ c, GoodEdgeColoring
      ((markedGraph (labelOriginal G)).induce (R : Set (Fin n))) c) :
    ∃ t, floors[R.card]? = some t ∧ 12*t + leafWidth G R ≤ 3*residualW G R + 9*(stars G).card := by
  let e : R ↪ Fin n := Function.Embedding.subtype _
  let L := induceLabelled (labelOriginal G) R
  have hmark : nonbareGraph G e = markedGraph L := by
    ext a b
    exact (show (markedGraph (labelOriginal G)).Adj a.val b.val ↔
      (nonbareGraph G (Function.Embedding.refl _)).Adj a.val b.val from by
        rw [marked_original_eq_nonbare]).symm
  obtain ⟨c,hc⟩ := good
  have h : GoodEdgeColoring (nonbareGraph G e) c := by rw [hmark]; exact hc
  obtain ⟨P⟩ := leaf_plan G e c h
  let J := fun b => P.comparison b h.1
  have ind (b : Bool) (T : Finset R) (hi : (J b).IsIndepSet T) : T.card ≤ 13 := by
    have hs := ambientSafe_of_comparison_indep G e _ (P.dye_good h b) b T hi
    have safe : Generalisation12.Luna.Safe L T := by
      constructor
      · intro x hx y hy z hz p
        exact hs.2 hx hy hz p.1 p.2.2 p.2.1.symm
      · intro x hx y hy p
        exact hs.1 hx hy ⟨p.1,fun ⟨w,hxw,hyw⟩ => p.2 ⟨w,hxw.symm,hyw.symm⟩⟩
    simpa using cap _ (safe_induced_lift (labelOriginal G) R T safe)
  have lower (b : Bool) := leaf_comparison_lower R covered (J b)
    (comparisonGraph_cliqueFree G e _ (P.dye_good h b) b) (ind b)
  obtain ⟨t,ht,he⟩ := lower true
  obtain ⟨u,hu,hf⟩ := lower false
  have tu := Option.some.inj (ht.symm.trans hu)
  have counted := leaf_count G R c h.1 sub P
  have mark : (nonbareGraph G e).edgeFinset.card = (markedGraph L).edgeFinset.card :=
    congrArg (fun A : SimpleGraph R => A.edgeFinset.card) hmark
  have split := graph_edges_eq_forbidden_add_marked L
  change 6*((J true).edgeFinset.card + (J false).edgeFinset.card +
      (nonbareGraph G e).edgeFinset.card) + leafWidth G R ≤
    12*L.graph.edgeFinset.card + 9*(stars G).card at counted
  refine ⟨t,ht,?_⟩
  change 12*t + leafWidth G R ≤ 3*(2*(L.graph.edgeFinset.card + L.forbidden.edgeFinset.card)) +
    9*(stars G).card
  omega

#print axioms residualW_leaf_lower
end Erdos151.Order67.G11Core
