import Order67G11PoolData
import Order67G11StarWidthPaint

/-! Comparison lower bound with a bonus for every original star
that survives on the colouring domain. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph RootedColoring Residual Generalisation12.Luna G11 G12
open scoped Classical

variable {n s : Nat} {G : SimpleGraph (Fin n)} {x y z : Fin n} {R : Finset (Fin n)}

variable (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) {floors : List Nat}
    (covered : Scalar.Covers (TriangleFloor.Feasible 13) floors)

include covered in
private theorem width_comparison_lower (J : SimpleGraph R) (ht : J.CliqueFree 3)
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
theorem residualW_width_lower (sub : stars G ⊆ R) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (good : ∃ c, GoodEdgeColoring
      ((markedGraph (labelOriginal G)).induce (R : Set (Fin n))) c) :
    ∃ t, floors[R.card]? = some t ∧ 4*t + starWidth G R ≤ residualW G R + 3*(stars G).card := by
  let e : R ↪ Fin n := Function.Embedding.subtype _
  let L := induceLabelled (labelOriginal G) R
  have hmark : nonbareGraph G e = markedGraph L := by
    ext a b
    exact (show (markedGraph (labelOriginal G)).Adj a.val b.val ↔
      (nonbareGraph G (Function.Embedding.refl _)).Adj a.val b.val from by
        rw [marked_original_eq_nonbare]).symm
  obtain ⟨c,hc⟩ := good
  have h : GoodEdgeColoring (nonbareGraph G e) c := by rw [hmark]; exact hc
  let J := fun b => painted G e c b h.1
  have ind (b : Bool) (T : Finset R) (hi : (J b).IsIndepSet T) : T.card ≤ 13 := by
    have hs := ambientSafe_of_comparison_indep G e _ (paint_good G e c h b) b T hi
    have safe : Generalisation12.Luna.Safe L T := by
      constructor
      · intro x hx y hy z hz p
        exact hs.2 hx hy hz p.1 p.2.2 p.2.1.symm
      · intro x hx y hy p
        exact hs.1 hx hy ⟨p.1,fun ⟨w,hxw,hyw⟩ => p.2 ⟨w,hxw.symm,hyw.symm⟩⟩
    simpa using cap _ (safe_induced_lift (labelOriginal G) R T safe)
  have lower (b : Bool) := width_comparison_lower R covered (J b)
    (comparisonGraph_cliqueFree G e _ (paint_good G e c h b) b) (ind b)
  obtain ⟨t,ht,he⟩ := lower true
  obtain ⟨u,hu,hf⟩ := lower false
  have tu := Option.some.inj (ht.symm.trans hu)
  have counted := painted_count G R c h.1 sub
  have mark : (nonbareGraph G e).edgeFinset.card = (markedGraph L).edgeFinset.card :=
    congrArg (fun A : SimpleGraph R => A.edgeFinset.card) hmark
  have split := graph_edges_eq_forbidden_add_marked L
  change 2*((J true).edgeFinset.card + (J false).edgeFinset.card +
      (nonbareGraph G e).edgeFinset.card) + starWidth G R ≤
    4*L.graph.edgeFinset.card + 3*(stars G).card at counted
  refine ⟨t,ht,?_⟩
  change 4*t + starWidth G R ≤ 2*(L.graph.edgeFinset.card + L.forbidden.edgeFinset.card) +
    3*(stars G).card
  omega

theorem starWidth_univ (X : ∀ v, SharedRoot G v s) :
    (∑ v, starBonus (G.degree v) (bareDegree G v) (X v).I.card) + 3*(stars G).card ≤
      starWidth G univ := by
  have pos (v) (_ : v ∈ univ) (nv : v ∉ stars G) :
      starBonus (G.degree v) (bareDegree G v) (X v).I.card = 0 := by
    unfold starBonus
    split
    next h =>
      have n : ¬4 ≤ G.degree v - bareDegree G v := fun h' => nv (stars_of_shared (X v) h' h)
      omega
    · rfl
  rw [← sum_subset (subset_univ (stars G)) pos, mul_comm, ← smul_eq_mul, ← sum_const,
    ← sum_add_distrib]
  exact sum_le_sum (fun v hv => by
    rw [insideMarked_univ]
    have := (mem_stars.mp hv).1
    unfold starBonus
    split <;> omega)

#print axioms residualW_width_lower
#print axioms starWidth_univ
end Erdos151.Order67.G11Core
