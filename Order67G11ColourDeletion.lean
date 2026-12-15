import Order67G11TriangleTwelveCoverage
import Order67G11RootSums
import Order67G11Colour

/-! On an actual retained child, the two colour comparisons supply
the potential with coefficient 50. Their independence cap drops by one. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph RootedColoring Residual Generalisation12.Luna G12
open scoped Classical

variable {n s : Nat} (G : SimpleGraph (Fin n)) (R : Finset (Fin n))
  {floors : List Nat} (covered : Scalar.Covers (TriangleFloor.Feasible s) floors)

include covered in
private theorem child_comparison_lower (J : SimpleGraph R) (ht : J.CliqueFree 3)
    (hc : ∀ T : Finset R, J.IsIndepSet T → T.card ≤ s) :
    ∃ t, floors[R.card]? = some t ∧ t ≤ J.edgeFinset.card := by
  let f := R.equivFin.symm
  let K := J.comap f
  let i : K ≃g J := SimpleGraph.Iso.comap f J
  have hi (T : Finset (Fin R.card)) (ind : K.IsIndepSet T) : T.card ≤ s := by
    have hmap : J.IsIndepSet (T.map f.toEmbedding) := by
      intro a ha b hb ne h
      obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
      exact ind hx hy (fun eq => ne (congrArg f eq)) h
    simpa using hc _ hmap
  obtain ⟨t,hr,he⟩ := covered (show TriangleFloor.Feasible s R.card _ from
    ⟨K,ht.comap i.toCopy.isContained,hi,rfl⟩)
  exact ⟨t,hr,he.trans_eq i.card_edgeFinset_eq⟩


include covered in
theorem inherited_comparison_bound
    (cap : ∀ T, Generalisation12.Luna.Safe (induceLabelled (labelOriginal G) R) T → T.card ≤ s)
    (good : ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c) :
    100 * Int.ofNat ((floors[R.card]?).getD 0) ≤
      scaledPotential 100 50 (induceLabelled (labelOriginal G) R) := by
  let e : R ↪ Fin n := Function.Embedding.subtype _
  let L := induceLabelled (labelOriginal G) R
  have hmark : nonbareGraph G e = markedGraph L := by
    ext a b
    exact (show (markedGraph (labelOriginal G)).Adj a.val b.val ↔
      (nonbareGraph G (Function.Embedding.refl _)).Adj a.val b.val from by
        rw [marked_original_eq_nonbare]).symm
  obtain ⟨p,hp⟩ := good
  let c := fun a b : R => p a.val b.val
  have h : GoodEdgeColoring (nonbareGraph G e) c := by
    rw [hmark]
    exact ⟨fun a b => hp.1 a.val b.val,fun a b z => hp.2 a.val b.val z.val⟩
  let J := comparisonGraph G e c h.1
  have ind (b : Bool) (T : Finset R) (hi : (J b).IsIndepSet T) : T.card ≤ s := by
    have hs := ambientSafe_of_comparison_indep G e c h b T hi
    apply cap
    constructor
    · intro x hx y hy z hz p'
      exact hs.2 hx hy hz p'.1 p'.2.2 p'.2.1.symm
    · intro x hx y hy p'
      exact hs.1 hx hy ⟨p'.1,fun ⟨w,hxw,hyw⟩ => p'.2 ⟨w,hxw.symm,hyw.symm⟩⟩
  have lower (b : Bool) := child_comparison_lower R covered (J b)
    (comparisonGraph_cliqueFree G e c h b) (ind b)
  obtain ⟨t,ht,he⟩ := lower true
  obtain ⟨u,hu,hf⟩ := lower false
  have tu := Option.some.inj (ht.symm.trans hu)
  have counted := comparison_edges_add_nonbare G e c h.1
  have mark : (nonbareGraph G e).edgeFinset.card = (markedGraph L).edgeFinset.card :=
    congrArg (fun A : SimpleGraph R => A.edgeFinset.card) hmark
  change (J true).edgeFinset.card + (J false).edgeFinset.card +
    (nonbareGraph G e).edgeFinset.card = 2 * L.graph.edgeFinset.card at counted
  rw [ht,Option.getD_some,scaledPotential]
  change 100 * Int.ofNat t ≤ (100 : Int) * L.graph.edgeFinset.card -
    50 * (markedGraph L).edgeFinset.card
  rw [Int.ofNat_eq_natCast]
  omega

theorem colourable_deletion (X : ∀ v, SharedRoot G v 13)
    (good : ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c) :
    0 ≤ ∑ v, deletionTerm n (G.degree v) (G.degree v - bareDegree G v) (X v).I.card
      (tailBound (G.degree v - bareDegree G v) (X v).I.card)
      (received (fun x => (X x).I) v) 50
      (100 * Int.ofNat ((TriangleTwelve.twelve12[n-1-G.degree v+(X v).I.card]?).getD 0)) := by
  let price := fun v => 100 * Int.ofNat
    ((TriangleTwelve.twelve12[n-1-G.degree v+(X v).I.card]?).getD 0)
  have floor (v) : price v ≤ scaledPotential 100 50
      (induceLabelled (labelOriginal G) (rootDeletionVertices G v (X v).I)) := by
    have lower := inherited_comparison_bound G (rootDeletionVertices G v (X v).I)
      TriangleTwelve.cover12 (fun T ht => by have := (X v).drop T ht; omega) good
    rw [(X v).order_eq] at lower
    exact lower
  have hd := sum_deletionTerm (labelOriginal G) 50 (by decide) (fun v => (X v).I)
    (fun v => (X v).selected)
    (fun v => tailBound (G.degree v - bareDegree G v) (X v).I.card)
    (residual_le G X) price floor
  rw [Fintype.card_fin] at hd
  refine hd.trans_eq (sum_congr rfl fun v _ => ?_)
  exact congrArg (fun z => deletionTerm n (G.degree v) z (X v).I.card
    (tailBound (G.degree v - bareDegree G v) (X v).I.card) (received (fun x => (X x).I) v)
    50 (price v)) (marked_degree_eq G v)

#print axioms inherited_comparison_bound
#print axioms colourable_deletion
end Erdos151.Order67.G11
