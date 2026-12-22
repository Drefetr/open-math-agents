import Order67G11PairCompare
import Order67G11LeafWidth

/-! Use the smaller of the two star- and leaf-optimised comparisons.
The edge count and all three degree bounds refer to this same graph. -/
namespace Erdos151.Order67.G11.Pair
open Finset SimpleGraph RootedColoring Residual Generalisation12.Luna G11Core G12
open scoped Classical

variable {n : Nat} (G : SimpleGraph (Fin n)) (R : Finset (Fin n))

theorem comparison_fits (hs : highSet G ⊆ R) (hb : ∀ v, bareDegree G v ≤ 13)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (c : R → R → Bool)
    (h : GoodEdgeColoring (nonbareGraph G (Function.Embedding.subtype (· ∈ R))) c)
    (b : Bool) :
    Fits G R (comparisonGraph G (Function.Embedding.subtype (· ∈ R)) c h.1 b).edgeFinset.card := by
  let e : R ↪ Fin n := Function.Embedding.subtype _
  let L := induceLabelled (labelOriginal G) R
  apply fits_of_graph G R hs hb _ (comparisonGraph_cliqueFree G e c h b)
  · intro T hi
    have ok := ambientSafe_of_comparison_indep G e c h b T hi
    have safe : Generalisation12.Luna.Safe L T := by
      constructor
      · intro x hx y hy z hz p
        exact ok.2 hx hy hz p.1 p.2.2 p.2.1.symm
      · intro x hx y hy p
        exact ok.1 hx hy ⟨p.1,fun ⟨w,hxw,hyw⟩ => p.2 ⟨w,hxw.symm,hyw.symm⟩⟩
    simpa using cap _ (safe_induced_lift (labelOriginal G) R T safe)
  · intro x y p
    exact Or.inl ⟨p.1,fun ⟨w,hxw,hyw⟩ => p.2 ⟨w,hxw.symm,hyw.symm⟩⟩

theorem mark_eq :
    nonbareGraph G (Function.Embedding.subtype (· ∈ R)) =
      markedGraph (induceLabelled (labelOriginal G) R) := by
  ext a b
  exact (show (markedGraph (labelOriginal G)).Adj a.val b.val ↔
    (nonbareGraph G (Function.Embedding.refl _)).Adj a.val b.val from by
      rw [marked_original_eq_nonbare]).symm

theorem leaf_fits (hs : highSet G ⊆ R) (hb : ∀ v, bareDegree G v ≤ 13)
    (sub : quiet G ⊆ R) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (good : ∃ c, GoodEdgeColoring
      ((markedGraph (labelOriginal G)).induce (R : Set (Fin n))) c) :
    ∃ E, Fits G R E ∧ 12*E + leafWidth G R ≤ 3*residualW G R + 9*(stars G).card := by
  let e : R ↪ Fin n := Function.Embedding.subtype _
  let L := induceLabelled (labelOriginal G) R
  have hmark : nonbareGraph G e = markedGraph L := mark_eq G R
  obtain ⟨c,hc⟩ := good
  have h : GoodEdgeColoring (nonbareGraph G e) c := by rw [hmark]; exact hc
  obtain ⟨P⟩ := leaf_plan G e c h
  let J := fun b => P.comparison b h.1
  have lower (b : Bool) : Fits G R (J b).edgeFinset.card :=
    comparison_fits G R hs hb cap (P.dye b) (P.dye_good h b) b
  have counted := leaf_count G R c h.1 sub P
  have mark : (nonbareGraph G e).edgeFinset.card = (markedGraph L).edgeFinset.card :=
    congrArg (fun A : SimpleGraph R => A.edgeFinset.card) hmark
  have split := graph_edges_eq_forbidden_add_marked L
  change 6*((J true).edgeFinset.card + (J false).edgeFinset.card +
      (nonbareGraph G e).edgeFinset.card) + leafWidth G R ≤
    12*L.graph.edgeFinset.card + 9*(stars G).card at counted
  obtain ⟨b,small⟩ : ∃ b : Bool, 2 * (J b).edgeFinset.card ≤
      (J true).edgeFinset.card + (J false).edgeFinset.card := by
    rcases le_total (J true).edgeFinset.card (J false).edgeFinset.card with a|a
    · exact ⟨true,by omega⟩
    · exact ⟨false,by omega⟩
  refine ⟨_,lower b,?_⟩
  change _ ≤ 3*(2*(L.graph.edgeFinset.card + L.forbidden.edgeFinset.card)) +
    9*(stars G).card
  omega

#print axioms comparison_fits
#print axioms leaf_fits
end Erdos151.Order67.G11.Pair
