import Order67G11ThirdDebit
import Order67G11SquareLimit
import Order67G11PairLeaf

/-! Price one comparison, retaining exactly the leaves whose selected
colour has a surviving spoke. -/
namespace Erdos151.Order67.G11.Frontier.Transfer.Third
open Finset SimpleGraph RootedColoring Residual Generalisation12.Luna G11 G12 G11Core Pair
open scoped Classical

variable (G : SimpleGraph (Fin 67)) (R : Finset (Fin 67))

theorem comparison (hs : highSet G ⊆ R) (hb : ∀ v, bareDegree G v ≤ 13)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (sub : quiet G ⊆ R)
    (good : ∃ c, GoodEdgeColoring
      ((markedGraph (labelOriginal G)).induce (R : Set (Fin 67))) c)
    (pay : Fin 67 → Nat)
    (point : ∀ {c : R → R → Bool} (P : LeafPlan G (Function.Embedding.subtype (· ∈ R)) c)
      (b : Bool) (sym : ∀ x y, c x y = c y x) (v : R),
      charge (G.degree v.val) (bareDegree G v.val) ≤
      Shape.square.weight ((P.comparison b sym).degree v) + pay v.val +
        (if v ∈ lost P b then 3 else 0)) :
    ∃ E δ, Fits G R E ∧
      (∑ v, psi (G.degree v) (bareDegree G v)) ≤ 67 + squareLimit R.card E + (∑ v, pay v) + 2*δ ∧
      12*E + leafWidth G R + δ ≤ 3*residualW G R + 9*(stars G).card := by
  let e : R ↪ Fin 67 := Function.Embedding.subtype _
  let L := induceLabelled (labelOriginal G) R
  have hmark : nonbareGraph G e = markedGraph L := mark_eq G R
  obtain ⟨c,hc⟩ := good
  have h : GoodEdgeColoring (nonbareGraph G e) c := by rw [hmark]; exact hc
  obtain ⟨P,mx⟩ := leaf_plan_max G e c h
  let F := fun b => P.comparison b h.1
  obtain ⟨b,small⟩ : ∃ b : Bool, 2 * (F b).edgeFinset.card ≤
      (F true).edgeFinset.card + (F false).edgeFinset.card := by
    rcases le_total (F true).edgeFinset.card (F false).edgeFinset.card with a|a
    · exact ⟨true,by omega⟩
    · exact ⟨false,by omega⟩
  let J := F b
  have hd := P.dye_good h b
  have ht := comparisonGraph_cliqueFree G e (P.dye b) hd b
  have hc (T : Finset R) (hi : J.IsIndepSet T) : T.card ≤ 13 := by
    have ok := ambientSafe_of_comparison_indep G e (P.dye b) hd b T hi
    have safe : Generalisation12.Luna.Safe L T := by
      constructor
      · intro x hx y hy z hz p
        exact ok.2 hx hy hz p.1 p.2.2 p.2.1.symm
      · intro x hx y hy p
        exact ok.1 hx hy ⟨p.1,fun ⟨w,hxw,hyw⟩ => p.2 ⟨w,hxw.symm,hyw.symm⟩⟩
    simpa using cap _ (safe_induced_lift (labelOriginal G) R T safe)
  have keep (x y : R) (p : Bare G x.val y.val) : J.Adj x y := by
    exact Or.inl ⟨p.1,fun ⟨w,hxw,hyw⟩ => p.2 ⟨w,hxw.symm,hyw.symm⟩⟩

  obtain ⟨δ,counted,lost_le⟩ := count G R c h.1 sub P h mx b
  refine ⟨J.edgeFinset.card,δ,fits_of_graph G R hs hb J ht hc keep,?_,?_⟩
  · have sum := sum_le_sum (s:=univ) fun v _ => point P b h.1 v
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,
      show univ.filter (· ∈ lost P b) = lost P b by ext; simp] at sum
    have pt (v : Fin 67) (_ : v ∈ univ) :
        psi (G.degree v) (bareDegree G v) + (if v ∈ leaves G then 1 else 0) =
        charge (G.degree v) (bareDegree G v) + 1 := by
      simp only [psi,charge,mem_leaves];split_ifs <;> omega
    have eq := sum_congr rfl pt
    rw [sum_add_distrib,← card_filter,sum_add_distrib,sum_const,smul_eq_mul,mul_one,
      card_univ,Fintype.card_fin,show univ.filter (· ∈ leaves G) = leaves G by ext; simp] at eq
    have same : (∑ v, charge (G.degree v) (bareDegree G v)) =
        ∑ v : R, charge (G.degree v.val) (bareDegree G v.val) := by
      rw [← Finset.sum_subtype R (fun _ => Iff.rfl) (fun v => charge (G.degree v) (bareDegree G v))]
      symm
      apply sum_subset (subset_univ _)
      intro v _ out
      have low : bareDegree G v ≤ 5 := by
        by_contra! bad
        exact out (hs (mem_filter.mpr ⟨mem_univ _,bad⟩))
      simp [charge,Shape.weight,show bareDegree G v - 9 = 0 by omega,show bareDegree G v ≠ 10 by omega]
    have debit : (∑ v : R, pay v.val) ≤ ∑ v, pay v := by
      rw [← Finset.sum_subtype R (fun _ => Iff.rfl) pay]
      exact sum_le_sum_of_subset (subset_univ _)
    have bound := weighted R J ht hc
    change (∑ v : R, charge (G.degree v.val) (bareDegree G v.val)) ≤
      (∑ v : R, Shape.square.weight (J.degree v)) + (∑ v : R, pay v.val) + (lost P b).card * 3 at sum
    omega
  have mark : (nonbareGraph G e).edgeFinset.card = (markedGraph L).edgeFinset.card :=
    congrArg (fun A : SimpleGraph R => A.edgeFinset.card) hmark
  have split := graph_edges_eq_forbidden_add_marked L
  change 6*((F true).edgeFinset.card + (F false).edgeFinset.card +
      (nonbareGraph G e).edgeFinset.card) + leafWidth G R + δ ≤
    12*L.graph.edgeFinset.card + 9*(stars G).card at counted
  change 12*(F b).edgeFinset.card + _ + _ ≤ 3*(2*(L.graph.edgeFinset.card + L.forbidden.edgeFinset.card)) +
    9*(stars G).card
  omega

#print axioms comparison
end Erdos151.Order67.G11.Frontier.Transfer.Third
