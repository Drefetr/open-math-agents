import Order67G11LiftRowsCheck
import Order67G11TriangleLiftCoverage
import Order67G11Rows

/-! Evaluate both comparison graphs using any covered floor row. The weighted
induction step still applies the original physical deletion and dual scan. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph TriangleFloor Residual Generalisation12.Luna RootedColoring
open scoped Classical

theorem colourable_bound_of_coverage {n s : Nat} {floors : List Nat}
    (covered : Scalar.Covers (Feasible s) floors) (G : SimpleGraph (Fin n))
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s)
    (good : ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c) :
    ∃ t, floors[n]? = some t ∧
      2 * t + (markedGraph (labelOriginal G)).edgeFinset.card ≤ 2 * G.edgeFinset.card := by
  rw [marked_original_eq_nonbare] at good
  obtain ⟨c,hc⟩ := good
  let e := Function.Embedding.refl (Fin n)
  let J := comparisonGraph G e c hc.1
  have ind (b : Bool) (T : Finset (Fin n)) (hi : (J b).IsIndepSet T) : T.card ≤ s := by
    have safe := ambientSafe_of_comparison_indep G e c hc b T hi
    apply cap
    constructor
    · intro x hx y hy z hz h
      exact safe.2 hx hy hz h.1 h.2.2 h.2.1.symm
    · intro x hx y hy h
      exact safe.1 hx hy ⟨h.1,fun ⟨w,hxw,hyw⟩ => h.2 ⟨w,hxw.symm,hyw.symm⟩⟩
  have lower (b : Bool) := covered (show Feasible s n (J b).edgeFinset.card from
    ⟨J b,comparisonGraph_cliqueFree G e c hc b,ind b,rfl⟩)
  obtain ⟨t,ht,ht'⟩ := lower true
  obtain ⟨u,hu,hu'⟩ := lower false
  have eq := Option.some.inj (ht.symm.trans hu)
  have count := comparison_edges_add_nonbare G e c hc.1
  have edge : (G.comap e).edgeFinset.card = G.edgeFinset.card :=
    congrArg (fun A : SimpleGraph (Fin n) => A.edgeFinset.card)
      (show G.comap e = G by ext; rfl)
  have mark : (markedGraph (labelOriginal G)).edgeFinset.card = (nonbareGraph G e).edgeFinset.card :=
    congrArg (fun A : SimpleGraph (Fin n) => A.edgeFinset.card) (marked_original_eq_nonbare G)
  change (J true).edgeFinset.card + (J false).edgeFinset.card + _ = _ at count
  exact ⟨t,ht,by omega⟩

theorem checkColourAt_sound {n H D s j : Nat} {goal : Option Nat} {floors : List Nat}
    (covered : Scalar.Covers (Feasible s) floors) (G : SimpleGraph (Fin n))
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s)
    (hH : Erdos151.Order67.highCount G ≤ H) (hD : ∀ v, bareDegree G v ≤ D) (hj : j ≤ 50)
    (ok : checkColourAt floors[n]? H D s n j goal = true)
    (good : ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c) :
    ∃ r : Nat, goal = some r ∧ (r : Int) ≤ scaledPotential 100 j (labelOriginal G) := by
  obtain ⟨t,ht,hc⟩ := colourable_bound_of_coverage covered G cap good
  let L := labelOriginal G
  have hB : L.forbidden.edgeFinset.card ≤ budget H D s n := by
    simpa only [budget,Fintype.card_fin] using forbidden_budget_caps L h4 cap
      ((original_high_count G).trans_le hH)
      (fun v => (forbidden_degree_of_original G v).trans_le (hD v))
  have he := edge_budget L h4 cap
  rw [Fintype.card_fin] at he
  have hsum := graph_edges_eq_forbidden_add_marked L
  change 2 * t + (markedGraph L).edgeFinset.card ≤ 2 * L.graph.edgeFinset.card at hc
  simp only [checkColourAt,ht,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with h | h
  · omega
  cases goal with
  | none => contradiction
  | some r =>
    refine ⟨r,rfl,(of_decide_eq_true h).trans ?_⟩
    let m := (markedGraph L).edgeFinset.card
    change _ ≤ 100 * (L.graph.edgeFinset.card : Int) - j * (m : Int)
    have h₁ : 2 * (t : Int) + (m : Int) ≤ 2 * (L.graph.edgeFinset.card : Int) := by
      unfold m
      omega
    have h₂ : 2 * Int.ofNat (t - budget H D s n) ≤ (m : Int) := by
      unfold m
      rw [Int.ofNat_eq_natCast]
      omega
    have h₃ : 0 ≤ 50 - (j : Int) := by omega
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ h₃]

theorem lifted_checkColour_sound {n H D s j : Nat} {goal : Option Nat} (G : SimpleGraph (Fin n))
    (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s)
    (hH : Erdos151.Order67.highCount G ≤ H) (hD : ∀ v, bareDegree G v ≤ D)
    (hs : s ≤ 13) (hj : j ≤ 50) (ok : lifted_checkColour H D s n j goal = true)
    (good : ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c) :
    ∃ r, goal = some r ∧ (r : Int) ≤ scaledPotential 100 j (labelOriginal G) :=
  checkColourAt_sound (lifted_triangle_covered hs) G h4 cap hH hD hj ok good


#print axioms lifted_checkColour_sound

theorem lifted_checked_row_sound {H D s n j : Nat} {p : Table} {a : Dual} {goal : Option Nat}
    (prev : p.Sound H D (s-1)) (hu : p.j ≤ 100) (hj : j ≤ 50) (hs : s ≤ 13)
    (ok : lifted_checkRow p a H D s n j goal = true) (G : SimpleGraph (Fin n))
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s)
    (hH : Erdos151.Order67.highCount G ≤ H) (hD : ∀ v, bareDegree G v ≤ D) :
    ∃ r : Nat, goal = some r ∧ (r : Int) ≤ scaledPotential 100 j (labelOriginal G) := by
  simp only [lifted_checkRow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  by_cases good : ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c
  · exact lifted_checkColour_sound G h4 cap hH hD hs hj ok.1 good
  obtain ⟨core,v,hv⟩ := G11Core.noncolourable_population G h4 good
  have hd : G.degree v ≤ s := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  obtain ⟨pop,scan⟩ := ok.2.resolve_left (by omega)
  exact checkTotal_sound pop (physical_bound G hs hu prev scan h4 cap hH hD (Or.inr core))

/-- One induction step. The predecessor is a theorem on all labelled graphs,
so each application sees its own physical child without recomputing labels. -/
theorem lifted_checked_table_sound {H D s : Nat} {p T : Table} {duals : List Dual}
    (prev : p.Sound H D (s-1)) (ok : lifted_checkTable p T H D s duals = true) :
    T.Sound H D s := by
  obtain ⟨hu,hj,hs,len⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  apply table_of_rows hj len
  intro i hi
  obtain ⟨a,ha⟩ := lifted_row_of_check ok i hi
  exact lifted_checked_row_sound prev hu hj hs ha

#print axioms lifted_checked_row_sound
#print axioms lifted_checked_table_sound
end Erdos151.Order67.G11
