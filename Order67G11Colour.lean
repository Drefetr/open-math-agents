import Order67G11TriangleCoverage
import Order67Generalisation12OriginalLabels
import Order67Generalisation12ElementaryChildFloorLuna
import ResidualComparisonCounts

/-! The G11 colourable branch on inherited labels. Each comparison keeps the
forbidden edges and exactly one colour of marked edges. Even unwitnessed marks
keep their original label, so the two comparisons count each marked edge once. -/

namespace Erdos151.Order67.G11
open Finset SimpleGraph RootedColoring Residual Generalisation12.Luna
open scoped Classical

theorem marked_original_eq_nonbare {n : Nat} (G : SimpleGraph (Fin n)) :
    markedGraph (labelOriginal G) = nonbareGraph G (Function.Embedding.refl _) := by
  ext x y
  change (G.Adj x y ∧ ¬ Bare G x y) ↔ G.Adj x y ∧ ∃ w, G.Adj x w ∧ G.Adj y w
  constructor
  · rintro ⟨h,hn⟩
    refine ⟨h,?_⟩
    by_contra hno
    exact hn ⟨h,fun ⟨w,hx,hy⟩ => hno ⟨w,hx.symm,hy.symm⟩⟩
  · rintro ⟨h,w,hx,hy⟩
    exact ⟨h,fun hb => hb.2 ⟨w,hx.symm,hy.symm⟩⟩

variable {V : Type*} (L : LabelledGraph V) (c : V → V → Bool)
  (good : GoodEdgeColoring (markedGraph L) c)

private def kept (hsym : ∀ x y, c x y = c y x) (b : Bool) : SimpleGraph V where
  Adj x y := L.graph.Adj x y ∧ (L.forbidden.Adj x y ∨ c x y = b)
  symm.symm := by
    rintro x y ⟨h,hf|hc⟩
    · exact ⟨h.symm,Or.inl hf.symm⟩
    · exact ⟨h.symm,Or.inr ((hsym y x).trans hc)⟩
  loopless.irrefl := by intro x h; exact L.graph.irrefl h.1

private theorem marked_in_triangle {x y z : V}
    (hxy : L.graph.Adj x y) (hxz : L.graph.Adj x z) (hyz : L.graph.Adj y z) :
    (markedGraph L).Adj x y :=
  ⟨hxy, fun hf => L.forbidden_no_triangle hf z ⟨hxz.symm,hyz.symm⟩⟩

private theorem kept_triangle_free (b : Bool) : (kept L c good.1 b).CliqueFree 3 := by
  intro T hT
  obtain ⟨x,y,z,hxy,hxz,hyz,_⟩ := SimpleGraph.is3Clique_iff.mp hT
  have h₁ := marked_in_triangle L hxy.1 hxz.1 hyz.1
  have h₂ := marked_in_triangle L hyz.1 hxy.1.symm hxz.1.symm
  have h₃ := marked_in_triangle L hxz.1.symm hyz.1.symm hxy.1
  have e₁ := hxy.2.resolve_left h₁.2
  have e₂ := hyz.2.resolve_left h₂.2
  have e₃ : c z x = b := (good.1 z x).trans (hxz.2.resolve_left h₃.symm.2)
  exact good.2 x y z h₁ h₂ h₃ ⟨e₁.trans e₂.symm,e₂.trans e₃.symm⟩

private theorem kept_safe (b : Bool) (T : Finset V) (hi : (kept L c good.1 b).IsIndepSet T) :
    Generalisation12.Luna.Safe L T := by
  constructor
  · rintro x hx y hy z hz ⟨hxy,hxz,hyz⟩
    have e (a d : V) (ha : a ∈ T) (hd : d ∈ T) (h : L.graph.Adj a d) : c a d = !b := by
      have hne : c a d ≠ b := fun he => hi ha hd h.ne ⟨h,Or.inr he⟩
      cases hcd : c a d <;> cases b <;> simp_all
    exact good.2 x y z (marked_in_triangle L hxy hxz hyz)
      (marked_in_triangle L hyz hxy.symm hxz.symm) (marked_in_triangle L hxz.symm hyz.symm hxy)
      ⟨(e x y hx hy hxy).trans (e y z hy hz hyz).symm,
        (e y z hy hz hyz).trans (e z x hz hx hxz.symm).symm⟩
  · intro x hx y hy hf
    exact hi hx hy hf.ne ⟨L.forbidden_subgraph hf,Or.inl hf⟩

variable [Fintype V] [DecidableEq V] [DecidableRel L.graph.Adj] [DecidableRel L.forbidden.Adj]

private theorem kept_count :
    (kept L c good.1 true).edgeFinset.card + (kept L c good.1 false).edgeFinset.card =
      L.graph.edgeFinset.card + L.forbidden.edgeFinset.card := by
  let A := (kept L c good.1 true).edgeFinset
  let B := (kept L c good.1 false).edgeFinset
  have hU : A ∪ B = L.graph.edgeFinset := by
    ext p
    induction p using Sym2.inductionOn with
    | _ x y =>
      simp only [A,B,mem_union,mem_edgeFinset]
      simp only [kept]
      cases hcol : c x y <;> simp [hcol] <;> tauto
  have hI : A ∩ B = L.forbidden.edgeFinset := by
    ext p
    induction p using Sym2.inductionOn with
    | _ x y =>
      simp only [A,B,mem_inter,mem_edgeFinset]
      simp only [kept]
      have h : L.forbidden.Adj x y → L.graph.Adj x y := fun h => L.forbidden_subgraph h
      cases hcol : c x y <;> simp [hcol] <;> tauto
  rw [← hU, ← hI, card_union_add_card_inter]

/-- The two comparisons must reach the same elementary floor. -/
theorem colourable_bound {s : Nat} (hs : s ≤ 13)
    (cap : ∀ T, Generalisation12.Luna.Safe L T → T.card ≤ s)
    (c : V → V → Bool) (good : GoodEdgeColoring (markedGraph L) c) :
    ∃ t, (triangleRow s)[Fintype.card V]? = some t ∧
      2 * t + (markedGraph L).edgeFinset.card ≤ 2 * L.graph.edgeFinset.card := by
  have hb (b : Bool) := triangle_finite_bound hs (kept L c good.1 b)
    (kept_triangle_free L c good b) (fun T h => cap T (kept_safe L c good b T h))
  obtain ⟨t,ht,he⟩ := hb true
  obtain ⟨u,hu,hf⟩ := hb false
  have hu' : t = u := Option.some.inj (ht.symm.trans hu)
  have hc := kept_count L c good
  have heq := graph_edges_eq_forbidden_add_marked L
  exact ⟨t,ht,by omega⟩

omit [DecidableRel L.forbidden.Adj] in
/-- A labelled neighbourhood is safe since its root witnesses each internal edge. -/
theorem degree_cap {s : Nat} (h4 : L.graph.CliqueFree 4)
    (cap : ∀ T, Generalisation12.Luna.Safe L T → T.card ≤ s) (v : V) :
    L.graph.degree v ≤ s := by
  rw [← L.graph.card_neighborFinset_eq_degree]
  apply cap
  have hN := SimpleGraph.CliqueFreeOn.of_succ L.graph
    (h4.cliqueFreeOn (s := Set.univ)) (Set.mem_univ v)
  simp only [Set.univ_inter] at hN
  constructor
  · intro x hx y hy z hz h
    have ht : L.graph.IsNClique 3 ({x,y,z} : Finset V) := is3Clique_triple_iff.mpr h
    apply hN _ ht
    intro a ha
    have ha' : a ∈ ({x,y,z} : Finset V) := ha
    simp only [mem_insert,mem_singleton] at ha'
    rcases ha' with rfl | rfl | rfl
    · exact (L.graph.mem_neighborFinset _ _).mp hx
    · exact (L.graph.mem_neighborFinset _ _).mp hy
    · exact (L.graph.mem_neighborFinset _ _).mp hz
  · intro x hx y hy hf
    exact L.forbidden_no_triangle hf v
      ⟨(L.graph.mem_neighborFinset _ _).mp hx, (L.graph.mem_neighborFinset _ _).mp hy⟩

omit [DecidableRel L.forbidden.Adj] in
theorem edge_budget {s : Nat} (h4 : L.graph.CliqueFree 4)
    (cap : ∀ T, Generalisation12.Luna.Safe L T → T.card ≤ s) :
    L.graph.edgeFinset.card ≤ Fintype.card V * s / 2 := by
  have h := sum_le_sum (s := univ) (g := fun _ : V => s) (fun v _ => degree_cap L h4 cap v)
  rw [L.graph.sum_degrees_eq_twice_card_edges, sum_const, card_univ, smul_eq_mul] at h
  omega

/-- Only high vertices can contribute more than five forbidden neighbours. -/
theorem forbidden_budget_caps {s K D : Nat} (h4 : L.graph.CliqueFree 4)
    (cap : ∀ T, Generalisation12.Luna.Safe L T → T.card ≤ s)
    (hH : Generalisation12.Luna.highCount L ≤ K) (hD : ∀ v, L.forbidden.degree v ≤ D) :
    L.forbidden.edgeFinset.card ≤
      (5 * Fintype.card V + (min s D - 5) * min (Fintype.card V) K) / 2 := by
  let H := highVertices L
  have hsize : H.card ≤ min (Fintype.card V) K := le_min (card_le_univ H) hH
  have hp (v : V) : L.forbidden.degree v ≤ 5 + if v ∈ H then min s D - 5 else 0 := by
    by_cases hv : v ∈ H
    · rw [if_pos hv]
      have hsub : L.forbidden.neighborFinset v ⊆ L.graph.neighborFinset v := by
        intro x hx
        exact (L.graph.mem_neighborFinset _ _).mpr
          (L.forbidden_subgraph ((L.forbidden.mem_neighborFinset _ _).mp hx))
      have hle := card_le_card hsub
      rw [L.forbidden.card_neighborFinset_eq_degree, L.graph.card_neighborFinset_eq_degree] at hle
      have := degree_cap L h4 cap v
      have := hD v
      omega
    · rw [if_neg hv]
      have hlow : ¬ 6 ≤ L.forbidden.degree v :=
        fun hv' => hv (mem_filter.mpr ⟨mem_univ _,hv'⟩)
      omega
  have hsum : (∑ v : V, L.forbidden.degree v) ≤
      5 * Fintype.card V + (min s D - 5) * H.card := by
    refine (sum_le_sum (s := univ) (fun v _ => hp v)).trans_eq ?_
    simp [sum_add_distrib, Nat.mul_comm]
  rw [L.forbidden.sum_degrees_eq_twice_card_edges] at hsum
  have hh := Nat.mul_le_mul_left (min s D - 5) hsize
  omega

theorem forbidden_budget {s K : Nat} (h4 : L.graph.CliqueFree 4)
    (cap : ∀ T, Generalisation12.Luna.Safe L T → T.card ≤ s)
    (hH : Generalisation12.Luna.highCount L ≤ K) (hD : ∀ v, L.forbidden.degree v ≤ 10) :
    L.forbidden.edgeFinset.card ≤
      (5 * Fintype.card V + (min s 10 - 5) * min (Fintype.card V) K) / 2 :=
  forbidden_budget_caps L h4 cap hH hD

private theorem colour_numeric {t e m B u : Nat} (hu : u ≤ 50)
    (hc : 2 * t + m ≤ 2 * e) (hb : e ≤ B + m) :
    100 * (t : Int) + (100 - 2 * (u : Int)) * ((t - B : Nat) : Int) ≤
      100 * (e : Int) - (u : Int) * (m : Int) := by
  have h₁ : 2 * (t : Int) + (m : Int) ≤ 2 * (e : Int) := by omega
  have h₂ : 2 * ((t - B : Nat) : Int) ≤ (m : Int) := by omega
  have h₃ : 0 ≤ 50 - (u : Int) := by omega
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ h₃]

/-- A single comparison row supplies all output weights and the order test.
The subtraction in the weight correction is truncated in the natural numbers. -/
theorem colourable_weighted {s B : Nat} (hs : s ≤ 13) (h4 : L.graph.CliqueFree 4)
    (cap : ∀ T, Generalisation12.Luna.Safe L T → T.card ≤ s)
    (c : V → V → Bool) (good : GoodEdgeColoring (markedGraph L) c)
    (hB : L.forbidden.edgeFinset.card ≤ B) :
    ∃ t, (triangleRow s)[Fintype.card V]? = some t ∧
      2 * t ≤ Fintype.card V * s / 2 + B ∧
      ∀ u : Nat, u ≤ 50 →
        100 * (t : Int) + (100 - 2 * (u : Int)) * ((t - B : Nat) : Int) ≤
          scaledPotential 100 u L := by
  obtain ⟨t,ht,hc⟩ := colourable_bound L hs cap c good
  have hE := edge_budget L h4 cap
  have heq := graph_edges_eq_forbidden_add_marked L
  exact ⟨t,ht,by omega,fun _ hu => colour_numeric hu hc (by omega)⟩

theorem colourable_excluded {s B : Nat} (hs : s ≤ 13) (h4 : L.graph.CliqueFree 4)
    (cap : ∀ T, Generalisation12.Luna.Safe L T → T.card ≤ s)
    (hB : L.forbidden.edgeFinset.card ≤ B)
    (excluded : ∀ t, (triangleRow s)[Fintype.card V]? = some t →
      Fintype.card V * s / 2 + B < 2 * t) :
    ¬ ∃ c, GoodEdgeColoring (markedGraph L) c := by
  rintro ⟨c,good⟩
  obtain ⟨t,ht,hfeasible,_⟩ := colourable_weighted L hs h4 cap c good hB
  exact (excluded t ht).not_ge hfeasible

#print axioms degree_cap
#print axioms edge_budget
#print axioms forbidden_budget_caps
#print axioms forbidden_budget
#print axioms colourable_weighted
#print axioms colourable_excluded

#print axioms marked_original_eq_nonbare
#print axioms colourable_bound

end Erdos151.Order67.G11
