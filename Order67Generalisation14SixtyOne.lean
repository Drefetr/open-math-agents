import Order67Generalisation14FifteenCore

/-! The two distinct edge witnesses and the larger support belong to one physical core. -/
namespace Erdos151.Order67.G14
open Finset SimpleGraph Residual RootedColoring
open scoped Classical

theorem sixty_one_edges_of_ramsey_core {n : Nat} (Q : SimpleGraph (Fin n)) (hQ : Q.CliqueFree 4)
    (hR : NoGoodColour Q) (ha : 15≤(G11Core.active Q).card)
    (h8 : ∀ v∈G11Core.active Q, 8≤Q.degree v) :
    61≤Q.edgeFinset.card ∧ ∃ v∈G11Core.active Q, 9≤Q.degree v := by
  classical
  have high : ∃ v, 9≤Q.degree v := by
    by_contra! small
    exact hR (goodEdgeColoring_of_degree_eight Q hQ (fun v => Nat.le_of_lt_succ (small v)))
  obtain ⟨v,hv⟩ := high
  have hm : v∈G11Core.active Q := mem_filter.mpr ⟨mem_univ _,by omega⟩
  let S := (G11Core.active Q).erase v
  have lower := sum_le_sum (s:=S) (f:=fun _ => 8) (g:=fun x => Q.degree x) (fun x hx => h8 x (mem_of_mem_erase hx))
  rw [sum_const,smul_eq_mul] at lower
  have eq := sum_erase_add (G11Core.active Q) (fun x => Q.degree x) hm
  have up := sum_le_sum_of_subset_of_nonneg (f:=fun x => Q.degree x) (subset_univ (G11Core.active Q)) (fun _ _ _ => Nat.zero_le _)
  rw [Q.sum_degrees_eq_twice_card_edges] at up
  have sc : S.card=(G11Core.active Q).card-1 := card_erase_of_mem hm
  change (∑ x∈S,Q.degree x)+Q.degree v=_ at eq
  exact ⟨by omega,v,hm,hv⟩

theorem original_counterexample_fifteen_core (G : SimpleGraph (Fin 67)) (hG : G.CliqueFree 4)
    (hc : highCount G≤13) (hn : ∀ T, Safe G T → T.card≤13) :
    ∃ Q : SimpleGraph (Fin 67), Q≤nonbareGraph G (Function.Embedding.refl _) ∧ Q.CliqueFree 4 ∧
      NoGoodColour Q ∧ 15≤(G11Core.active Q).card ∧ 61≤Q.edgeFinset.card ∧
      (∀ v∈G11Core.active Q, 8≤Q.degree v ∧ bareDegree G v≤5) ∧
      (∃ v∈G11Core.active Q, 9≤Q.degree v ∧ bareDegree G v≤4) ∧
      (∀ x y, Q.Adj x y → ∃ u v, u≠v ∧ Q.Adj x u ∧ Q.Adj y u ∧ Q.Adj x v ∧ Q.Adj y v) ∧
      ∀ J : SimpleGraph (Fin 67), J≤Q → J.edgeFinset.card<Q.edgeFinset.card →
        ∃ c, GoodEdgeColoring J c := by
  classical
  let B := nonbareGraph G (Function.Embedding.refl (Fin 67))
  have no : NoGoodColour B := by
    intro good
    obtain ⟨T,h14,hs⟩ := safe_fourteen_of_colourable_at_most_thirteen_high G hG hc good
    have h13 := hn T hs
    omega
  have sub : B≤G := nonbareGraph_le G (Function.Embedding.refl _)
  obtain ⟨Q,hSub,h4,hQ,hmin,d⟩ := exists_minimal_uncolourable_core (hG.anti sub) no
  have row (v : Fin 67) (hv : v∈G11Core.active Q) : 8≤Q.degree v :=
    d v (mem_filter.mp hv).2
  have active := fifteen_of_critical Q h4 hQ row hmin
  obtain ⟨edges,v,hm,nine⟩ := sixty_one_edges_of_ramsey_core Q h4 hQ active row
  have bound (x : Fin 67) : Q.degree x+bareDegree G x≤13 := by
    have degree := Q.degree_le_of_le (v:=x) hSub
    have split := ordinary_degree_split G x
    change B.degree x+bareDegree G x=G.degree x at split
    have cap : G.degree x≤13 := by simpa using hn _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
    omega
  exact ⟨Q,hSub,h4,hQ,active,edges,fun x hx => ⟨row x hx,by have := bound x; have := row x hx; omega⟩,
    ⟨v,hm,nine,by have := bound v; omega⟩,fun _ _ e => two_triangles_of_minimal Q hQ hmin e,hmin⟩

#print axioms sixty_one_edges_of_ramsey_core
#print axioms original_counterexample_fifteen_core
end Erdos151.Order67.G14