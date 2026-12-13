import Order67Generalisation14FourteenLowCore
import Order67Generalisation14DegreeEightAdapter

/-! The marked core has at least fourteen low vertices and at least fifty-seven marked edges. -/
namespace Erdos151.Order67.G14
open Finset SimpleGraph Residual
open scoped Classical

theorem edge_count_of_ramsey_core {n : Nat} (Q : SimpleGraph (Fin n)) (hQ : Q.CliqueFree 4)
    (hR : NoGoodColour Q) (ha : 14≤(G11Core.active Q).card)
    (h8 : ∀ v∈G11Core.active Q, 8≤Q.degree v) :
    57≤Q.edgeFinset.card ∧ ∃ v∈G11Core.active Q, 9≤Q.degree v := by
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

theorem rank_ten_eleven_original_marked_core_size (G : SimpleGraph (Fin 67)) (hG : G.CliqueFree 4)
    (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=10 ∨ G.indepNum=11) :
    ∃ Q : SimpleGraph (Fin 67), Q≤nonbareGraph G (Function.Embedding.refl _) ∧ Q.CliqueFree 4 ∧
      NoGoodColour Q ∧ 14≤(G11Core.active Q).card ∧ 57≤Q.edgeFinset.card ∧
      (∀ v∈G11Core.active Q, 8≤Q.degree v ∧ bareDegree G v≤5) ∧
      ∃ v∈G11Core.active Q, 9≤Q.degree v ∧ bareDegree G v≤4 := by
  obtain ⟨Q,sub,h4,hR,h14,rows⟩ := rank_ten_eleven_fourteen_low_ramsey_core G hG hc hn ha
  obtain ⟨h57,v,hm,h9⟩ := edge_count_of_ramsey_core Q h4 hR h14 (fun z hz => (rows z hz).1)
  have d := Q.degree_le_of_le (v:=v) sub
  have split := ordinary_degree_split G v
  have cap : G.degree v≤13 := by simpa using hn _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  exact ⟨Q,sub,h4,hR,h14,h57,rows,v,hm,h9,by omega⟩

#print axioms edge_count_of_ramsey_core
#print axioms rank_ten_eleven_original_marked_core_size
end Erdos151.Order67.G14