import Order67Generalisation14ColourableDegreeFloor
import Order67Generalisation11ElementaryTriangleFloors
import Order67ThirteenHighElevenBareDegreeTenRound4

/-! At low bare grade, the colourable branch fails at order 67 by elementary density. -/
namespace Erdos151.Order67.G14
open Finset SimpleGraph Residual RootedColoring
open scoped Classical

theorem noncolourable_of_grade_at_most_ten (G : SimpleGraph (Fin 67)) (hG : G.CliqueFree 4)
    (hc : highCount G≤13) (hn : ∀ T, Safe G T → T.card≤13) (hg : ∀ v, bareDegree G v≤10) :
    ¬ ∃ c : Fin 67 → Fin 67 → Bool, GoodEdgeColoring (nonbareGraph G (Function.Embedding.refl _)) c := by
  classical
  rintro ⟨c,good⟩
  have floor := colourable_degree_floor G hn TriangleFloor.triangle_free_order_sixty_seven_edges_ge_318 c good
  let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
  have hh : H.card≤13 := hc
  have hL := sum_le_sum (s:=univ \ H) (g:=fun _ => 5) (fun v hv => by
    have h := (mem_sdiff.mp hv).2
    exact (show bareDegree G v≤5 by
      by_contra! hl
      exact h (mem_filter.mpr ⟨mem_univ _,hl⟩)))
  have hH := sum_le_sum (s:=H) (g:=fun _ => 10) (fun v _ => hg v)
  have hD := sum_le_sum (s:=univ) (f:=fun v => G.degree v) (g:=fun _ => 13) (fun v _ => by
    simpa using hn (G.neighborFinset v) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v))
  have split := sum_sdiff (subset_univ H) (f:=bareDegree G)
  have hCard := card_sdiff_add_card_eq_card (subset_univ H)
  simp only [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at hL hH hD hCard
  omega

theorem rank_ten_eleven_original_noncolourable (G : SimpleGraph (Fin 67)) (hG : G.CliqueFree 4)
    (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=10 ∨ G.indepNum=11) :
    ¬ ∃ c : Fin 67 → Fin 67 → Bool, GoodEdgeColoring (nonbareGraph G (Function.Embedding.refl _)) c := by
  have hGrade (v : Fin 67) : bareDegree G v≤10 := by
    rcases ha with h | h
    · exact (bare_degree_le_independence_number G v).trans_eq h
    · exact thirteen_high_rank_eleven_bare_degree_le_ten_round4 hG hc hn h v
  exact noncolourable_of_grade_at_most_ten G hG hc.le hn hGrade

#print axioms noncolourable_of_grade_at_most_ten
#print axioms rank_ten_eleven_original_noncolourable
end Erdos151.Order67.G14