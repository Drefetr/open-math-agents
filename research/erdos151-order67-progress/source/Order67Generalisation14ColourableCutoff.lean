import Order67Generalisation14OriginalColourExclusion
import Order67ThirteenHighTwelveGradeElevenSpokeGap
import Order67ThirteenHighTwelveZeroMarksImpossible
import Order67AtMostThirteenHighReduction

/-! The full thirteen-high cutoff for graphs admitting a good colouring of their nonbare edges. -/
namespace Erdos151.Order67.G14
open Finset SimpleGraph Residual RootedColoring
open ElevenHighThirteen (spokes)
open scoped Classical

theorem rank_twelve_original_noncolourable (G : SimpleGraph (Fin 67)) (hG : G.CliqueFree 4)
    (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card≤13) (ha : G.indepNum=12) :
    ¬∃ c, GoodEdgeColoring (nonbareGraph G (Function.Embedding.refl _)) c := by
  classical
  rintro ⟨c,hc'⟩
  let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
  obtain ⟨v,hv,hm⟩ := RankTwelveSupport.rank_twelve_exists_eight_spoke_high hG hc hn ha
  have marks : 1≤(H.filter fun z => spokes G H z=8).card := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,hm⟩⟩
  have iso := AfterIsolation.original_graph_after_isolation hG hc hn ha marks
  have deg (x : Fin 67) : G.degree x≤13 := by simpa using hn _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  let f (x : Fin 67) := G.degree x+bareDegree G x
  have hi (x : Fin 67) (hx : x∈H) : f x≤23 := by
    have b := (iso.2 x hx).1
    by_cases h : bareDegree G x=11
    · have d := (RankTwelveSupport.rank_twelve_original_grade_eleven_spoke_gap hG hc hn ha h).2.2.2.2.2
      change G.degree x+bareDegree G x≤23
      omega
    · have d := deg x
      change G.degree x+bareDegree G x≤23
      omega
  have lo (x : Fin 67) (hx : x∈univ \ H) : f x≤18 := by
    have b : bareDegree G x≤5 := by
      by_contra! b
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,b⟩)
    have d := deg x
    dsimp [f]
    omega
  have hh : H.card=13 := hc
  have hl : (univ \ H).card=54 := by rw [card_sdiff_of_subset (subset_univ H),hh,card_univ,Fintype.card_fin]
  have up := add_le_add (sum_le_sum lo) (sum_le_sum hi)
  rw [sum_sdiff (subset_univ H)] at up
  simp only [sum_const,smul_eq_mul,hl,hh,f,sum_add_distrib] at up
  have lb := colourable_degree_floor G hn TriangleFloor.triangle_free_order_sixty_seven_edges_ge_318 c hc'
  omega

theorem safe_fourteen_of_colourable_at_most_thirteen_high (G : SimpleGraph (Fin 67))
    (hG : G.CliqueFree 4) (hc : highCount G≤13)
    (good : ∃ c, GoodEdgeColoring (nonbareGraph G (Function.Embedding.refl _)) c) :
    ∃ S, 14≤S.card ∧ Safe G S := by
  by_contra no
  have hn (S : Finset (Fin 67)) (hs : Safe G S) : S.card≤13 := by
    by_contra! h
    exact no ⟨S,h,hs⟩
  have eq : highCount G=13 := by
    by_contra h
    exact no (safe_fourteen_of_at_most_twelve_highs hG (by omega))
  have low : 9≤G.indepNum := indepNum_ge_nine_of_no_safe_fourteen hG hn
  have upper : G.indepNum≤13 := indepNum_le_thirteen_of_no_safe_fourteen no
  have n9 : G.indepNum≠9 := fun h => no (safe_fourteen_of_thirteen_highs_of_independence_nine hG eq h)
  have n13 : G.indepNum≠13 := thirteen_high_independence_thirteen_impossible hG eq hn
  by_cases twelve : G.indepNum=12
  · exact rank_twelve_original_noncolourable G hG eq hn twelve good
  · have middle : G.indepNum=10 ∨ G.indepNum=11 := by
      by_cases ten : G.indepNum=10
      · exact Or.inl ten
      · exact Or.inr (by omega)
    exact rank_ten_eleven_original_noncolourable G hG eq hn middle good

theorem transversal_of_colourable_at_most_thirteen_high (G : SimpleGraph (Fin 67))
    (hG : G.CliqueFree 4) (hc : highCount G≤13)
    (good : ∃ c, GoodEdgeColoring (nonbareGraph G (Function.Embedding.refl _)) c) :
    G.cliqueTransversalNumber≤53 :=
  (exists_safe_iff_transversal_le (k:=14) hG (by decide)).mp
    (safe_fourteen_of_colourable_at_most_thirteen_high G hG hc good)

#print axioms rank_twelve_original_noncolourable
#print axioms safe_fourteen_of_colourable_at_most_thirteen_high
#print axioms transversal_of_colourable_at_most_thirteen_high
end Erdos151.Order67.G14