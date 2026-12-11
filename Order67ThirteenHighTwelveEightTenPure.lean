import Order67ThirteenHighTwelveEightTenTerminal
import Order67NormalForm

/-! A degree-ten high with eight low spokes has only bare ordinary neighbors. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
theorem rank_twelve_eight_ten_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hvH : v ∈ H) (hv10 : bareDegree G v = 10) (hv8 : spokes G H v = 8) : PureAt G v := by
  intro x hvx
  by_contra hn
  let B := bareRow G v
  let I := insert x B
  have hB : G.IsIndepSet B := bare_row_independent (G := G) v
  have hB10 : B.card = 10 := (bare_row_card (G := G) v).trans hv10
  have hxB : x ∉ B := fun h => hn (mem_filter.mp h).2
  have hI : G.IsIndepSet I := indep_insert_of_misses hB fun y hy hxy => (mem_filter.mp hy).2.2 ⟨x,hvx.symm,hxy⟩
  have hI11 : I.card = 11 := by change (insert x B).card = 11; rw [card_insert_of_notMem hxB, hB10]
  have hBI : B ⊆ I := subset_insert _ _
  have hChainI : EnlargementChain B I 1 :=
    .step (hI11.trans (by rw [hB10])) (by rw [sdiff_eq_empty_iff_subset.mpr hBI, card_empty]; decide) (.refl I)
  have hB2 : (B ∩ H).card = 2 := by
    have h := (bare_row_cut (G := G) (H := H) v).1
    change (B ∩ H).card + spokes G H v = bareDegree G v at h
    omega
  have hIWidth : (I ∩ H).card ≤ 3 := by
    have hs : I ∩ H ⊆ insert x (B ∩ H) := by
      intro y hy
      obtain ⟨hyI, hyH⟩ := mem_inter.mp hy
      rcases mem_insert.mp hyI with rfl | hyB
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hyB,hyH⟩)
    have h := (card_le_card hs).trans (card_insert_le x (B ∩ H))
    omega
  by_cases hLocal : OrdinaryLocal G I
  · have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hI hLocal hI11
    have hRaw := (ctx.bare_chain_budgets hvH hI hChainI (by omega : 1 < bareDegree G v)).2
    have hCap := independent_bare_sum_high_low_cap ctx.lowGrade (I := I) (r := 12)
      (fun y _ => (bare_degree_le_independence_number G y).trans hAlpha.le)
    have hCard := (card_sdiff_add_card_inter I H).trans hI11
    rw [hv10] at hRaw
    omega
  · obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hI hLocal
    have hJ12 : J.card = 12 := hStep.size.trans (by rw [hI11])
    have hChainJ : EnlargementChain B J 2 :=
      .step (hI11.trans (by rw [hB10])) (by rw [sdiff_eq_empty_iff_subset.mpr hBI, card_empty]; decide)
        (.step hStep.size hStep.lost (.refl J))
    have hJWidth := ElevenHighThirteen.step_high_bound (H := H) hStep
    have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ
      (ordinary_local_of_maximum_independent hJ (hJ12.trans hAlpha.symm)) hJ12
    obtain ⟨hEff,hRaw⟩ := ctx.bare_chain_budgets hvH hJ hChainJ (by omega : 2 < bareDegree G v)
    have hCap := rank_twelve_eight_raw_deficit_bound (I := J) ctx hAlpha
    rw [hH, hJ12, hv8] at hEff
    rw [hv10] at hRaw
    rw [hJ12] at hCap
    omega

#print axioms rank_twelve_eight_ten_pure
end Erdos151.Order67
