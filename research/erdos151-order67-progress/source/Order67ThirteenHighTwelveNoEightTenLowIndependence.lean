import Order67ThirteenHighTwelveSevenElevenImpossible
import Order67LowNineResidualBudget
import Order67ManyHighUpperGradesLowNine

/-! Without eight-spoke tens, the low independent sets have order at most eight. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective lows)
open ManyHigh (spokeDeficit)
open TwelveHighUpper (eightTenHighs)
open TwelveAnchorFloor (ordinaryNeighbors mem_ordinaryNeighbors)

open Classical in
theorem rank_twelve_no_eight_ten_raw_cap
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) :
    (∑ x ∈ I, bareDegree G x) ≤ 5 * I.card + 4 * (I ∩ H).card + spokeDeficit G H I := by
  have hCap (x : Fin 67) (hx : x ∈ I ∩ H) : bareDegree G x ≤ 9 + (8 - spokes G H x) := by
    have hxH := (mem_inter.mp hx).2
    have h8 := ctx.spokesCap x hxH
    have h12 := (bare_degree_le_independence_number G x).trans hAlpha.le
    have h18 := ctx.grade_add_spokes_le_eighteen (hAlpha ▸ (by decide : 12 ≤ 13)) hxH
    have hNotP : ¬ (bareDegree G x = 10 ∧ spokes G H x = 8) := by
      rintro ⟨hb,hc⟩
      have h : x ∈ eightTenHighs G H := mem_filter.mpr ⟨hxH,hc,hb⟩
      simpa [hP] using h
    have hNotQ : ¬ (bareDegree G x = 11 ∧ spokes G H x = 7) := fun ⟨hb,hc⟩ =>
      rank_twelve_seven_eleven_impossible ctx hH hAlpha hxH hb hc
    by_cases h : bareDegree G x = 12
    · have h5 := rank_twelve_eight_degree_twelve_spokes_le_five ctx hH hAlpha hxH h
      omega
    · omega
  have hSum := sum_le_sum hCap
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hSum
  change _ ≤ (I ∩ H).card * 9 + spokeDeficit G H I at hSum
  have hRaw := ctx.raw_partition_bound I
  have hCard := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem rank_twelve_no_eight_ten_no_low_independent_ten
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hIL : I ⊆ lows H) : False := by
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hI
  have hSize := (enlargement_chain_bounds hChain).1
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [ElevenHighThirteen.low_inter_empty hIL,card_empty] at hWidth
  have hRaw := independent_bare_sum_high_low_cap ctx.lowGrade (I := J) (r := 12)
    (fun x _ => (bare_degree_le_independence_number G x).trans hAlpha.le)
  have hPart := card_sdiff_add_card_inter J H
  have hEff := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hEff
  rcases (show J.card = 10 ∨ J.card = 11 ∨ J.card = 12 by omega) with h | h | h
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten ctx.fourFree ctx.no14 hJ hLocal h
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal h
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal h
    have hb := rank_twelve_no_eight_ten_raw_cap (I := J) ctx hH hAlpha hP
    have hc := ctx.unmarked_budget hJ
    rw [hH,h] at hc
    rw [h] at hb
    omega

open Classical in
theorem rank_twelve_no_eight_ten_low_independent_card_le_eight
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hI : G.IsIndepSet I) (hIL : I ⊆ lows H) : I.card ≤ 8 := by
  by_contra! hLarge
  obtain ⟨J,hJI,hJ9⟩ := exists_subset_card_eq hLarge
  have hJ := hI.mono (coe_subset.mpr hJI)
  have hJL := hJI.trans hIL
  have hMiss := ctx.low_nine_misses_at_most_eight (hAlpha ▸ (by decide : 12 ≤ 13)) hJ hJ9 hJL
  have hMissAll : ((univ \ J).filter fun x => (ordinaryNeighbors (G := G) J x).card = 0) ⊆
      ManyHigh.missedHighs G H J := by
    intro x hx
    obtain ⟨hxOut,hxZero⟩ := mem_filter.mp hx
    have hxJ := (mem_sdiff.mp hxOut).2
    have hxNo (a : Fin 67) (ha : a ∈ J) : ¬ G.Adj x a := by
      intro hEdge
      have hMem : a ∈ ordinaryNeighbors (G := G) J x := mem_ordinaryNeighbors.mpr ⟨ha,hEdge⟩
      have := card_pos.mpr ⟨a,hMem⟩
      omega
    have hxH : x ∈ H := by
      by_contra hxL
      have hIns := indep_insert_of_misses hJ hxNo
      have h10 : (insert x J).card = 10 := by rw [card_insert_of_notMem hxJ,hJ9]
      exact rank_twelve_no_eight_ten_no_low_independent_ten ctx hH hAlpha hP hIns h10
        (insert_subset (mem_sdiff.mpr ⟨mem_univ _,hxL⟩) hJL)
    exact mem_filter.mpr ⟨hxH,hxNo⟩
  exact low_nine_residue_budget_impossible ctx.fourFree ctx.no14 hJ hJ9
    (fun x hx => ctx.lowGrade x (mem_sdiff.mp (hJL hx)).2) ((card_le_card hMissAll).trans hMiss)

#print axioms rank_twelve_no_eight_ten_low_independent_card_le_eight
end Erdos151.Order67
