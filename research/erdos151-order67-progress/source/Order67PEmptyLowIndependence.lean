import Order67LowNineResidualBudget
import Order67ManyHighUpperGradesLowNine
import Order67PEmptyLowPuritySuccessors
import Order67PEmptySpokeOverlap

/-! Low independence in the empty-P branch at rank thirteen. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (spokeDeficit)
open TwelveHighUpper (eightTenHighs)
open TwelveAnchorFloor (ordinaryNeighbors mem_ordinaryNeighbors)

open Classical in
theorem noP_no_low_independent_ten
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hIL : I ⊆ lows H) : False := by
  let c : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSpokes⟩
  have hZero : (I ∩ H).card = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun x hx =>
      (mem_sdiff.mp (hIL (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hI
  have hJSize := (enlargement_chain_bounds hChain).1
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hZero] at hWidth
  have hRaw := independent_bare_sum_high_low_cap hLow (I := J) (r := 13)
    (fun v _ => (bare_degree_le_independence_number G v).trans_eq hAlpha)
  have hPart := card_sdiff_add_card_inter J H
  have hEff := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ v ∈ J, bareDegree G v) = effective G J + _ at hEff
  have hRank : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h | h
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal h
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    have hBudget := c.unmarked_budget hJ
    change effective G J + spokeDeficit G H J ≤ 5 * J.card + 2 * H.card + (J ∩ H).card at hBudget
    have hEnvelope := noP_raw_sum_envelope hG hNo14 hH hLow hSpokes hAlpha hP J
    omega
  · have hLowWidth := noP_width_ge_seven hG hNo14 hH hLow hSpokes hAlpha hP hJ h
    omega

open Classical in
theorem noP_low_independent_card_le_eight
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅) (hI : G.IsIndepSet I) (hIL : I ⊆ lows H) :
    I.card ≤ 8 := by
  by_contra! hLarge
  obtain ⟨J,hJI,hJ9⟩ := exists_subset_card_eq hLarge
  have hJ := hI.mono (coe_subset.mpr hJI)
  have hJL := hJI.trans hIL
  let c : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSpokes⟩
  have hMiss := c.low_nine_misses_at_most_eight hAlpha.le hJ hJ9 hJL
  have hMissAll : ((univ \ J).filter fun x => (ordinaryNeighbors (G := G) J x).card = 0) ⊆
      ManyHigh.missedHighs G H J := by
    intro x hx
    obtain ⟨hxOut,hxZero⟩ := mem_filter.mp hx
    have hxJ := (mem_sdiff.mp hxOut).2
    have hxNo (a : Fin 67) (ha : a ∈ J) : ¬ G.Adj x a := by
      intro hEdge
      have hMem : a ∈ ordinaryNeighbors (G := G) J x :=
        mem_ordinaryNeighbors.mpr ⟨ha,hEdge⟩
      have := card_pos.mpr ⟨a,hMem⟩
      omega
    have hxH : x ∈ H := by
      by_contra hxL
      have hIns := indep_insert_of_misses hJ hxNo
      have h10 : (insert x J).card = 10 := by rw [card_insert_of_notMem hxJ,hJ9]
      exact noP_no_low_independent_ten hG hNo14 hH hLow hSpokes hAlpha hP hIns h10
        (insert_subset (mem_sdiff.mpr ⟨mem_univ _,hxL⟩) hJL)
    exact mem_filter.mpr ⟨hxH,hxNo⟩
  exact low_nine_residue_budget_impossible hG hNo14 hJ hJ9
    (fun x hx => hLow x (mem_sdiff.mp (hJL hx)).2) ((card_le_card hMissAll).trans hMiss)

#print axioms noP_no_low_independent_ten
#print axioms noP_low_independent_card_le_eight

theorem noP_eight_spoke_low_purity
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅) :
    ∀ x ∈ H, spokes G H x = 8 → ∀ y ∉ H, G.Adj x y → Bare G x y := by
  intro x _ hx8 y hy hxy
  exact eight_spoke_low_purity_of_low_independence
    (fun I hIL hI => noP_low_independent_card_le_eight hG hNo14 hH hLow hSpokes hAlpha hP hI hIL)
    hx8 hy hxy

#print axioms noP_eight_spoke_low_purity

end Erdos151.Order67.ThirteenHighThirteen
