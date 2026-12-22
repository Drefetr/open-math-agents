import Order67ThirteenHighTwelveAllNineIncidenceProbes

/-! A bare ten-row with eight low spokes enlarges twice and retains both high spokes. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
theorem rank_twelve_eight_raw_deficit_bound
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 12) :
    (∑ x ∈ I, bareDegree G x) ≤ 5 * I.card + 5 * (I ∩ H).card + spokeDeficit G H I := by
  have hCap (x : Fin 67) (hx : x ∈ I ∩ H) : bareDegree G x ≤ 10 + (8 - spokes G H x) := by
    have h := ctx.grade_add_spokes_le_eighteen (hAlpha ▸ (by decide : 12 ≤ 13)) (mem_inter.mp hx).2
    have hSp := ctx.spokesCap x (mem_inter.mp hx).2
    omega
  have hSum := sum_le_sum hCap
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hSum
  change _ ≤ (I ∩ H).card * 10 + spokeDeficit G H I at hSum
  have hRaw := ctx.raw_partition_bound I
  have hCard := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem rank_twelve_eight_degree_twelve_spokes_le_five
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hvH : v ∈ H) (hv12 : bareDegree G v = 12) :
    spokes G H v ≤ 5 := by
  let B := bareRow G v
  have hB : G.IsIndepSet B := bare_row_independent (G := G) v
  have hB12 : B.card = 12 := (bare_row_card (G := G) v).trans hv12
  have hLocal := ordinary_local_of_maximum_independent hB (hB12.trans hAlpha.symm)
  have hFloor : 84 ≤ effective G B := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hB hLocal hB12
  obtain ⟨hEff,hRaw⟩ := ctx.bare_chain_budgets (I := B) hvH hB (EnlargementChain.refl B) (by omega : 0 < bareDegree G v)
  have hSup := rank_twelve_eight_raw_deficit_bound (I := B) ctx hAlpha
  have hWidth := (bare_row_cut (G := G) (H := H) v).1
  change (B ∩ H).card + spokes G H v = bareDegree G v at hWidth
  rw [hH, hB12, Nat.sub_zero] at hEff
  rw [hB12] at hSup
  rw [hv12] at hRaw
  omega

open Classical in
theorem rank_twelve_eight_ten_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hvH : v ∈ H) (hv10 : bareDegree G v = 10) (hv8 : spokes G H v = 8) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 12 ∧ (J ∩ H).card = 6 ∧
      (bareRow G v ∩ H) ⊆ J ∧ bareContacts G (J \ H) v = 6 ∧
      8 ≤ bareContacts G J v ∧ EnlargementChain (bareRow G v) J 2 := by
  let B := bareRow G v
  let X := B ∩ H
  let L := B \ H
  have hB : G.IsIndepSet B := bare_row_independent (G := G) v
  have hB10 : B.card = 10 := (bare_row_card (G := G) v).trans hv10
  have hX2 : X.card = 2 := by
    have h := (bare_row_cut (G := G) (H := H) v).1
    change X.card + spokes G H v = bareDegree G v at h
    omega
  have hL8 : L.card = 8 := by
    have h : L.card + X.card = B.card := card_sdiff_add_card_inter B H
    omega
  have hBNot : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hFloor : 63 ≤ effective G B := effective_floor_at_local_ten ctx.fourFree ctx.no14 hB hLocal hB10
    have hRaw := (ctx.bare_chain_budgets (I := B) hvH hB (EnlargementChain.refl B)
      (by omega : 0 < bareDegree G v)).2
    have hCap := independent_bare_sum_high_low_cap ctx.lowGrade (I := B) (r := 12)
      (fun x _ => (bare_degree_le_independence_number G x).trans hAlpha.le)
    change (∑ x ∈ B, bareDegree G x) ≤ 5 * L.card + 12 * X.card at hCap
    rw [hv10] at hRaw
    omega
  obtain ⟨I,hI,hBI⟩ := exists_ordinary_enlargement_step hB hBNot
  have hI11 : I.card = 11 := hBI.size.trans (by rw [hB10])
  have hChainI : EnlargementChain B I 1 := .step hBI.size hBI.lost (.refl I)
  have hIWidth := enlargement_chain_high_count (H := H) hChainI
  change (I ∩ H).card + (X \ I).card ≤ X.card + 2 * 1 at hIWidth
  have hINot : ¬ OrdinaryLocal G I := by
    intro hLocal
    have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hI hLocal hI11
    obtain ⟨hEff,hRaw⟩ := ctx.bare_chain_budgets hvH hI hChainI (by omega : 1 < bareDegree G v)
    have hUpper := rank_twelve_eight_raw_deficit_bound (I := I) ctx hAlpha
    rw [hI11, hH, hv8] at hEff
    rw [hI11] at hUpper
    rw [hv10] at hRaw
    omega
  obtain ⟨J,hJ,hIJ⟩ := exists_ordinary_enlargement_step hI hINot
  have hJ12 : J.card = 12 := hIJ.size.trans (by rw [hI11])
  have hChainJ : EnlargementChain B J 2 := .step hBI.size hBI.lost (.step hIJ.size hIJ.lost (.refl J))
  have hJWidth := enlargement_chain_high_count (H := H) hChainJ
  change (J ∩ H).card + (X \ J).card ≤ X.card + 2 * 2 at hJWidth
  obtain ⟨hEff,hRaw⟩ := ctx.bare_chain_budgets hvH hJ hChainJ (by omega : 2 < bareDegree G v)
  have hUpper := rank_twelve_eight_raw_deficit_bound (I := J) ctx hAlpha
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ12.trans hAlpha.symm)) hJ12
  rw [hJ12, hH, hv8] at hEff
  rw [hJ12] at hUpper
  rw [hv10] at hRaw
  have hJWidth6 : (J ∩ H).card = 6 := by omega
  have hLow6 : (J \ H).card = 6 := by
    have h := (card_sdiff_add_card_inter J H).trans hJ12
    omega
  have hRetain := enlargement_chain_retains_lows hChainJ (show X ⊆ B from inter_subset_left)
    (show L ⊆ B from sdiff_subset)
    (show Disjoint X L from disjoint_left.mpr fun _ hx hl => (mem_sdiff.mp hl).2 (mem_inter.mp hx).2)
  have hRetLow := card_le_card (show L ∩ J ⊆ (J \ H).filter (Bare G v) from by
    intro y hy
    obtain ⟨hyL,hyJ⟩ := mem_inter.mp hy
    obtain ⟨hyB,hyH⟩ := mem_sdiff.mp hyL
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyJ,hyH⟩, (mem_filter.mp hyB).2⟩)
  have hRetCap : bareContacts G (J \ H) v ≤ (J \ H).card := card_le_card (filter_subset _ _)
  change (L ∩ J).card ≤ bareContacts G (J \ H) v at hRetLow
  have hKeep : X ⊆ J := by
    intro x hx
    by_contra hn
    have hLost : 0 < (X \ J).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hx,hn⟩⟩
    omega
  have hOld (x : Fin 67) (hx : x ∈ B) : Bare G v x := (mem_filter.mp hx).2
  obtain ⟨_, hContact⟩ := ElevenHighThirteen.retained_center_contact hOld hJ hChainJ (by omega : 2 < B.card)
  exact ⟨J,hJ,hJ12,hJWidth6,hKeep,by omega,by omega,hChainJ⟩

#print axioms rank_twelve_eight_degree_twelve_spokes_le_five
#print axioms rank_twelve_eight_ten_terminal
end Erdos151.Order67
