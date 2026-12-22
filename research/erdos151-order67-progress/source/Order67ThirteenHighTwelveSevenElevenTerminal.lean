import Order67ThirteenHighTwelveEightTenExclusive

/-! A seven-spoke degree-eleven high reaches an exact six-high terminal. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
theorem rank_twelve_seven_eleven_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hvH : v ∈ H) (hv11 : bareDegree G v = 11) (hv7 : spokes G H v = 7) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 12 ∧ (J ∩ H).card = 6 ∧
      (bareRow G v ∩ H) ⊆ J ∧ bareContacts G (J \ H) v = 6 ∧
      10 ≤ bareContacts G J v ∧ spokeDeficit G H J = 2 ∧
      (∑ x ∈ J, bareDegree G x) = 92 ∧ EnlargementChain (bareRow G v) J 1 := by
  let B := bareRow G v
  let X := B ∩ H
  let L := B \ H
  have hB : G.IsIndepSet B := bare_row_independent (G := G) v
  have hB11 : B.card = 11 := (bare_row_card (G := G) v).trans hv11
  have hX4 : X.card = 4 := by
    have h := (bare_row_cut (G := G) (H := H) v).1
    change X.card + spokes G H v = bareDegree G v at h
    omega
  have hL7 : L.card = 7 := by
    have h : L.card + X.card = B.card := card_sdiff_add_card_inter B H
    omega
  have hLocal : ¬ OrdinaryLocal G B := by
    intro h
    have hFloor : 74 ≤ effective G B := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hB h hB11
    obtain ⟨hEff,hRaw⟩ := ctx.bare_chain_budgets (I := B) hvH hB (EnlargementChain.refl B)
      (by omega : 0 < bareDegree G v)
    have hCap := rank_twelve_eight_raw_deficit_bound (I := B) ctx hAlpha
    rw [hH,hB11,hv7,Nat.sub_zero] at hEff
    rw [hB11] at hCap
    rw [hv11] at hRaw
    change _ ≤ 5 * 11 + 5 * X.card + spokeDeficit G H B at hCap
    change effective G B + _ + _ + _ ≤ 5 * 11 + 2 * 13 + X.card at hEff
    omega
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hB hLocal
  have hJ12 : J.card = 12 := hStep.size.trans (by rw [hB11])
  have hChain : EnlargementChain B J 1 := .step hStep.size hStep.lost (.refl J)
  have hWidth := enlargement_chain_high_count (H := H) hChain
  change (J ∩ H).card + (X \ J).card ≤ X.card + 2 * 1 at hWidth
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ12.trans hAlpha.symm)) hJ12
  obtain ⟨hEff,hRaw⟩ := ctx.bare_chain_budgets hvH hJ hChain (by omega : 1 < bareDegree G v)
  have hCap := rank_twelve_eight_raw_deficit_bound (I := J) ctx hAlpha
  rw [hH,hJ12,hv7] at hEff
  rw [hJ12] at hCap
  rw [hv11] at hRaw
  have hJ6 : (J ∩ H).card = 6 := by omega
  have hLow6 : (J \ H).card = 6 := by
    have h := (card_sdiff_add_card_inter J H).trans hJ12
    omega
  have hRetain := enlargement_chain_retains_lows hChain (show X ⊆ B from inter_subset_left)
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
    have hLost : 0 < (X \ J).card := card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,hn⟩⟩
    omega
  have hOld (x : Fin 67) (hx : x ∈ B) : Bare G v x := (mem_filter.mp hx).2
  obtain ⟨_,hContact⟩ := ElevenHighThirteen.retained_center_contact hOld hJ hChain (by omega : 1 < B.card)
  exact ⟨J,hJ,hJ12,hJ6,hKeep,by omega,by omega,by omega,by omega,hChain⟩

#print axioms rank_twelve_seven_eleven_terminal
end Erdos151.Order67
