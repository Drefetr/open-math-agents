import Order67ThirteenHighTwelveTwoMarkTenRootTerminalProfile

/-! Actual disjoint high support gives the ten-grade root terminal profile. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem two_hub_ten_root_support_terminal_profile
    {G : SimpleGraph (Fin 67)} {H D C M : Finset (Fin 67)} {x y : Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 12)
    (e : Endpoint G H (bareRow G x)) (hxH : x ∈ H) (hyH : y ∈ H)
    (hx5 : spokes G H x = 5) (hx10 : bareDegree G x = 10) (hxy : x ≠ y)
    (hD5 : D.card = 5) (hDrow : D ⊆ bareRow G x) (hDH : D ⊆ H)
    (hM2 : M.card ≤ 2) (hDC : Disjoint D C) (hDM : Disjoint D M) (hCM : Disjoint C M)
    (hSplit : e.J ∩ H = (((e.J ∩ H) ∩ D) ∪ ((e.J ∩ H) ∩ C)) ∪ ((e.J ∩ H) ∩ M))
    (hC2 : ((e.J ∩ H) ∩ C).card ≤ 2)
    (hDcap : ∀ z ∈ D, bareDegree G z ≤ 9)
    (hCcap : ∀ z ∈ C, bareDegree G z ≤ 9)
    (hMcap : ∀ z ∈ M, bareDegree G z ≤ 8)
    (hCross : ∀ z ∈ D, Bare G y z) :
    e.J.card = 12 ∧ e.width = 9 ∧ ((e.J ∩ H) ∩ D).card = 5 ∧
      ((e.J ∩ H) ∩ C).card = 2 ∧ ((e.J ∩ H) ∩ M).card = 2 ∧ e.lowExcess ≤ 1 ∧ 93 ≤ e.raw := by
  let S := e.J ∩ H
  let SD := S ∩ D
  let SC := S ∩ C
  let SM := S ∩ M
  change S = (SD ∪ SC) ∪ SM at hSplit
  have hDC' : Disjoint SD SC := hDC.mono inter_subset_right inter_subset_right
  have hDM' : Disjoint SD SM := hDM.mono inter_subset_right inter_subset_right
  have hCM' : Disjoint SC SM := hCM.mono inter_subset_right inter_subset_right
  have hBoth : Disjoint (SD ∪ SC) SM := by
    apply Finset.disjoint_left.mpr
    intro z hz hm
    rcases mem_union.mp hz with hd | hc
    · exact (Finset.disjoint_left.mp hDM') hd hm
    · exact (Finset.disjoint_left.mp hCM') hc hm
  have hCard : S.card = SD.card + SC.card + SM.card := by
    rw [hSplit,card_union_of_disjoint hBoth,card_union_of_disjoint hDC']
  have hDsmall : SD.card ≤ 5 := (card_le_card (inter_subset_right : SD ⊆ D)).trans (by omega)
  have hMsmall : SM.card ≤ 2 := (card_le_card (inter_subset_right : SM ⊆ M)).trans hM2
  have hCsmall : SC.card ≤ 2 := hC2
  have hDsum := sum_le_sum (s := SD) (fun z hz => hDcap z (mem_inter.mp hz).2)
  have hCsum := sum_le_sum (s := SC) (fun z hz => hCcap z (mem_inter.mp hz).2)
  have hMsum := sum_le_sum (s := SM) (fun z hz => hMcap z (mem_inter.mp hz).2)
  simp only [sum_const,smul_eq_mul] at hDsum hCsum hMsum
  have hRaw := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card + (∑ z ∈ S, bareDegree G z) at hRaw
  rw [hSplit,sum_union hBoth,sum_union hDC'] at hRaw
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + S.card = e.J.card at hPart
  have hRawCap : e.raw ≤ 5*e.J.card + 4*SD.card + 4*SC.card + 3*SM.card := by omega
  have hWidth : e.width = SD.card + SC.card + SM.card := by
    change S.card = _
    exact hCard
  have hKeep := e.retains_contacts D hDrow
  have hDEq : D ∩ e.J = SD := by
    ext z
    simp only [SD,S,mem_inter]
    constructor
    · rintro ⟨hzD,hzJ⟩
      exact ⟨⟨hzJ,hDH hzD⟩,hzD⟩
    · rintro ⟨⟨hzJ,_⟩,hzD⟩
      exact ⟨hzD,hzJ⟩
  rw [hDEq,hD5] at hKeep
  have hSize := e.bare_row_bounds.1
  have hMax := e.independent.card_le_indepNum.trans_eq ha
  have hSDpos : 0 < SD.card := by omega
  obtain ⟨z,hz⟩ := card_pos.mp hSDpos
  have hzJ : z ∈ e.J := (mem_inter.mp (mem_inter.mp hz).1).1
  have hzD : z ∈ D := (mem_inter.mp hz).2
  have hyOut : y ∉ e.J := by
    intro hyJ
    have hb := hCross z hzD
    exact (e.independent hyJ hzJ hb.1.ne) hb.1
  have hContact : SD.card ≤ e.totalContacts y := by
    apply card_le_card
    intro w hw
    obtain ⟨hwS,hwD⟩ := mem_inter.mp hw
    exact mem_filter.mpr ⟨(mem_inter.mp hwS).1,hCross w hwD⟩
  exact two_hub_ten_root_terminal_profile ctx ha e hxH hyH hx5 hx10 hxy hyOut
    hDsmall hCsmall hMsmall hKeep hWidth hContact hRawCap

#print axioms two_hub_ten_root_support_terminal_profile
end Erdos151.Order67.AfterIsolation
