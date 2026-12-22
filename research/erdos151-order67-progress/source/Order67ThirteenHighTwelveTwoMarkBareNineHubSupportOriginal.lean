import Order67ThirteenHighTwelveTwoMarkBareNineHubSupportProfile

/-! The physical hub/cycle/mark support forces both hubs and marks into eleven. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem bare_nine_hub_cycle_mark_support_profile
    {G : SimpleGraph (Fin 67)} {H A C M : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 12)
    (e : Endpoint G H (bareRow G u)) (hu : u ∈ H)
    (hu7 : spokes G H u = 7) (hu9 : bareDegree G u = 9)
    (hA2 : A.card = 2) (hM2 : M.card = 2)
    (hAC : Disjoint A C) (hAM : Disjoint A M) (hCM : Disjoint C M)
    (hSplit : e.J ∩ H = (((e.J ∩ H) ∩ A) ∪ ((e.J ∩ H) ∩ C)) ∪ ((e.J ∩ H) ∩ M))
    (hC2 : ((e.J ∩ H) ∩ C).card ≤ 2)
    (hAcap : ∀ z ∈ A, bareDegree G z ≤ 10)
    (hCcap : ∀ z ∈ C, bareDegree G z ≤ 9)
    (hMcap : ∀ z ∈ M, bareDegree G z ≤ 8) :
    e.J.card = 11 ∧ e.width = 6 ∧ A ⊆ e.J ∩ H ∧ M ⊆ e.J ∩ H ∧
      e.raw = 79 ∧ e.lowExcess = 0 := by
  let S := e.J ∩ H
  let SA := S ∩ A
  let SC := S ∩ C
  let SM := S ∩ M
  change S = (SA ∪ SC) ∪ SM at hSplit
  have hAC' : Disjoint SA SC := hAC.mono inter_subset_right inter_subset_right
  have hAM' : Disjoint SA SM := hAM.mono inter_subset_right inter_subset_right
  have hCM' : Disjoint SC SM := hCM.mono inter_subset_right inter_subset_right
  have hBoth : Disjoint (SA ∪ SC) SM := by
    apply Finset.disjoint_left.mpr
    intro z hz hm
    rcases mem_union.mp hz with ha | hc
    · exact (Finset.disjoint_left.mp hAM') ha hm
    · exact (Finset.disjoint_left.mp hCM') hc hm
  have hCard : S.card = SA.card + SC.card + SM.card := by
    rw [hSplit,card_union_of_disjoint hBoth,card_union_of_disjoint hAC']
  have hAsmall : SA.card ≤ 2 := (card_le_card (inter_subset_right : SA ⊆ A)).trans (by omega)
  have hMsmall : SM.card ≤ 2 := (card_le_card (inter_subset_right : SM ⊆ M)).trans (by omega)
  have hCsmall : SC.card ≤ 2 := hC2
  have hAsum := sum_le_sum (s := SA) (fun z hz => hAcap z (mem_inter.mp hz).2)
  have hCsum := sum_le_sum (s := SC) (fun z hz => hCcap z (mem_inter.mp hz).2)
  have hMsum := sum_le_sum (s := SM) (fun z hz => hMcap z (mem_inter.mp hz).2)
  simp only [sum_const,smul_eq_mul] at hAsum hCsum hMsum
  have hRaw := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card + (∑ z ∈ S, bareDegree G z) at hRaw
  rw [hSplit,sum_union hBoth,sum_union hAC'] at hRaw
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + S.card = e.J.card at hPart
  have hRawCap : e.raw ≤ 5*e.J.card + 5*SA.card + 4*SC.card + 3*SM.card := by omega
  have hWidth : e.width = SA.card + SC.card + SM.card := by
    change S.card = _
    exact hCard
  obtain ⟨hn,hw,haTwo,_,hmTwo,hr,hl⟩ :=
    bare_nine_hub_support_terminal_profile ctx ha e hu hu7 hu9 hAsmall hCsmall hMsmall hWidth hRawCap
  have hAeq : SA = A := eq_of_subset_of_card_le inter_subset_right (by omega)
  have hMeq : SM = M := eq_of_subset_of_card_le inter_subset_right (by omega)
  have hAin : A ⊆ e.J ∩ H := by rw [← hAeq]; exact inter_subset_left
  have hMin : M ⊆ e.J ∩ H := by rw [← hMeq]; exact inter_subset_left
  exact ⟨hn,hw,hAin,hMin,hr,hl⟩

#print axioms bare_nine_hub_cycle_mark_support_profile
end Erdos151.Order67.AfterIsolation
