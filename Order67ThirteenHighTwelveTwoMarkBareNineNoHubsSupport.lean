import Order67ThirteenHighTwelveTwoMarkBareNineOmittedHubs

/-! A physical disjoint support cannot avoid both hubs. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem bare_nine_support_cannot_omit_both_hubs
    {G : SimpleGraph (Fin 67)} {H A D C M : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 12)
    (e : Endpoint G H (bareRow G u)) (hu : u ∈ H)
    (hu7 : spokes G H u = 7) (hu9 : bareDegree G u = 9)
    (hA2 : A.card = 2) (huA : u ∉ A) (hAOut : ∀ x ∈ A, x ∉ e.J)
    (hD5 : D.card ≤ 5) (hM2 : M.card ≤ 2)
    (hDC : Disjoint D C) (hDM : Disjoint D M) (hCM : Disjoint C M)
    (hSplit : e.J ∩ H = (((e.J ∩ H) ∩ D) ∪ ((e.J ∩ H) ∩ C)) ∪ ((e.J ∩ H) ∩ M))
    (hC2 : ((e.J ∩ H) ∩ C).card ≤ 2)
    (hDcap : ∀ z ∈ D, bareDegree G z ≤ 9)
    (hCcap : ∀ z ∈ C, bareDegree G z ≤ 9)
    (hMcap : ∀ z ∈ M, bareDegree G z ≤ 8)
    (hCross : ∀ x ∈ A, ∀ z ∈ D, Bare G x z) : False := by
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
  have hDsmall : SD.card ≤ 5 := (card_le_card (inter_subset_right : SD ⊆ D)).trans hD5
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
  have hWidth : SD.card + SC.card + SM.card ≤ e.width := by
    change _ ≤ S.card
    omega
  have hContact (x : Fin 67) (hx : x ∈ A) : SD.card ≤ e.totalContacts x := by
    apply card_le_card
    intro z hz
    obtain ⟨hzS,hzD⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨(mem_inter.mp hzS).1,hCross x hx z hzD⟩
  exact bare_nine_two_omitted_hubs_impossible ctx ha e hu hu7 hu9 hA2 huA hAOut
    hDsmall hCsmall hMsmall hWidth hContact hRawCap

#print axioms bare_nine_support_cannot_omit_both_hubs
end Erdos151.Order67.AfterIsolation
