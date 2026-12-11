import Order67ThirteenHighTenMAtMostTwoNoSelectedEntrantNinesRound4
/-! Integrated original-premises caller retaining the exact second terminal. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_mle2_no_selected_pinned_exact_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hB : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hSum : 44 ≤ ∑ x ∈ K ∩ H, bareDegree G x)
    (hNoSel : ∀ x ∈ K ∩ H, spokes G H x ≠ 7)
    (hm : (H.filter (fun x => spokes G H x = 7)).card = 2) :
    ∃ z ∈ H.filter (fun x => spokes G H x = 7),
      ∃ w ∈ K ∩ H, ∃ J : Finset (Fin 67),
        bareDegree G z = 8 ∧ Bare G z w ∧ bareDegree G w = 8 ∧
        G.IsIndepSet J ∧ OrdinaryLocal G J ∧
        EnlargementChain (bareRow G z) J 2 ∧ w ∈ J ∧
        (J ∩ H).card = 5 ∧ (J \ bareRow G z).card = 4 ∧
        J \ bareRow G z ⊆ H ∧ ((J ∩ bareRow G z) \ H).card = 5 ∧
        bareContacts G J z = 6 ∧ bareContacts G (J \ H) z = 5 ∧
        (spokes G H w = 5 ∨ spokes G H w = 6) ∧
        42 ≤ (∑ x ∈ J ∩ H, bareDegree G x) ∧
        34 ≤ (∑ x ∈ J \ bareRow G z, bareDegree G x) ∧
        2 ≤ ((J \ bareRow G z).filter (fun x => bareDegree G x = 9)).card := by
  obtain ⟨z, hzM, w, hwT, J, hz8, hzw, hw8, hJ, hLocal, hChain,
      hwJ, hW, hKeepJ, hKeepLow, hwSpokes, hHighSum⟩ :=
    thirteen_ten_mle2_no_selected_pinned_two_step_round4
      hG hNo14 hAlpha hLow hB hH hSpokes hK hK10 hv hv6 hWidth hKeep hSum hNoSel hm
  obtain ⟨hNewCard, hNewSub, hOldLow, hContact, hNewSum⟩ :=
    thirteen_ten_two_step_exact_profile_round4 (mem_filter.mp hzM).2 hz8
      (mem_inter.mp hwT).2 hzw hw8 hChain hwJ hW hHighSum
  have hTwo := thirteen_ten_four_entrants_two_nines_round4 hB hNewSub hNewCard hNewSum
  have hA8 : (bareRow G z).card = 8 := (TwelveHighUpper.bare_row_card z).trans hz8
  have hJ10 : J.card = 10 := by rw [(enlargement_chain_bounds hChain).1, hA8]
  have hLowCard : (J \ H).card = 5 := by have h := card_sdiff_add_card_inter J H; omega
  have hLowContactLe : bareContacts G (J \ H) z ≤ 5 := by
    have h := card_filter_le (J \ H) (Bare G z)
    change bareContacts G (J \ H) z ≤ (J \ H).card at h
    omega
  have hLowContact : bareContacts G (J \ H) z = 5 := by omega
  exact ⟨z, hzM, w, hwT, J, hz8, hzw, hw8, hJ, hLocal, hChain,
    hwJ, hW, hNewCard, hNewSub, hOldLow, hContact, hLowContact,
    hwSpokes, hHighSum, hNewSum, hTwo⟩
#print axioms thirteen_ten_mle2_no_selected_pinned_exact_round4
end
end Erdos151.Order67.ElevenHighThirteen
