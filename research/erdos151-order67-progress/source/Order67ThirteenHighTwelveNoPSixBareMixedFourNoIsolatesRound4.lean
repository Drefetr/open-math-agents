import Order67ThirteenHighTwelveNoPSixBareMixedTerminalProfileRound4

/-! A four-mark bare-mixed terminal rules out exceptional marks. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)
open Classical in
theorem rank_twelve_no_p_six_bare_mixed_four_no_isolates_round4
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (huv : Bare G u v)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ12 : J.card = 12)
    (hvJ : v ∈ J) (hWidth : (J ∩ H).card = 7) (hR : bareContacts G (J \ H) u = 5)
    (hK4 : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 4)
    (hD : (∑ x ∈ J ∩ H, (7 - spokes G H x)) + 8 ≤
      2 * (J ∩ H.filter (fun y => spokes G H y = 8)).card) :
    let U := H.filter fun y => spokes G H y = 8
    ∀ z ∈ U, bareContacts G H z = 1 ∧ bareDegree G z = 9 := by
  intro U
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hProf := rank_twelve_no_p_six_bare_mixed_terminal_profile_round4 ctx hH hAlpha hP h6 huH hu8 hvH huv hJ hLocal hJ12 hvJ hWidth hR (by omega) hD
  have hGrade := (hProf.2.2.2 hK4).2.2
  have hDelta : (∑ x ∈ J ∩ H, (7 - spokes G H x)) = 0 := by omega
  have hF : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal hJ12
  have hMark := rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hJ huH huJ hF
  change 84 + U.card + bareContacts G (J \ H) u + (∑ x ∈ J ∩ H, (7 - spokes G H x)) +
    bareRemainingExcess G H J u + (∑ y ∈ (H \ J).erase u,
      (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) ≤
    5 * J.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * (J ∩ U).card at hMark
  rw [if_pos hu8,show U.card = 6 from h6,hJ12,hR,hDelta,show (J ∩ U).card = 4 from hK4] at hMark
  have hShort : (∑ y ∈ (H \ J).erase u,
      (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) = 0 := by omega
  intro z hzU
  obtain ⟨hzH,hz8⟩ := mem_filter.mp hzU
  have hzCap := rank_twelve_no_p_eight_spoke_high_contact_cap ctx hH hAlpha hP hzH hz8
  have hzPos : 0 < bareContacts G H z := by
    by_cases hzJ : z ∈ J
    · have hz9 := hGrade z (mem_inter.mpr ⟨hzJ,hzH⟩)
      obtain ⟨hc,hr⟩ := ManyHigh.bare_row_cut (G := G) (H := H) z
      rw [hr] at hc
      omega
    · by_cases hzu : z = u
      · subst z
        exact card_pos.mpr ⟨v,mem_filter.mpr ⟨hvH,huv⟩⟩
      · have hzO : z ∈ (H \ J).erase u := mem_erase.mpr ⟨hzu,mem_sdiff.mpr ⟨hzH,hzJ⟩⟩
        have hh := single_le_sum (s := (H \ J).erase u)
          (f := fun y => 2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))
          (fun _ _ => Nat.zero_le _) hzO
        rw [if_pos hzU] at hh
        have hLe : bareContacts G (J ∩ H) z ≤ bareContacts G H z := card_le_card (filter_subset_filter _ inter_subset_right)
        omega
  have hz1 : bareContacts G H z = 1 := by omega
  have hz9 : bareDegree G z = 9 := by
    obtain ⟨hc,hr⟩ := ManyHigh.bare_row_cut (G := G) (H := H) z
    rw [hr] at hc
    omega
  exact ⟨hz1,hz9⟩

#print axioms rank_twelve_no_p_six_bare_mixed_four_no_isolates_round4
end Erdos151.Order67
