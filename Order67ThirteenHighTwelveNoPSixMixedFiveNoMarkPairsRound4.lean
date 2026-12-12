import Order67ThirteenHighTwelveNoPSixBareMixedTerminalProfileRound4

/-! A five-mark mixed terminal has a single-leaf center and no marked bare pair. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_six_mixed_five_no_mark_pairs_round4
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (hvNot8 : spokes G H v ≠ 8)
    (huv : Bare G u v) (hJ : G.IsIndepSet J) (hvJ : v ∈ J)
    (hR : 0 < bareContacts G (J \ H) u)
    (hK5 : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 5) :
    let U := H.filter fun y => spokes G H y = 8
    (∀ z ∈ U, Bare G v z → z = u) ∧
    (∀ z ∈ U, ∀ w ∈ U, ¬ Bare G z w) := by
  intro U
  have huU : u ∈ U := mem_filter.mpr ⟨huH,hu8⟩
  have hvNotU : v ∉ U := fun hh => hvNot8 (mem_filter.mp hh).2
  have huJ := omitted_of_positive_low_contacts hJ hR
  have hCard := card_sdiff_add_card_inter U J
  rw [inter_comm] at hCard
  change (U \ J).card + (J ∩ U).card = U.card at hCard
  change (J ∩ U).card = 5 at hK5
  change U.card = 6 at h6
  have hOne : (U \ J).card ≤ 1 := by omega
  have hMissing (z : Fin 67) (hzU : z ∈ U) (hzJ : z ∉ J) : z = u :=
    card_le_one.mp hOne z (mem_sdiff.mpr ⟨hzU,hzJ⟩) u (mem_sdiff.mpr ⟨huU,huJ⟩)
  have huCap := rank_twelve_no_p_eight_spoke_high_contact_cap ctx hH hAlpha hP huH hu8
  have hvF : v ∈ H.filter (Bare G u) := mem_filter.mpr ⟨hvH,huv⟩
  have huNo : ∀ z ∈ U, ¬ Bare G u z := by
    intro z hzU huz
    have hzH := (mem_filter.mp hzU).1
    have hzF : z ∈ H.filter (Bare G u) := mem_filter.mpr ⟨hzH,huz⟩
    have he := card_le_one.mp huCap z hzF v hvF
    exact hvNotU (he ▸ hzU)
  refine ⟨?_,?_⟩
  · intro z hzU hvz
    have hzJ : z ∉ J := fun hh => hJ hvJ hh hvz.1.ne hvz.1
    exact hMissing z hzU hzJ
  · intro z hzU w hwU hzw
    by_cases hzJ : z ∈ J
    · have hwJ : w ∉ J := fun hh => hJ hzJ hh hzw.1.ne hzw.1
      have he := hMissing w hwU hwJ
      subst w
      exact huNo z hzU (flipBare hzw)
    · have he := hMissing z hzU hzJ
      subst z
      exact huNo w hwU hzw

#print axioms rank_twelve_no_p_six_mixed_five_no_mark_pairs_round4
end Erdos151.Order67
