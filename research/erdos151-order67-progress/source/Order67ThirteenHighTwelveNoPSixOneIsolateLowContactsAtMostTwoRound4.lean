import Order67ThirteenHighTwelveNoPSixOneIsolateFiveTerminalNoLowExcessRound4
import Order67ThirteenHighTwelveNoPSixPositiveIsolatesNoMarkPairsRound4
import Order67ThirteenHighTwelveNoPSixFiveLeafEraseCapRound4

/-! With one exceptional mark every low has at most two bare contacts to active marks. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)
open Classical in
theorem rank_twelve_no_p_six_one_isolate_low_contacts_at_most_two_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a b : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hIso : (H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0)).card = 1)
    (haH : a ∈ H) (ha8 : spokes G H a = 8) (hbH : b ∈ H) (hbNot8 : spokes G H b ≠ 8) (hab : Bare G a b) :
    let U := H.filter fun y => spokes G H y = 8
    let L := U.filter (fun z => 0 < bareContacts G H z)
    ∀ t ∉ H, bareContacts G L t ≤ 2 := by
  intro U L
  let E := U.filter (fun z => bareContacts G H z = 0)
  have hE1 : E.card = 1 := by
    have he : H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0) = E := by ext z; simp [E,U,and_assoc]
    have hh := hIso; rw [he] at hh; exact hh
  have hLEq : L = U \ E := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxU,hxPos⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hxU,fun he => by have hh := (mem_filter.mp he).2; omega⟩
    · intro hx
      obtain ⟨hxU,hxE⟩ := mem_sdiff.mp hx
      refine mem_filter.mpr ⟨hxU,?_⟩
      by_contra hh
      exact hxE (mem_filter.mpr ⟨hxU,by omega⟩)
  have hL5 : L.card = 5 := by
    rw [hLEq,card_sdiff_of_subset (show E ⊆ U from filter_subset _ _),show U.card = 6 from h6,hE1]
  have hPositive : 0 < (H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0)).card := by omega
  have hNo := rank_twelve_no_p_six_positive_isolates_no_mark_pairs_round4 ctx hH hAlpha hP h6 hPositive haH ha8 hbH hbNot8 hab
  intro t htH
  let S := L.filter (Bare G t)
  have hSsub : S ⊆ L := filter_subset _ _
  have hEach (w : Fin 67) (hwL : w ∈ L) : (S.erase w).card ≤ 2 := by
    obtain ⟨hwU,hwPos⟩ := mem_filter.mp hwL
    obtain ⟨hwH,hw8⟩ := mem_filter.mp hwU
    obtain ⟨p,hp⟩ := card_pos.mp hwPos
    obtain ⟨hpH,hwp⟩ := mem_filter.mp hp
    have hpNotU : p ∉ U := fun hpU => hNo w hwU p hpU hwp
    have hpNot8 : spokes G H p ≠ 8 := fun he => hpNotU (mem_filter.mpr ⟨hpH,he⟩)
    obtain ⟨J,hJ,hLoc,hJ12,hChain,hpJ,hWidth,hR,hK,hD⟩ :=
      rank_twelve_no_p_six_bare_mixed_terminal_round4 ctx hH hAlpha hP h6 hwH hw8 hpH hwp
    have h5 := rank_twelve_no_p_six_positive_isolates_mixed_terminal_five_round4 ctx hH hAlpha hP h6 hPositive
      hwH hw8 hpH hwp hJ hLoc hJ12 hpJ hWidth hR hK hD
    have hLow := rank_twelve_no_p_six_one_isolate_five_terminal_no_low_excess_round4 ctx hH hAlpha hP h6 hIso
      hwH hw8 hpH hwp hJ hLoc hJ12 hpJ hWidth hR h5 hD
    have hwJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) w)
    have hUJ : J ∩ U = U.erase w := by
      have hSub : J ∩ U ⊆ U.erase w := by
        intro x hx
        exact mem_erase.mpr ⟨fun he => hwJ (he ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
      apply eq_of_subset_of_card_le hSub
      rw [card_erase_of_mem hwU,show U.card = 6 from h6,h5]
    have hSub : S.erase w ⊆ J.filter (Bare G t) := by
      intro x hx
      obtain ⟨hxw,hxS⟩ := mem_erase.mp hx
      obtain ⟨hxL,htx⟩ := mem_filter.mp hxS
      have hxU := (mem_filter.mp hxL).1
      have hxJ : x ∈ J := (mem_inter.mp (hUJ.symm ▸ mem_erase.mpr ⟨hxw,hxU⟩)).1
      exact mem_filter.mpr ⟨hxJ,htx⟩
    have hh := card_le_card hSub
    change (S.erase w).card ≤ bareContacts G J t at hh
    have hc := hLow t htH
    omega
  have hBound := rank_twelve_no_p_six_five_leaf_erase_cap_round4 hSsub hL5 hEach
  exact hBound

#print axioms rank_twelve_no_p_six_one_isolate_low_contacts_at_most_two_round4
end Erdos151.Order67
