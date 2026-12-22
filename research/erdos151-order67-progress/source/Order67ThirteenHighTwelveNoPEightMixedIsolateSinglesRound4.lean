import Order67ThirteenHighTwelveNoPEightMixedIsolateAllActiveRound4
/-! Under two isolates each active center has exactly one leaf. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem EightMixedProbe.two_isolates_named_leaf_unique_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hup : Bare G u p) (hI2 : (noPEightIsolates G H).card = 2) :
    noPMixedLeaves G H p = {u} := by
  let U := H.filter (fun x => spokes G H x = 8)
  let I := noPEightIsolates G H
  let J := K.anchors
  obtain ⟨_,_,hProf⟩ := K.isolate_count_and_two_profile_round4 ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup
  obtain ⟨hK6,hSel,hOmit,hGrade,hSp,hFull⟩ := hProf hI2
  change (I \ J).card = 1 at hOmit
  change (J ∩ U).card = 6 at hK6
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < (I \ J).card)
  have hzI := (mem_sdiff.mp hz).1
  have hzJ := (mem_sdiff.mp hz).2
  have hzU := (mem_filter.mp hzI).1
  have hz0 := (mem_filter.mp hzI).2
  have huU : u ∈ U := mem_filter.mpr ⟨huH,hu8⟩
  have hzu : z ≠ u := by
    intro he
    subst z
    have hh : 0 < bareContacts G H u := card_pos.mpr ⟨p,mem_filter.mpr ⟨hpH,hup⟩⟩
    omega
  have hU2 : (U \ J).card = 2 := by
    have hh := card_sdiff_add_card_inter U J
    rw [inter_comm U J] at hh
    change U.card = 8 at h8
    omega
  have hPairSub : ({u,z} : Finset (Fin 67)) ⊆ U \ J := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact mem_sdiff.mpr ⟨huU,K.root_omitted⟩
    · exact mem_sdiff.mpr ⟨hzU,hzJ⟩
  have hPairCard : ({u,z} : Finset (Fin 67)).card = 2 := by simp [Ne.symm hzu]
  have hPair : ({u,z} : Finset (Fin 67)) = U \ J :=
    eq_of_subset_of_card_le hPairSub (by rw [hPairCard,hU2])
  ext t
  constructor
  · intro ht
    have htU := (mem_filter.mp ht).1
    have hpt := (mem_filter.mp ht).2
    have htJ : t ∉ J := fun htJ => K.indep K.center_selected htJ hpt.1.ne hpt.1
    have htPair : t ∈ ({u,z} : Finset (Fin 67)) := hPair.symm ▸ mem_sdiff.mpr ⟨htU,htJ⟩
    simp only [mem_insert,mem_singleton] at htPair
    rcases htPair with he | he
    · exact mem_singleton.mpr he
    · subst t
      have hh : 0 < bareContacts G H z := card_pos.mpr ⟨p,mem_filter.mpr ⟨hpH,flipBare hpt⟩⟩
      omega
  · intro ht
    have he := mem_singleton.mp ht
    subst t
    exact mem_filter.mpr ⟨huU,flipBare hup⟩

open Classical in
theorem EightMixedProbe.two_isolates_all_centers_single_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hup : Bare G u p) (hI2 : (noPEightIsolates G H).card = 2) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    ∀ q ∈ X, (noPMixedLeaves G H q).card = 1 := by
  intro U X q hqX
  have hActive := K.two_isolates_all_centers_active_round4 ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup hI2
  obtain ⟨t,ht⟩ := hActive q hqX
  have htU := (mem_filter.mp ht).1
  have htH := (mem_filter.mp htU).1
  have ht8 := (mem_filter.mp htU).2
  have hqt := (mem_filter.mp ht).2
  have hqH := (mem_sdiff.mp hqX).1
  have hq8 : spokes G H q ≠ 8 := fun he => (mem_sdiff.mp hqX).2 (mem_filter.mpr ⟨hqH,he⟩)
  obtain ⟨Kt⟩ := EightMixedProbe.exists_probe ctx hH hAlpha hP h8 htH ht8 hqH hq8 (flipBare hqt).1
  have hh := Kt.two_isolates_named_leaf_unique_round4 ctx hH hAlpha hP h8 htH ht8 hqH hq8 (flipBare hqt) hI2
  rw [hh,card_singleton]
#print axioms EightMixedProbe.two_isolates_named_leaf_unique_round4
#print axioms EightMixedProbe.two_isolates_all_centers_single_round4
end Erdos151.Order67
