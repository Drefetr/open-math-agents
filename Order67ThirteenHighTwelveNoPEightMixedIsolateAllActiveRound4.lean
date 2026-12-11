import Order67ThirteenHighTwelveNoPEightMixedIsolateTwoProfileRound4
/-! Two isolates force every exterior high to have a mixed bare leaf. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem EightMixedProbe.two_isolates_all_centers_active_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hup : Bare G u p) (hI2 : (noPEightIsolates G H).card = 2) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    ∀ q ∈ X, (noPMixedLeaves G H q).Nonempty := by
  intro U X
  let J := K.anchors
  let S := J ∩ H
  let T := J ∩ X
  have hpX : p ∈ X := mem_sdiff.mpr ⟨hpH,fun h => hp8 (mem_filter.mp h).2⟩
  have hpT : p ∈ T := mem_inter.mpr ⟨K.center_selected,hpX⟩
  obtain ⟨_,_,hProf⟩ := K.isolate_count_and_two_profile_round4 ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup
  obtain ⟨hK6,hSel,hOmit,hGrade,hSp,hFull⟩ := hProf hI2
  change (J ∩ U).card = 6 at hK6
  have hWidth := (K.exterior_crossing_lower hH h8 huH hu8).1
  change T.card + (J ∩ U).card = 7 at hWidth
  have hT1 : T.card = 1 := by omega
  obtain ⟨a,ha⟩ := card_eq_one.mp hT1
  have hpa : p = a := by rw [ha] at hpT; exact mem_singleton.mp hpT
  have hT : T = {p} := by simpa [hpa] using ha
  intro q hqX
  by_cases hqp : q = p
  · subst q
    exact ⟨u,mem_filter.mpr ⟨mem_filter.mpr ⟨huH,hu8⟩,flipBare hup⟩⟩
  have hqJ : q ∉ J := by
    intro hqJ
    have hqT : q ∈ T := mem_inter.mpr ⟨hqJ,hqX⟩
    rw [hT] at hqT
    exact hqp (mem_singleton.mp hqT)
  have hqFull : 2 ≤ bareContacts G S q := hFull q (mem_sdiff.mpr ⟨hqX,hqJ⟩)
  by_contra hNone
  have hNo (w : Fin 67) (hwU : w ∈ U) : ¬ Bare G q w := by
    intro hqw
    exact hNone ⟨w,mem_filter.mpr ⟨hwU,hqw⟩⟩
  have hSub : S.filter (Bare G q) ⊆ {p} := by
    intro w hw
    have hwS := (mem_filter.mp hw).1
    have hwJ := (mem_inter.mp hwS).1
    have hwH := (mem_inter.mp hwS).2
    have hwBare := (mem_filter.mp hw).2
    have hwNotU : w ∉ U := fun hwU => hNo w hwU hwBare
    have hwT : w ∈ T := mem_inter.mpr ⟨hwJ,mem_sdiff.mpr ⟨hwH,hwNotU⟩⟩
    rw [hT] at hwT
    exact hwT
  have hh := card_le_card hSub
  simp only [card_singleton] at hh
  change bareContacts G S q ≤ 1 at hh
  omega
#print axioms EightMixedProbe.two_isolates_all_centers_active_round4
end Erdos151.Order67
