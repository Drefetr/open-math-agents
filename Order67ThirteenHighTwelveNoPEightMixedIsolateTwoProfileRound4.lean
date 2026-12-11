import Order67ThirteenHighTwelveNoPEightMixedIsolateBudget
/-! A two-isolate probe has exactly one selected isolate and no exterior shortage. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem EightMixedProbe.isolate_count_and_two_profile_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hup : Bare G u p) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    let I := noPEightIsolates G H
    let J := K.anchors
    I.card ≤ 2 ∧ (0 < I.card → (J ∩ U).card = 6) ∧ (I.card = 2 →
      (J ∩ U).card = 6 ∧ (J ∩ I).card = 1 ∧ (I \ J).card = 1 ∧
      bareDegree G p = 10 ∧ spokes G H p = 6 ∧
      ∀ y ∈ X \ J, 2 ≤ bareContacts G (J ∩ H) y) := by
  intro U X I J
  let S := J ∩ H
  let O := (H \ J).erase u
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let q : Fin 67 → Nat := fun y => 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
  let k := (J ∩ U).card
  have huI : u ∉ I := by
    intro hu
    have hz := (mem_filter.mp hu).2
    have hh : 0 < bareContacts G H u := card_pos.mpr ⟨p,mem_filter.mpr ⟨hpH,hup⟩⟩
    omega
  have hO : I \ J ⊆ O := by
    intro x hx
    have hxI := (mem_sdiff.mp hx).1
    have hxJ := (mem_sdiff.mp hx).2
    have hxU := (mem_filter.mp hxI).1
    have hxH := (mem_filter.mp hxU).1
    have hxu : x ≠ u := fun he => huI (he ▸ hxI)
    exact mem_erase.mpr ⟨hxu,mem_sdiff.mpr ⟨hxH,hxJ⟩⟩
  have hq (x : Fin 67) (hx : x ∈ I) : q x = 1 := by
    have hxU := (mem_filter.mp hx).1
    have hxZero : bareContacts G H x = 0 := (mem_filter.mp hx).2
    change x ∈ U at hxU
    have hSub := card_le_card (filter_subset_filter (Bare G x) (show S ⊆ H from inter_subset_right))
    change bareContacts G S x ≤ bareContacts G H x at hSub
    change 2 - bareContacts G S x - (if x ∈ U then 1 else 0) = 1
    simp only [if_pos hxU]
    omega
  have hShort : (I \ J).card ≤ ∑ x ∈ O, q x := by
    have hh := sum_le_sum_of_subset_of_nonneg (f := q) hO (fun _ _ _ => Nat.zero_le _)
    have he : (∑ x ∈ I \ J, q x) = (I \ J).card := by
      calc
        _ = ∑ _x ∈ I \ J, (1 : Nat) := sum_congr rfl (fun x hx => hq x (mem_sdiff.mp hx).1)
        _ = _ := by simp
    omega
  have hOmitU : (I \ J).card + 1 + k ≤ 8 := by
    have hIns : insert u (I \ J) ⊆ U \ J := by
      intro x hx
      rcases mem_insert.mp hx with he | hx
      · subst x; exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨huH,hu8⟩,K.root_omitted⟩
      · exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hx).1).1,(mem_sdiff.mp hx).2⟩
    have huNot : u ∉ I \ J := fun h => huI (mem_sdiff.mp h).1
    have hh := card_le_card hIns
    rw [card_insert_of_notMem huNot] at hh
    have hSplit := card_sdiff_add_card_inter U J
    rw [inter_comm U J] at hSplit
    change U.card = 8 at h8
    omega
  have hBudget := K.budget
  change 10 + δ + bareRemainingExcess G H J u + (∑ x ∈ O, q x) ≤ 2 * k at hBudget
  have hUp : k ≤ 6 := K.count_upper
  have hGrade := K.selected_isolates_by_center_grade ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup
  change (J ∩ I).card ≤ bareDegree G p - 9 at hGrade
  have hpBound := rank_twelve_no_p_eight_mark_grade_le_ten ctx hH hAlpha hP h8 hpH
  have hpSp := ctx.spokesCap p hpH
  have hpSp7 : spokes G H p ≤ 7 := by omega
  have hpDef := single_le_sum (s := S) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _)
    (mem_inter.mpr ⟨K.center_selected,hpH⟩)
  change 7 - spokes G H p ≤ δ at hpDef
  have hISplit := card_sdiff_add_card_inter I J
  rw [inter_comm I J] at hISplit
  have hK5 : k = 5 → I.card = 0 := by
    intro hk
    have hp7 : spokes G H p = 7 := by omega
    have hpNot10 : bareDegree G p ≠ 10 := fun h => rank_twelve_no_p_large_excludes_ten_seven ctx hH hAlpha hP h8.ge hpH h hp7
    omega
  have hK6 : k = 6 → I.card ≤ 2 := by
    intro hk
    by_cases hs : (J ∩ I).card = 0
    · omega
    · have hp10 : bareDegree G p = 10 := by omega
      have hpNot7 : spokes G H p ≠ 7 := fun h => rank_twelve_no_p_large_excludes_ten_seven ctx hH hAlpha hP h8.ge hpH hp10 h
      have hp6 : spokes G H p ≤ 6 := by omega
      omega
  have hLe : I.card ≤ 2 := by
    have hk : k = 5 ∨ k = 6 := by omega
    rcases hk with hk | hk
    · have hh := hK5 hk
      omega
    · exact hK6 hk
  refine ⟨hLe,?_,?_⟩
  · intro hPos
    have hk : k = 5 ∨ k = 6 := by omega
    rcases hk with hk | hk
    · have hh := hK5 hk
      omega
    · exact hk
  intro hI2
  have hk6 : k = 6 := by
    have hk : k = 5 ∨ k = 6 := by omega
    rcases hk with hk | hk
    · have hh := hK5 hk
      omega
    · exact hk
  have hs1 : (J ∩ I).card = 1 := by
    by_contra hs
    have hs0 : (J ∩ I).card = 0 := by omega
    omega
  have ho1 : (I \ J).card = 1 := by omega
  have hp10 : bareDegree G p = 10 := by omega
  have hpNot7 : spokes G H p ≠ 7 := fun h => rank_twelve_no_p_large_excludes_ten_seven ctx hH hAlpha hP h8.ge hpH hp10 h
  have hp6 : spokes G H p = 6 := by omega
  have hδ : δ = 1 := by omega
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < (I \ J).card)
  have hzO := hO hz
  have hzq : q z = 1 := hq z (mem_sdiff.mp hz).1
  have hErase := sum_erase_add O q hzO
  have hRest : (∑ x ∈ O.erase z, q x) = 0 := by omega
  refine ⟨hk6,hs1,ho1,hp10,hp6,?_⟩
  intro y hy
  have hyX := (mem_sdiff.mp hy).1
  have hyJ := (mem_sdiff.mp hy).2
  have hyH := (mem_sdiff.mp hyX).1
  have hyNotU := (mem_sdiff.mp hyX).2
  have hyu : y ≠ u := fun he => hyNotU (he ▸ mem_filter.mpr ⟨huH,hu8⟩)
  have hyz : y ≠ z := by
    intro he
    subst y
    exact hyNotU (mem_filter.mp (mem_sdiff.mp hz).1).1
  have hyO : y ∈ O.erase z := mem_erase.mpr ⟨hyz,mem_erase.mpr ⟨hyu,mem_sdiff.mpr ⟨hyH,hyJ⟩⟩⟩
  have hh := single_le_sum (s := O.erase z) (f := q) (fun _ _ => Nat.zero_le _) hyO
  rw [hRest] at hh
  have hyq : q y = 0 := by omega
  change 2 - bareContacts G S y - (if y ∈ U then 1 else 0) = 0 at hyq
  simp only [if_neg hyNotU,Nat.sub_zero] at hyq
  change 2 ≤ bareContacts G S y
  omega
#print axioms EightMixedProbe.isolate_count_and_two_profile_round4
end Erdos151.Order67
