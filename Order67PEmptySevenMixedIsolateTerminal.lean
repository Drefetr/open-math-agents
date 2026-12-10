import Order67PEmptySevenMixedIsolateGrades

/-! Exact mixed-leaf terminal alternatives with the unique seven-hub isolate. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

set_option maxHeartbeats 800000 in
open Classical in
theorem noP_seven_mixed_isolate_terminal_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    ∀ z ∈ U, bareContacts G H z = 0 →
    ∀ u ∈ U, ∀ p ∈ X, Bare G u p →
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ p ∈ J ∧ u ∉ J ∧
      J.card = 12 ∧ (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧
      (∑ x ∈ J, bareDegree G x) = 88 ∧
      (∀ a ≠ u, bareContacts G J a ≤ 2) ∧
      (((J ∩ U).card = 6 ∧ z ∈ J ∧ bareDegree G p = 10 ∧ spokes G H p ≤ 6) ∨
        ((J ∩ U).card = 5 ∧ z ∉ J ∧
          ∀ a ∈ J ∩ X, bareDegree G a = 9 ∧ spokes G H a = 7) ∨
        ((J ∩ U).card = 5 ∧ z ∈ J ∧
          ∃ a b, a ≠ b ∧ J ∩ X = {a,b} ∧ bareDegree G a = 10 ∧
            spokes G H a = 6 ∧ bareDegree G b = 9 ∧ spokes G H b = 7 ∧
              ∀ y ∈ X \ J, bareContacts G (J ∩ H) y = 2)) := by
  intro U X z hz hz0 u hu p hp hup
  let Z := U.filter fun x => bareContacts G H x = 0
  have hZ : Z.card = 1 := by
    have he : Z = H.filter (fun x => spokes G H x = 8 ∧ bareContacts G H x = 0) := by
      ext x
      simp [U,Z,and_assoc]
    rw [he]
    exact noP_seven_mixed_has_unique_isolate hG hNo14 hH hLow hSpokes hAlpha hP hCount
  have hzZ : z ∈ Z := mem_filter.mpr ⟨hz,hz0⟩
  have hZEq : Z = {z} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hzZ)
    (by rw [card_singleton,hZ])).symm
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hp
  have hp8 : spokes G H p ≠ 8 := fun he => hpU (mem_filter.mpr ⟨hpH,he⟩)
  obtain ⟨J,hJ,hLocal,hpJ,huJ,hn,ht,hR,hBudget,h88,_,hk,_,_,hRaw,hδ,hSel⟩ :=
    noP_seven_bare_mixed_leaf_terminal_with_isolate_deficit hG hNo14 hH hLow hSpokes
      hAlpha hP hCount huH hu8 hpH hp8 hup
  have hZpos : Z.Nonempty := ⟨z,hzZ⟩
  have hB := hRaw hZpos
  have hCap := bare_mixed_local_twelve_no_excess_off_root
    hG hNo14 hJ hLocal hn huJ (mem_inter.mpr ⟨hpJ,hpH⟩) hup hR.ge hB.le
  refine ⟨J,hJ,hLocal,hpJ,huJ,hn,ht,hR,hB,hCap,?_⟩
  change (J ∩ U).card = 5 ∨ (J ∩ U).card = 6 at hk
  rcases hk with h5 | h6
  · have hDef := hδ h5 hZpos
    change (∑ x ∈ J ∩ H, (7 - spokes G H x)) = (J ∩ Z).card at hDef
    by_cases hzJ : z ∈ J
    · right; right
      have hOne : J ∩ Z = {z} := by
        rw [hZEq,inter_eq_right.mpr (singleton_subset_iff.mpr hzJ)]
      rw [hOne,card_singleton] at hDef
      obtain ⟨a,b,hab,hAB,ha10,ha6,hb9,hb7⟩ :=
        noP_seven_mixed_five_selected_isolate_grades hG hNo14 hH hLow hSpokes hAlpha hP
          hCount huH hu8 hpH hp8 hup hn ht h88 (mem_inter.mpr ⟨hzJ,hz⟩) hz0 h5 hDef.le
      refine ⟨h5,hzJ,a,b,hab,hAB,ha10,ha6,hb9,hb7,?_⟩
      intro y hy
      obtain ⟨hyX,hyJ⟩ := mem_sdiff.mp hy
      obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hyX
      have hyu : y ≠ u := fun he => hyU (he ▸ hu)
      let W := (H \ J).erase u
      let d (x : Fin 67) := 2 - bareContacts G (J ∩ H) x - (if x ∈ U then 1 else 0)
      have hyW : y ∈ W := mem_erase.mpr ⟨hyu,mem_sdiff.mpr ⟨hyH,hyJ⟩⟩
      have hShort := single_le_sum (s := W) (f := d) (fun _ _ => Nat.zero_le _) hyW
      change d y ≤ ∑ x ∈ W, d x at hShort
      have hyD : d y = 2 - bareContacts G (J ∩ H) y := by simp [d,hyU]
      rw [hyD] at hShort
      change _ + _ + (∑ x ∈ W, d x) + 9 ≤ 2 * (J ∩ U).card at hBudget
      rw [hDef,h5] at hBudget
      have hMono : bareContacts G (J ∩ H) y ≤ bareContacts G J y :=
        card_le_card (filter_subset_filter _ inter_subset_left)
      have := hCap y hyu
      omega
    · right; left
      have hEmpty : J ∩ Z = ∅ := by
        rw [hZEq]
        ext a
        simp only [mem_inter,mem_singleton,notMem_empty,iff_false]
        rintro ⟨ha,he⟩
        exact hzJ (he ▸ ha)
      rw [hEmpty,card_empty] at hDef
      refine ⟨h5,hzJ,?_⟩
      intro a ha
      obtain ⟨haJ,haX⟩ := mem_inter.mp ha
      obtain ⟨haH,haU⟩ := mem_sdiff.mp haX
      have hh := noP_seven_mixed_five_omitted_isolate_grades hG hNo14 hH hLow hSpokes hAlpha
        hP hCount huH hu8 hpH hp8 hup hn ht h88 hDef a (mem_inter.mpr ⟨haJ,haH⟩)
      exact ⟨hh.1,hh.2 (fun he => haU (mem_filter.mpr ⟨haH,he⟩))⟩
  · left
    have hzJ := hSel h6 hzZ
    exact ⟨h6,hzJ,noP_seven_mixed_six_selected_isolate_parent_grade hG hNo14 hH hLow
      hSpokes hAlpha hP hCount huH hu8 (mem_inter.mpr ⟨hpJ,hpH⟩) hp8 hup hn ht
      h88 (mem_inter.mpr ⟨hzJ,hz⟩) hz0 h6⟩

#print axioms noP_seven_mixed_isolate_terminal_profile

end Erdos151.Order67.ThirteenHighThirteen
