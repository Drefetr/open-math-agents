import Order67PEmptyEightFourStarIncidence

/-! Convert the raw local terminal cap into the residual form used by incidence. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem four_star_remaining_excess_zero_of_offroot_cap
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (hOff : ∀ y, y ≠ u → bareContacts G J y ≤ 2) :
    bareRemainingExcess G H J u = 0 := by
  let O : Finset (Fin 67) := (Finset.univ \ J).erase u
  let V : Finset (Fin 67) := (H \ J).erase u
  have hFullZero : ∑ y ∈ O, (bareContacts G J y - 2) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    have hyu : y ≠ u := (Finset.mem_erase.mp hy).1
    exact Nat.sub_eq_zero_of_le (hOff y hyu)
  have hHighZero : ∑ y ∈ V, (bareContacts G (J ∩ H) y - 2) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    have hyu : y ≠ u := (Finset.mem_erase.mp hy).1
    have hmono := Finset.card_le_card (Finset.filter_subset_filter (Bare G y)
      (Finset.inter_subset_left : J ∩ H ⊆ J))
    change bareContacts G (J ∩ H) y ≤ bareContacts G J y at hmono
    exact Nat.sub_eq_zero_of_le (hmono.trans (hOff y hyu))
  change (∑ y ∈ (Finset.univ \ J).erase u, (bareContacts G J y - 2)) -
      ∑ y ∈ (H \ J).erase u, (bareContacts G (J ∩ H) y - 2) = 0
  rw [hFullZero,hHighZero]

open Classical in
theorem four_star_pair_terminal_zero_excess
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun x => spokes G H x = 8).card = 8)
    (hOne : ∀ x ∈ H, spokes G H x = 8 → bareContacts G H x = 1)
    (hNoPair : ∀ a ∈ H, spokes G H a = 8 → ∀ b ∈ H,
      spokes G H b = 8 → ¬ Bare G a b)
    (hProfile : ∀ x ∈ H \ H.filter (fun z => spokes G H z = 8),
      bareContacts G (H.filter (fun z => spokes G H z = 8)) x = 0 ∨
      bareContacts G (H.filter (fun z => spokes G H z = 8)) x = 2)
    {u v r : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v)
    (hvU : bareContacts G (H.filter (fun x => spokes G H x = 8)) v = 2)
    (hr : r ∈ H) (hr8 : spokes G H r ≠ 8)
    (hrU : bareContacts G (H.filter (fun x => spokes G H x = 8)) r = 0)
    (hrv : r ≠ v) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ u ∉ J ∧
      H.filter (fun x => spokes G H x = 8) \
        (H.filter (fun x => spokes G H x = 8)).filter (Bare G v) ⊆ J ∧
      bareRemainingExcess G H J u = 0 := by
  let U := H.filter (fun x => spokes G H x = 8)
  have hDegreeCap := (noP_eight_mixed_grade_caps hG hNo14 hH hLow hSpokes
    hAlpha hP hCount hu hu8 hv hv8 huv.1).1 v hv
  by_cases hTen : bareDegree G v = 10
  · obtain ⟨J,hJ,_hLocal,_hvJ,huJ,_h12,_hJH,_hK,hRet,hvSpoke,hOmit,hRem⟩ :=
      four_star_grade_ten_terminal_zero_remaining_excess hG hNo14 hH hLow hSpokes
        hAlpha hP hCount hNoPair hu hu8 hv hv8 huv hvU hr hr8 hrU hrv hTen
    have hSelect : U \ U.filter (Bare G v) ⊆ J := by
      intro x hx
      have hxU := (Finset.mem_sdiff.mp hx).1
      have hxNotPair := (Finset.mem_sdiff.mp hx).2
      by_contra hxJ
      have hxOmit : x ∈ U \ J := Finset.mem_sdiff.mpr ⟨hxU,hxJ⟩
      rw [hOmit] at hxOmit
      exact hxNotPair hxOmit
    exact ⟨J,hJ,huJ,hSelect,hRem⟩
  · have hDegree9 : bareDegree G v ≤ 9 := by omega
    obtain ⟨J,hJ,hLocal,hvJ,huJ,h12,hRet,hJH,hK,hOmit⟩ :=
      noP_eight_four_star_terminal_omits_just_its_pair hG hNo14 hH hLow hSpokes
        hAlpha hP hCount hOne hNoPair hProfile hu hu8 hv hv8 huv hvU
    let S : Finset (Fin 67) := J ∩ H
    let K : Finset (Fin 67) := J ∩ U
    have hSK : K ⊆ S := by
      intro x hx
      exact mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).1⟩
    have hvS : v ∈ S := mem_inter.mpr ⟨hvJ,hv⟩
    have hvNotK : v ∉ K := by
      intro h
      exact hv8 (mem_filter.mp (mem_inter.mp h).2).2
    have hRestCard : (S \ K).card = 1 := by
      have hp := card_sdiff_add_card_inter S K
      rw [inter_eq_right.mpr hSK,hJH,hK] at hp
      omega
    have hRestEq : S \ K = {v} := by
      apply eq_of_subset_of_card_le
      · intro x hx
        by_contra hxv
        have hp : ({v,x} : Finset (Fin 67)) ⊆ S \ K := by
          intro y hy
          simp only [mem_insert,mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact mem_sdiff.mpr ⟨hvS,hvNotK⟩
          · exact hx
        have hle := card_le_card hp
        have hxne : x ≠ v := by
          intro e
          apply hxv
          simp [e]
        rw [card_pair hxne.symm] at hle
        omega
      · rw [card_singleton,hRestCard]
    have hUgrade (x : Fin 67) (hx : x ∈ H) (hx8 : spokes G H x = 8) :
        bareDegree G x ≤ 9 :=
      noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hx hx8
    have hRawCap := noP_eight_mixed_six_raw_add_selected_isolates_le_of_grade
      hLow (g := 9)
      (fun x hx => by
        have hxS : x ∈ S := (mem_sdiff.mp hx).1
        have hxK : x ∉ K := (mem_sdiff.mp hx).2
        have hxRest : x ∈ S \ K := mem_sdiff.mpr ⟨hxS,hxK⟩
        rw [hRestEq] at hxRest
        have hxv : x = v := by simpa using hxRest
        rw [hxv]
        exact hDegree9)
      hUgrade h12 hJH hK
    have hRaw : (∑ x ∈ J, bareDegree G x) ≤ 88 := by omega
    have hOff := bare_mixed_local_twelve_no_excess_off_root hG hNo14 hJ hLocal
      h12 huJ (mem_inter.mpr ⟨hvJ,hv⟩) huv (by omega) hRaw
    have hRem : bareRemainingExcess G H J u = 0 :=
      four_star_remaining_excess_zero_of_offroot_cap hOff
    have hSelect : U \ U.filter (Bare G v) ⊆ J := by
      intro x hx
      have hxU := (Finset.mem_sdiff.mp hx).1
      have hxNotPair := (Finset.mem_sdiff.mp hx).2
      by_contra hxJ
      have hxOmit : x ∈ U \ J := Finset.mem_sdiff.mpr ⟨hxU,hxJ⟩
      rw [hOmit] at hxOmit
      exact hxNotPair hxOmit
    exact ⟨J,hJ,huJ,hSelect,hRem⟩

open Classical in
theorem four_star_mixed_profile_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun x => spokes G H x = 8).card = 8)
    (hOne : ∀ x ∈ H, spokes G H x = 8 → bareContacts G H x = 1)
    (hNoPair : ∀ a ∈ H, spokes G H a = 8 → ∀ b ∈ H,
      spokes G H b = 8 → ¬ Bare G a b)
    (hProfile : ∀ x ∈ H \ H.filter (fun z => spokes G H z = 8),
      bareContacts G (H.filter (fun z => spokes G H z = 8)) x = 0 ∨
      bareContacts G (H.filter (fun z => spokes G H z = 8)) x = 2)
    (P : Fin 4 → Finset (Fin 67)) (c : Fin 4 → Fin 67) (r : Fin 67)
    (hPairEq : ∀ i, P i =
      (H.filter (fun x => spokes G H x = 8)).filter (Bare G (c i)))
    (hPairCard : ∀ i, (P i).card = 2)
    (hPairDisjoint : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hCover : ∀ x ∈ H.filter (fun x => spokes G H x = 8), ∃! i : Fin 4, x ∈ P i)
    (hcH : ∀ i, c i ∈ H) (hc8 : ∀ i, spokes G H (c i) ≠ 8)
    (hr : r ∈ H) (hr8 : spokes G H r ≠ 8)
    (hrU : bareContacts G (H.filter (fun x => spokes G H x = 8)) r = 0)
    (hrCenters : ∀ i, r ≠ c i)
    (hTriple : ∃ y ∉ H,
      3 ≤ bareContacts G (H.filter (fun x => spokes G H x = 8)) y) : False := by
  let U := H.filter (fun x => spokes G H x = 8)
  have hPairSub : ∀ i, P i ⊆ U := by
    intro i
    rw [hPairEq i]
    exact filter_subset _ _
  have hTerminal : ∀ i : Fin 4, ∃ J : Finset (Fin 67), ∃ m : Fin 67,
      G.IsIndepSet J ∧ m ∈ H ∧ m ∉ J ∧ U \ P i ⊆ J ∧
      bareRemainingExcess G H J m = 0 := by
    intro i
    obtain ⟨u,huP⟩ := Finset.card_pos.mp (by rw [hPairCard i]; omega)
    have huFilter : u ∈ U.filter (Bare G (c i)) := by
      rw [← hPairEq i]
      exact huP
    obtain ⟨huU,huCenter⟩ := mem_filter.mp huFilter
    obtain ⟨huH,hu8⟩ := mem_filter.mp huU
    have huv : Bare G u (c i) := by
      exact ⟨huCenter.1.symm, fun ⟨z,hzu,hzv⟩ => huCenter.2 ⟨z,hzv,hzu⟩⟩
    have hCenterH : c i ∈ H := hcH i
    have hCenter8 : spokes G H (c i) ≠ 8 := hc8 i
    have hCenterU : bareContacts G U (c i) = 2 := by
      change (U.filter (Bare G (c i))).card = 2
      rw [← hPairEq i,hPairCard i]
    obtain ⟨J,hJ,huNotJ,hSelect,hRem⟩ :=
      four_star_pair_terminal_zero_excess (u := u) (v := c i) (r := r)
        hG hNo14 hH hLow hSpokes hAlpha hP hCount hOne hNoPair hProfile
        huH hu8 hCenterH hCenter8 huv hCenterU hr hr8 hrU (hrCenters i)
    refine ⟨J,u,hJ,huH,huNotJ,?_ ,hRem⟩
    rw [hPairEq i]
    exact hSelect
  exact four_star_terminal_low_contact_contradiction P hPairSub hPairCard
    hPairDisjoint hCover hTerminal hTriple

#print axioms four_star_pair_terminal_zero_excess
#print axioms four_star_mixed_profile_impossible

end Erdos151.Order67.ThirteenHighThirteen
