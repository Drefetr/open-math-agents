import Order67PEmptySevenMixedIsolateFreeFinish

/-! Exact grades in a five-hub terminal that omits the exceptional isolate. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_seven_mixed_five_omitted_isolate_grades
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v)
    (hn : J.card = 12) (ht : (J ∩ H).card = 7)
    (hRaw : 88 ≤ ∑ x ∈ J, bareDegree G x)
    (hDef : (∑ x ∈ J ∩ H, (7 - spokes G H x)) = 0) :
    ∀ x ∈ J ∩ H, bareDegree G x = 9 ∧
      (spokes G H x ≠ 8 → spokes G H x = 7) := by
  apply noP_eight_mixed_five_selected_high_grades hLow hSpokes _ hn ht hRaw hDef
  intro x hx hx7
  by_cases hx8 : spokes G H x = 8
  · exact noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hx hx8
  · have h11 := (noP_grade_caps_of_eight_spoke_count_ge_seven
      hG hNo14 hH hLow hSpokes hAlpha hP hCount.ge).1 x hx
    have hn11 := noP_seven_or_eight_bare_grade_ne_eleven hG hNo14 hH hLow
      hSpokes hAlpha hP hCount.ge (by omega) hx
    have hx7' : spokes G H x = 7 := by have := hSpokes x hx; omega
    have hn10 : bareDegree G x ≠ 10 := fun h =>
      noP_seven_mixed_grade_ten_seven_impossible hG hNo14 hH hLow hSpokes hAlpha hP
        hCount hu hu8 hv hv8 huv.1 hx hx7' h
    omega

#print axioms noP_seven_mixed_five_omitted_isolate_grades

open Classical in
private theorem selected_isolate_center_grade_sum
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {z : Fin 67}
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hUgrade : ∀ x ∈ H, spokes G H x = 8 → bareDegree G x ≤ 9)
    (hn : J.card = 12) (ht : (J ∩ H).card = 7)
    (hRaw : 88 ≤ ∑ x ∈ J, bareDegree G x)
    (hz : z ∈ J ∩ H.filter (fun x => spokes G H x = 8))
    (hz8 : bareDegree G z = 8) :
    let U := H.filter fun x => spokes G H x = 8
    let K := J ∩ U
    let V := J ∩ (H \ U)
    V.card + K.card = 7 ∧ 89 ≤ 25 + 9 * K.card + ∑ x ∈ V, bareDegree G x := by
  let U := H.filter fun x => spokes G H x = 8
  let K := J ∩ U
  let V := J ∩ (H \ U)
  let S := J ∩ H
  have hKS : K ⊆ S := fun x hx =>
    mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).1⟩
  have hEq : S \ K = V := by
    ext x
    simp only [S,K,V,mem_inter,mem_sdiff]
    tauto
  have hPart := card_sdiff_add_card_eq_card hKS
  rw [hEq] at hPart
  change V.card + K.card = S.card at hPart
  have hK : (∑ x ∈ K, bareDegree G x) + 1 ≤ 9 * K.card := by
    have hzK : z ∈ K := hz
    have hSplit := sum_erase_add K (bareDegree G) hzK
    have hCap := sum_le_sum (s := K.erase z) fun x hx => by
      obtain ⟨hxH,hx8⟩ := mem_filter.mp (mem_inter.mp (mem_erase.mp hx).2).2
      exact hUgrade x hxH hx8
    rw [sum_const,smul_eq_mul,card_erase_of_mem hzK] at hCap
    change (∑ x ∈ K.erase z, bareDegree G x) ≤ (K.card - 1) * 9 at hCap
    change (∑ x ∈ K.erase z, bareDegree G x) + bareDegree G z =
      ∑ x ∈ K, bareDegree G x at hSplit
    have hKpos := card_pos.mpr ⟨z,hzK⟩
    omega
  have hL := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hL
  have hLCard := card_sdiff_add_card_inter J H
  have hSplit := sum_sdiff (f := bareDegree G) hKS
  rw [hEq] at hSplit
  have hSplitL := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
  change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + _ = _ at hSplitL
  rw [sdiff_inter_self_left] at hSplitL
  change S.card = 7 at ht
  change (J \ H).card + S.card = J.card at hLCard
  change V.card + K.card = 7 ∧ 89 ≤ 25 + 9 * K.card + ∑ x ∈ V, bareDegree G x
  exact ⟨by omega,by omega⟩

open Classical in
private theorem seven_mixed_grade_caps_for_selected_isolate
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7)
    (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H) (hv8 : spokes G H v ≠ 8)
    (huv : Bare G u v) :
    (∀ x ∈ H, bareDegree G x ≤ 10) ∧
      (∀ x ∈ H, 7 ≤ spokes G H x → bareDegree G x ≤ 9) := by
  have hGrade (x : Fin 67) (hx : x ∈ H) : bareDegree G x ≤ 10 := by
    have h11 := (noP_grade_caps_of_eight_spoke_count_ge_seven
      hG hNo14 hH hLow hSpokes hAlpha hP hCount.ge).1 x hx
    have hn := noP_seven_or_eight_bare_grade_ne_eleven hG hNo14 hH hLow hSpokes
      hAlpha hP hCount.ge (by omega) hx
    omega
  refine ⟨hGrade,?_⟩
  intro x hx hs
  by_cases h8 : spokes G H x = 8
  · exact noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hx h8
  · have h7 : spokes G H x = 7 := by have := hSpokes x hx; omega
    have hn : bareDegree G x ≠ 10 := fun he =>
      noP_seven_mixed_grade_ten_seven_impossible hG hNo14 hH hLow hSpokes hAlpha hP
        hCount hu hu8 hv hv8 huv.1 hx h7 he
    have := hGrade x hx
    omega

open Classical in
theorem noP_seven_mixed_five_selected_isolate_grades
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7)
    {u v z : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v)
    (hn : J.card = 12) (ht : (J ∩ H).card = 7)
    (hRaw : 88 ≤ ∑ x ∈ J, bareDegree G x)
    (hz : z ∈ J ∩ H.filter (fun x => spokes G H x = 8)) (hz0 : bareContacts G H z = 0)
    (hk : (J ∩ H.filter (fun x => spokes G H x = 8)).card = 5)
    (hDef : (∑ x ∈ J ∩ H, (7 - spokes G H x)) ≤ 1) :
    let U := H.filter fun x => spokes G H x = 8
    let V := J ∩ (H \ U)
    ∃ a b, a ≠ b ∧ V = {a,b} ∧ bareDegree G a = 10 ∧ spokes G H a = 6 ∧
      bareDegree G b = 9 ∧ spokes G H b = 7 := by
  let U := H.filter fun x => spokes G H x = 8
  let V := J ∩ (H \ U)
  have hUgrade (x : Fin 67) (hx : x ∈ H) (hx8 : spokes G H x = 8) :
      bareDegree G x ≤ 9 :=
    noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hx hx8
  have hz8 : bareDegree G z = 8 := by
    obtain ⟨h,hc⟩ := ManyHigh.bare_row_cut (G := G) (H := H) z
    have hs := (mem_filter.mp (mem_inter.mp hz).2).2
    change spokes G H z = 8 at hs
    omega
  obtain ⟨hCard,hSum⟩ := selected_isolate_center_grade_sum hLow hUgrade hn ht hRaw hz hz8
  change V.card + (J ∩ U).card = 7 at hCard
  change 89 ≤ 25 + 9 * (J ∩ U).card + ∑ x ∈ V, bareDegree G x at hSum
  change (J ∩ U).card = 5 at hk
  obtain ⟨a,b,hab,hV⟩ := card_eq_two.mp (show V.card = 2 by omega)
  have ha : a ∈ V := by rw [hV]; simp
  have hb : b ∈ V := by rw [hV]; simp
  have hIn (x : Fin 67) (hx : x ∈ V) : x ∈ J ∩ H :=
    mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_sdiff.mp (mem_inter.mp hx).2).1⟩
  have hXSp (x : Fin 67) (hx : x ∈ V) : spokes G H x ≤ 7 := by
    have h := hSpokes x (mem_inter.mp (hIn x hx)).2
    have hn : spokes G H x ≠ 8 := fun he => (mem_sdiff.mp (mem_inter.mp hx).2).2
      (mem_filter.mpr ⟨(mem_inter.mp (hIn x hx)).2,he⟩)
    omega
  obtain ⟨hGrade,hSeven⟩ := seven_mixed_grade_caps_for_selected_isolate
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv hv8 huv
  have hA := hGrade a (mem_inter.mp (hIn a ha)).2
  have hB := hGrade b (mem_inter.mp (hIn b hb)).2
  have hsa := hXSp a ha
  have hsb := hXSp b hb
  rw [hV,sum_insert (by simp [hab]),sum_singleton] at hSum
  have hShape (x y : Fin 67) (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≠ y)
      (hx10 : bareDegree G x = 10) : spokes G H x = 6 ∧ spokes G H y = 7 ∧ bareDegree G y ≤ 9 := by
    have hdx := add_le_sum (s := J ∩ H) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (hIn x hx) (hIn y hy) hxy
    have hxs := hXSp x hx
    have hys := hXSp y hy
    have hn : ¬ 7 ≤ spokes G H x := fun he => by
      have := hSeven x (mem_inter.mp (hIn x hx)).2 he
      omega
    have hy7 : spokes G H y = 7 := by omega
    exact ⟨by omega,hy7,hSeven y (mem_inter.mp (hIn y hy)).2 (by omega)⟩
  by_cases ha10 : bareDegree G a = 10
  · obtain ⟨ha6,hb7,hb9⟩ := hShape a b ha hb hab ha10
    exact ⟨a,b,hab,hV,ha10,ha6,by omega,hb7⟩
  · have hb10 : bareDegree G b = 10 := by omega
    obtain ⟨hb6,ha7,ha9⟩ := hShape b a hb ha hab.symm hb10
    exact ⟨b,a,hab.symm,hV.trans (pair_comm a b),hb10,hb6,by omega,ha7⟩

#print axioms noP_seven_mixed_five_selected_isolate_grades

open Classical in
theorem noP_seven_mixed_six_selected_isolate_parent_grade
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7)
    {u v z : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ J ∩ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v)
    (hn : J.card = 12) (ht : (J ∩ H).card = 7)
    (hRaw : 88 ≤ ∑ x ∈ J, bareDegree G x)
    (hz : z ∈ J ∩ H.filter (fun x => spokes G H x = 8)) (hz0 : bareContacts G H z = 0)
    (hk : (J ∩ H.filter (fun x => spokes G H x = 8)).card = 6) :
    bareDegree G v = 10 ∧ spokes G H v ≤ 6 := by
  let U := H.filter fun x => spokes G H x = 8
  let V := J ∩ (H \ U)
  have hUgrade (x : Fin 67) (hx : x ∈ H) (hx8 : spokes G H x = 8) :
      bareDegree G x ≤ 9 :=
    noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hx hx8
  have hz8 : bareDegree G z = 8 := by
    obtain ⟨h,hc⟩ := ManyHigh.bare_row_cut (G := G) (H := H) z
    have hs := (mem_filter.mp (mem_inter.mp hz).2).2
    change spokes G H z = 8 at hs
    omega
  obtain ⟨hCard,hSum⟩ := selected_isolate_center_grade_sum hLow hUgrade hn ht hRaw hz hz8
  change V.card + (J ∩ U).card = 7 at hCard
  change 89 ≤ 25 + 9 * (J ∩ U).card + ∑ x ∈ V, bareDegree G x at hSum
  change (J ∩ U).card = 6 at hk
  have hvH := (mem_inter.mp hv).2
  have hvV : v ∈ V := mem_inter.mpr ⟨(mem_inter.mp hv).1,
    mem_sdiff.mpr ⟨hvH,fun h => hv8 (mem_filter.mp h).2⟩⟩
  have hV : V = {v} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hvV)
    (by rw [card_singleton]; omega)).symm
  rw [hV,sum_singleton] at hSum
  obtain ⟨hGrade,hSeven⟩ := seven_mixed_grade_caps_for_selected_isolate
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hvH hv8 huv
  have hvCap := hGrade v hvH
  have hv10 : bareDegree G v = 10 := by omega
  refine ⟨hv10,?_⟩
  by_contra! h
  have := hSeven v hvH h
  omega

#print axioms noP_seven_mixed_six_selected_isolate_parent_grade

end Erdos151.Order67.ThirteenHighThirteen
