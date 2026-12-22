import Order67PEmptyEightMixedIsolates

/-! Local twelve-terminals at double centres with one isolated hub. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_one_isolate_double_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hZ1 : ((H.filter fun y => spokes G H y = 8).filter
      (fun y => bareContacts G H y = 0)).card = 1)
    {v : Fin 67} (hv : v ∈ H) (hv8 : spokes G H v ≠ 8)
    (hv2 : bareContacts G (H.filter fun y => spokes G H y = 8) v = 2) :
    let U := H.filter fun y => spokes G H y = 8
    bareDegree G v = 10 ∧ ∃ J : Finset (Fin 67),
      G.IsIndepSet J ∧ (J ∩ H) \ U = {v} ∧ U \ J = U.filter (Bare G v) ∧
      (7 - spokes G H v) +
        (∑ y ∈ (H \ U) \ {v}, (2 - bareContacts G (J ∩ H) y)) ≤ 2 := by
  let U := H.filter fun y => spokes G H y = 8
  let Z := U.filter (fun y => bareContacts G H y = 0)
  let X := H \ U
  have hU : U.card = 8 := hCount
  have hZ : Z.card = 1 := hZ1
  have hvU : v ∉ U := fun h => hv8 (mem_filter.mp h).2
  have hvC : bareContacts G U v = 2 := hv2
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < bareContacts G U v)
  obtain ⟨huU,hvu⟩ := mem_filter.mp hu
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨z,hzb,hza⟩ => h.2 ⟨z,hza,hzb⟩⟩
  have huv := hRev hvu
  obtain ⟨J,hJ,_,hvJ,_,hn,ht,_,hBudget,hRawFloor,hCases⟩ :=
    noP_eight_bare_mixed_leaf_terminal hG hNo14 hH hLow hSpokes hAlpha
      hP hCount huH hu8 hv hv8 huv
  rcases hCases with ⟨_,hEmpty⟩ | ⟨hk,_,_,_⟩
  · have h : Z = ∅ := hEmpty
    simp [h] at hZ
  let S := J ∩ H
  let K := J ∩ U
  have hK : K.card = 6 := hk
  have hXS : S \ U = {v} := by
    have hInt : S ∩ U = K := by
      ext x
      simp only [S,K,U,mem_inter,mem_filter]
      tauto
    have hPart := card_sdiff_add_card_inter S U
    rw [hInt] at hPart
    have hS : S.card = 7 := ht
    have hvS : v ∈ S := mem_inter.mpr ⟨hvJ,hv⟩
    exact (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hvS,hvU⟩))
      (by rw [card_singleton]; omega)).symm
  have hUmiss : U \ J = U.filter (Bare G v) := by
    have hSub : U.filter (Bare G v) ⊆ U \ J := fun x hx => by
      obtain ⟨hxU,hvx⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hxU,fun hxJ => hJ hvJ hxJ hvx.1.ne hvx.1⟩
    have hPart := card_sdiff_add_card_inter U J
    rw [inter_comm U J] at hPart
    change (U \ J).card + K.card = U.card at hPart
    exact (eq_of_subset_of_card_le hSub (by
      change (U \ J).card ≤ bareContacts G U v
      omega)).symm
  have hZJ : (J ∩ Z).card = 1 := by
    have hSub : Z ⊆ J ∩ Z := by
      intro x hx
      obtain ⟨hxU,hx0⟩ := mem_filter.mp hx
      refine mem_inter.mpr ⟨?_,hx⟩
      by_contra hxJ
      have hOmit : x ∈ U \ J := mem_sdiff.mpr ⟨hxU,hxJ⟩
      rw [hUmiss] at hOmit
      have hpos : 0 < bareContacts G H x := card_pos.mpr
        ⟨v,mem_filter.mpr ⟨hv,hRev (mem_filter.mp hOmit).2⟩⟩
      omega
    rw [← eq_of_subset_of_card_le hSub (card_le_card inter_subset_right),hZ]
  have hRawCap := noP_eight_mixed_six_raw_add_selected_isolates_le_of_grade
    (g := bareDegree G v) hLow (J := J) (fun x hx => by
      have hxS : x ∈ S := (mem_sdiff.mp hx).1
      have hxU : x ∉ U := fun h => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_inter.mp hxS).1,h⟩)
      have hxG : x ∈ S \ U := mem_sdiff.mpr ⟨hxS,hxU⟩
      rw [hXS,mem_singleton] at hxG
      rw [hxG]) (fun x hx hx8 => noP_eight_spoke_grade_le_nine
        hG hNo14 hH hLow hSpokes hAlpha hP hx hx8) hn ht hk
  change (∑ x ∈ J, bareDegree G x) + (J ∩ Z).card ≤ 79 + bareDegree G v at hRawCap
  obtain ⟨hGrade,_⟩ := noP_eight_mixed_grade_caps hG hNo14 hH hLow hSpokes
    hAlpha hP hCount huH hu8 hv hv8 huv.1
  have hv10 : bareDegree G v = 10 := by have := hGrade v hv; omega
  refine ⟨hv10,J,hJ,hXS,hUmiss,?_⟩
  let W := (H \ J).erase u
  let d (y : Fin 67) := 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
  let Y := X \ {v}
  let D := ∑ x ∈ S, (7 - spokes G H x)
  change D + _ + (∑ y ∈ W, d y) + 10 ≤ 2 * K.card at hBudget
  have hYS : Y ⊆ W := by
    intro y hy
    obtain ⟨hyX,hyv⟩ := mem_sdiff.mp hy
    obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hyX
    have hyJ : y ∉ J := by
      intro h
      have h' : y ∈ S \ U := mem_sdiff.mpr ⟨mem_inter.mpr ⟨h,hyH⟩,hyU⟩
      exact hyv (hXS ▸ h')
    exact mem_erase.mpr ⟨fun e => hyU (e ▸ huU),mem_sdiff.mpr ⟨hyH,hyJ⟩⟩
  have hSum := sum_le_sum_of_subset_of_nonneg hYS (f := d) (fun _ _ _ => Nat.zero_le _)
  have hShift : (∑ y ∈ Y, (2 - bareContacts G S y)) = ∑ y ∈ Y, d y := by
    apply sum_congr rfl
    intro y hy
    have hyU := (mem_sdiff.mp (mem_sdiff.mp hy).1).2
    simp [d,hyU]
  have hvD := single_le_sum (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _)
    (mem_inter.mpr ⟨hvJ,hv⟩ : v ∈ S)
  change _ ≤ D at hvD
  change 7 - spokes G H v + (∑ y ∈ Y, (2 - bareContacts G S y)) ≤ 2
  rw [hShift]
  omega

#print axioms noP_eight_one_isolate_double_terminal

open Classical in
theorem noP_eight_one_isolate_double_shortage
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hZ1 : ((H.filter fun y => spokes G H y = 8).filter
      (fun y => bareContacts G H y = 0)).card = 1)
    {v : Fin 67} (hv : v ∈ H) (hv8 : spokes G H v ≠ 8)
    (hv2 : bareContacts G (H.filter fun y => spokes G H y = 8) v = 2) :
    let U := H.filter fun y => spokes G H y = 8
    bareDegree G v = 10 ∧ 5 ≤ spokes G H v ∧ spokes G H v ≤ 6 ∧
      (7 - spokes G H v) +
        (∑ y ∈ (H \ U) \ {v},
          (2 - bareContacts G U y - (if Bare G v y then 1 else 0))) ≤ 2 := by
  let U := H.filter fun y => spokes G H y = 8
  let S := H \ U
  have hvU : v ∉ U := fun h => hv8 (mem_filter.mp h).2
  obtain ⟨hv10,J,_,hXS,hOmit,hSlack⟩ := noP_eight_one_isolate_double_terminal
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hZ1 hv hv8 hv2
  have hXS' : (J ∩ H) \ U = {v} := hXS
  have hOmit' : U \ J = U.filter (Bare G v) := hOmit
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨z,hzb,hza⟩ => h.2 ⟨z,hza,hzb⟩⟩
  have hHits (y : Fin 67) (hy : y ∈ S \ {v}) :
      bareContacts G (J ∩ H) y = bareContacts G U y + (if Bare G v y then 1 else 0) := by
    have hyH := (mem_sdiff.mp (mem_sdiff.mp hy).1).1
    have hyv : y ≠ v := fun he => (mem_sdiff.mp hy).2 (mem_singleton.mpr he)
    have hA : (J ∩ H).filter (Bare G y) =
        (U.filter (Bare G y)) ∪ (({v} : Finset (Fin 67)).filter (Bare G y)) := by
      ext x
      simp only [mem_filter,mem_union]
      constructor
      · intro ⟨hxS,hyx⟩
        by_cases hxU : x ∈ U
        · exact Or.inl ⟨hxU,hyx⟩
        · exact Or.inr ⟨hXS' ▸ mem_sdiff.mpr ⟨hxS,hxU⟩,hyx⟩
      · rintro (⟨hxU,hyx⟩ | ⟨hxv,hyx⟩)
        · obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
          have hxJ : x ∈ J := by
            by_contra hn
            have ho : x ∈ U \ J := mem_sdiff.mpr ⟨hxU,hn⟩
            rw [hOmit'] at ho
            have hvx := (mem_filter.mp ho).2
            have he := noP_bare_high_neighbor_is_sole_ordinary_high_neighbor hG hNo14
              hH hLow hSpokes hAlpha hP hxH hx8 hv (hRev hvx) y hyH hyx.1.symm
            exact hyv he
          exact ⟨mem_inter.mpr ⟨hxJ,hxH⟩,hyx⟩
        · exact ⟨(mem_sdiff.mp (hXS'.symm ▸ hxv)).1,hyx⟩
    have hDis : Disjoint (U.filter (Bare G y)) (({v} : Finset (Fin 67)).filter (Bare G y)) :=
      disjoint_left.mpr fun x hx hx' =>
        hvU ((mem_singleton.mp (mem_filter.mp hx').1) ▸ (mem_filter.mp hx).1)
    change ((J ∩ H).filter (Bare G y)).card = _ + _
    rw [hA,card_union_of_disjoint hDis]
    change bareContacts G U y + (({v} : Finset (Fin 67)).filter (Bare G y)).card = _
    by_cases h : Bare G v y
    · have hyvBare := hRev h
      simp [filter_singleton,h,hyvBare]
    · have hyvBare : ¬ Bare G y v := fun he => h (hRev he)
      simp [filter_singleton,h,hyvBare]
  have hEq : (∑ y ∈ S \ {v}, (2 - bareContacts G (J ∩ H) y)) =
      ∑ y ∈ S \ {v}, (2 - bareContacts G U y - (if Bare G v y then 1 else 0)) := by
    apply sum_congr rfl
    intro y hy
    rw [hHits y hy]
    omega
  change _ + (∑ y ∈ S \ {v}, (2 - bareContacts G (J ∩ H) y)) ≤ 2 at hSlack
  rw [hEq] at hSlack
  have hEnvelope := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP hv
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < bareContacts G (H.filter fun y => spokes G H y = 8) v)
  obtain ⟨hxU,hvx⟩ := mem_filter.mp hx
  obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
  have hSeven := (noP_eight_mixed_grade_caps hG hNo14 hH hLow hSpokes hAlpha
    hP hCount hxH hx8 hv hv8 hvx.1.symm).2
  have hUpper : spokes G H v ≤ 6 := by
    by_contra! h
    have := hSeven v hv h
    omega
  exact ⟨hv10,by omega,hUpper,hSlack⟩

#print axioms noP_eight_one_isolate_double_shortage

end Erdos151.Order67.ThirteenHighThirteen
