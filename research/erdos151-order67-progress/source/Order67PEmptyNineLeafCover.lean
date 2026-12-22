import Order67PEmptyNineMaximum

/-! Matching selected centres to omitted eight-spoke leaves. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem selected_centres_leaf_cover {G : SimpleGraph (Fin 67)}
    {I H U : Finset (Fin 67)} (hI : G.IsIndepSet I) (hUH : U ⊆ H)
    (hLeaf : ∀ x ∈ H \ U, ∃ u ∈ U, Bare G u x)
    (hUnique : ∀ u ∈ U, ∀ x ∈ H, Bare G u x → ∀ y ∈ H, G.Adj u y → y = x) :
    (I ∩ H).card ≤ U.card ∧
      ((I ∩ H).card = U.card →
        (∀ u ∈ U \ I, ∃ x ∈ (I ∩ H) \ U, Bare G u x) ∧
        (∀ x ∈ (I ∩ H) \ U, ∃! u, u ∈ U ∧ Bare G u x)) := by
  let S := I ∩ H
  let X := S \ U
  have hFind (x : Fin 67) (hx : x ∈ X) : ∃ u, u ∈ U \ I ∧ Bare G u x := by
    obtain ⟨hxS,hxU⟩ := mem_sdiff.mp hx
    obtain ⟨hxI,hxH⟩ := mem_inter.mp hxS
    obtain ⟨u,hu,hux⟩ := hLeaf x (mem_sdiff.mpr ⟨hxH,hxU⟩)
    exact ⟨u,mem_sdiff.mpr ⟨hu,fun huI => hI huI hxI hux.1.ne hux.1⟩,hux⟩
  let f (x : Fin 67) : Fin 67 := if hx : x ∈ X then (hFind x hx).choose else x
  have hf (x : Fin 67) (hx : x ∈ X) : f x ∈ U \ I ∧ Bare G (f x) x := by
    simpa only [f,dif_pos hx] using (hFind x hx).choose_spec
  have hInj : Set.InjOn f X := by
    intro x hx y hy he
    have hfx := hf x hx
    have hfy := hf y hy
    rw [← he] at hfy
    exact (hUnique (f x) (mem_sdiff.mp hfx.1).1 x
      (mem_inter.mp (mem_sdiff.mp hx).1).2 hfx.2
      y (mem_inter.mp (mem_sdiff.mp hy).1).2 hfy.2.1).symm
  have hSub : X.image f ⊆ U \ I := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact (hf x hx).1
  have hCard : (X.image f).card = X.card := card_image_iff.mpr hInj
  have hSX : S ∩ U = U ∩ I := by
    ext u
    simp only [S,mem_inter]
    exact ⟨fun ⟨⟨huI,_⟩,huU⟩ => ⟨huU,huI⟩,
      fun ⟨huU,huI⟩ => ⟨⟨huI,hUH huU⟩,huU⟩⟩
  have hPartS := card_sdiff_add_card_inter S U
  have hPartU := card_sdiff_add_card_inter U I
  rw [hSX] at hPartS
  change X.card + (U ∩ I).card = S.card at hPartS
  have hLe := card_le_card hSub
  change S.card ≤ U.card ∧ _
  refine ⟨by omega, ?_⟩
  intro hEq
  change S.card = U.card at hEq
  have hIm : X.image f = U \ I := eq_of_subset_of_card_le hSub (by omega)
  constructor
  · intro u hu
    rw [← hIm] at hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact ⟨x,hx,(hf x hx).2⟩
  · intro x hx
    have hfx := hf x hx
    refine ⟨f x,⟨(mem_sdiff.mp hfx.1).1,hfx.2⟩,?_⟩
    intro u hu
    have hxS := mem_inter.mp (mem_sdiff.mp hx).1
    have huNot : u ∉ I := fun huI => hI huI hxS.1 hu.2.1.ne hu.2.1
    have huIm : u ∈ X.image f := by rw [hIm]; exact mem_sdiff.mpr ⟨hu.1,huNot⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp huIm
    have hyS := mem_inter.mp (mem_sdiff.mp hy).1
    have he := hUnique (f y) hu.1 x hxS.2 hu.2 y hyS.2 (hf y hy).2.1
    rw [he]

#print axioms selected_centres_leaf_cover

open Classical in
theorem noP_nine_terminal_excludes_unique_leaf
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u x : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 9)
    (hUI : G.IsIndepSet (H.filter (fun y => spokes G H y = 8) : Finset _))
    (hu : u ∈ H) (hu8 : spokes G H u = 8) (hx : x ∈ H) (hx8 : spokes G H x ≠ 8)
    (hux : Bare G u x)
    (hSingle : ∀ y ∈ H, spokes G H y = 8 → Bare G y x → y = u) : False := by
  let U := H.filter fun y => spokes G H y = 8
  have hU9 : U.card = 9 := hCount
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hxU : x ∉ U := fun h => hx8 (mem_filter.mp h).2
  obtain ⟨J,_,_,hxJ,huJ,_,ht,hk,_,hSlack⟩ :=
    noP_nine_mixed_terminal_twelve hG hNo14 hH hLow hSpokes hAlpha hP
      hCount hu hu8 hx hx8 hux.1
  let R := (U \ J).erase u
  let Y := (H \ J).erase u
  let d (y : Fin 67) := 2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0)
  have hk' : (J ∩ U).card = 6 := hk
  have hR : R.card = 2 := by
    have hc := card_sdiff_add_card_inter U J
    rw [inter_comm U J,hk'] at hc
    rw [show R = _ from rfl,card_erase_of_mem (mem_sdiff.mpr ⟨huU,huJ⟩)]
    omega
  have hSub : R ⊆ Y := by
    intro y hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    obtain ⟨hyU,hyJ⟩ := mem_sdiff.mp hy
    exact mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨(mem_filter.mp hyU).1,hyJ⟩⟩
  have hPartition : (J ∩ H) \ U = {x} := by
    have hInt : (J ∩ H) ∩ U = J ∩ U := by
      ext y
      simp only [U,mem_inter,mem_filter]
      tauto
    have hc := card_sdiff_add_card_inter (J ∩ H) U
    rw [hInt,ht,hk'] at hc
    exact (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxJ,hx⟩,hxU⟩))
      (by rw [card_singleton]; omega)).symm
  have hD (y : Fin 67) (hy : y ∈ R) : d y = 1 := by
    obtain ⟨hyNe,hy⟩ := mem_erase.mp hy
    obtain ⟨hyU,_⟩ := mem_sdiff.mp hy
    have hZero : bareContacts G (J ∩ H) y = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hzS,hyz⟩ := mem_filter.mp hz
      have hzU : z ∉ U := fun hzU => hUI hyU hzU hyz.1.ne hyz.1
      have hzX := mem_sdiff.mpr ⟨hzS,hzU⟩
      rw [hPartition,mem_singleton] at hzX
      exact hyNe (hSingle y (mem_filter.mp hyU).1 (mem_filter.mp hyU).2 (hzX ▸ hyz))
    simp [d,hZero,hyU]
  have hSum : (∑ y ∈ R, d y) = 2 := by
    rw [sum_congr rfl hD, sum_const, smul_eq_mul, mul_one,hR]
  have hLe := sum_le_sum_of_subset_of_nonneg hSub (f := d) (fun _ _ _ => Nat.zero_le _)
  change _ + _ + (∑ y ∈ Y, d y) ≤ 1 at hSlack
  omega

#print axioms noP_nine_terminal_excludes_unique_leaf

open Classical in
theorem noP_nine_impossible_of_leaves
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 9)
    (hLeaf : ∀ x ∈ H, spokes G H x ≠ 8 →
      ∃ u ∈ H, spokes G H u = 8 ∧ Bare G u x) : False := by
  let U := H.filter fun y => spokes G H y = 8
  have hU9 : U.card = 9 := hCount
  have hUH : U ⊆ H := filter_subset _ _
  obtain ⟨I,hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI := hMax.isIndepSet
  have hI13 := hMax.card_eq.trans hAlpha
  let X := (I ∩ H) \ U
  have hUnique (u : Fin 67) (hu : u ∈ U) (x : Fin 67) (hx : x ∈ H) (hux : Bare G u x) :
      ∀ y ∈ H, G.Adj u y → y = x :=
    noP_bare_high_neighbor_is_sole_ordinary_high_neighbor hG hNo14 hH hLow
      hSpokes hAlpha hP (mem_filter.mp hu).1 (mem_filter.mp hu).2 hx hux
  obtain ⟨hWidth,hCover⟩ := selected_centres_leaf_cover hI hUH (fun x hx => by
    obtain ⟨hxH,hxU⟩ := mem_sdiff.mp hx
    obtain ⟨u,hu,hu8,hux⟩ := hLeaf x hxH (fun h => hxU (mem_filter.mpr ⟨hxH,h⟩))
    exact ⟨u,mem_filter.mpr ⟨hu,hu8⟩,hux⟩) hUnique
  by_cases hSmall : (I ∩ H).card ≤ 8
  · exact noP_nine_maximum_width_le_eight_false hG hNo14 hH hLow hSpokes
      hAlpha hP hCount hI hI13 hSmall
  have hEq : (I ∩ H).card = U.card := by omega
  obtain ⟨hAll,hOne⟩ := hCover hEq
  have hUI : G.IsIndepSet U := by
    intro u hu v hv hne huv
    have hIn (a b : Fin 67) (ha : a ∈ U) (hb : b ∈ U) (hab : G.Adj a b) : a ∈ I := by
      by_contra haI
      obtain ⟨x,hx,hax⟩ := hAll a (mem_sdiff.mpr ⟨ha,haI⟩)
      have he := hUnique a ha x (mem_inter.mp (mem_sdiff.mp hx).1).2 hax b (hUH hb) hab
      exact (mem_sdiff.mp hx).2 (he ▸ hb)
    exact hI (hIn u v hu hv huv) (hIn v u hv hu huv.symm) hne huv
  by_cases hX : X.Nonempty
  · obtain ⟨x,hx⟩ := hX
    obtain ⟨u,⟨hu,hux⟩,hSingle⟩ := hOne x hx
    obtain ⟨huH,hu8⟩ := mem_filter.mp hu
    obtain ⟨hxS,hxU⟩ := mem_sdiff.mp hx
    have hxH := (mem_inter.mp hxS).2
    exact noP_nine_terminal_excludes_unique_leaf hG hNo14 hH hLow hSpokes
      hAlpha hP hCount hUI huH hu8 hxH (fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)) hux
      (fun y hy hy8 hyx => hSingle y ⟨mem_filter.mpr ⟨hy,hy8⟩,hyx⟩)
  · have hAll8 (x : Fin 67) (hx : x ∈ I ∩ H) : spokes G H x = 8 := by
      by_contra h
      exact hX ⟨x,mem_sdiff.mpr ⟨hx,fun hxU => h (mem_filter.mp hxU).2⟩⟩
    obtain ⟨hGrade,hNear⟩ := noP_grade_caps_of_nine_eight_spoke_highs
      hG hNo14 hH hLow hSpokes hAlpha hP hCount.ge
    exact noP_exclude_nine_selected_hubs_of_grade_caps_and_low_purity
      hG hNo14 hH hLow hSpokes hAlpha hP hGrade hNear hI hI13 hAll8
      (hEq.trans hU9) hCount (noP_eight_spoke_low_purity hG hNo14 hH hLow hSpokes hAlpha hP)

#print axioms noP_nine_impossible_of_leaves

end Erdos151.Order67.ThirteenHighThirteen
