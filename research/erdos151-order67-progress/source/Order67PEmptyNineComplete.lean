import Order67PEmptyNineLeaves
import Order67PEmptyNineLeafCover

/-! Closing the repeat-at-a-leaf argument at nine eight-spoke highs. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
private theorem repeat_at_nine_leaf
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 9)
    {q i u : Fin 67} (hq : q ∈ H) (hq8 : spokes G H q ≠ 8)
    (hNone : ∀ x ∈ H, spokes G H x = 8 → ¬ Bare G q x)
    (hi : i ∈ H) (hi8 : spokes G H i ≠ 8) (hqi : q ≠ i)
    (hu : u ∈ H) (hu8 : spokes G H u = 8) (hui : Bare G i u) :
    Bare G q i ∧ spokes G H i = 7 ∧
      ∃ J : Finset (Fin 67), J ∩ (H \ H.filter (fun y => spokes G H y = 8)) = {i} ∧
        ∀ y ∈ H, spokes G H y ≠ 8 → y ≠ i → y ≠ q →
          2 ≤ bareContacts G (J ∩ H) y := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  obtain ⟨J,_,_,hiJ,_,_,ht,hk,_,hSlack⟩ :=
    noP_nine_mixed_terminal_twelve hG hNo14 hH hLow hSpokes hAlpha
      hP hCount hu hu8 hi hi8 hui.1.symm
  let S := J ∩ H
  let W := (H \ J).erase u
  let D := ∑ x ∈ S, (7 - spokes G H x)
  let d (x : Fin 67) := 2 - bareContacts G S x - (if x ∈ U then 1 else 0)
  change D + _ + (∑ x ∈ W, d x) ≤ 1 at hSlack
  have hSX : S \ U = {i} := by
    have hEq : S ∩ U = J ∩ U := by
      ext y
      simp only [S,U,mem_filter,mem_inter]
      tauto
    have hp := card_sdiff_add_card_inter S U
    rw [hEq] at hp
    change (S \ U).card + (J ∩ U).card = (J ∩ H).card at hp
    have hk' : (J ∩ U).card = 6 := hk
    have hiS : i ∈ S := mem_inter.mpr ⟨hiJ,hi⟩
    have hiU : i ∉ U := fun h => hi8 (mem_filter.mp h).2
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hiS,hiU⟩))
      (by rw [card_singleton]; omega)).symm
  have hOmit (y : Fin 67) (hy : y ∈ H) (hy8 : spokes G H y ≠ 8) (hyi : y ≠ i) :
      y ∈ W := by
    have hyU : y ∉ U := fun h => hy8 (mem_filter.mp h).2
    have hyJ : y ∉ J := by
      intro h
      have hs : y ∈ S \ U := mem_sdiff.mpr ⟨mem_inter.mpr ⟨h,hy⟩,hyU⟩
      exact hyi (mem_singleton.mp (hSX ▸ hs))
    exact mem_erase.mpr ⟨fun e => hyU (e ▸ mem_filter.mpr ⟨hu,hu8⟩),
      mem_sdiff.mpr ⟨hy,hyJ⟩⟩
  have hqW := hOmit q hq hq8 hqi
  have hqSub : S.filter (Bare G q) ⊆ {i} := by
    intro x hx
    obtain ⟨hxS,hqx⟩ := mem_filter.mp hx
    have hxU : x ∉ U := fun h => hNone x (mem_filter.mp h).1 (mem_filter.mp h).2 hqx
    exact hSX ▸ mem_sdiff.mpr ⟨hxS,hxU⟩
  have hqLe := card_le_card hqSub
  rw [card_singleton] at hqLe
  change bareContacts G S q ≤ 1 at hqLe
  have hqOne := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hqW
  have hqD : d q = 1 := by
    have hqU : q ∉ U := fun h => hq8 (mem_filter.mp h).2
    have hLowD : 1 ≤ d q := by
      simp only [d,if_neg hqU,Nat.sub_zero]
      omega
    omega
  have hqiBare : Bare G q i := by
    have hqU : q ∉ U := fun h => hq8 (mem_filter.mp h).2
    have hqD' := hqD
    simp only [d,if_neg hqU,Nat.sub_zero] at hqD'
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < bareContacts G S q)
    have hxi := mem_singleton.mp (hqSub hx)
    exact hxi ▸ (mem_filter.mp hx).2
  have hiD := single_le_sum (f := fun x => 7 - spokes G H x)
    (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hiJ,hi⟩ : i ∈ S)
  change 7 - spokes G H i ≤ D at hiD
  have hi7 : spokes G H i = 7 := by have := hSpokes i hi; omega
  refine ⟨hqiBare,hi7,J,?_,?_⟩
  · have hEq : J ∩ X = S \ U := by
      ext y
      simp only [S,X,mem_inter,mem_sdiff]
      tauto
    exact hEq.trans hSX
  · intro y hy hy8 hyi hyq
    have hyU : y ∉ U := fun h => hy8 (mem_filter.mp h).2
    have hBoth := add_le_sum (s := W) (f := d)
      (fun _ _ => Nat.zero_le _) (hOmit y hy hy8 hyi) hqW hyq
    rw [hqD] at hBoth
    have hd : d y = 2 - bareContacts G S y := by simp [d,hyU]
    rw [hd] at hBoth
    change 2 ≤ bareContacts G S y
    omega

open Classical in
theorem noP_nine_every_centre_has_leaf
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 9) :
    ∀ q ∈ H, spokes G H q ≠ 8 →
      ∃ w ∈ H, spokes G H w = 8 ∧ Bare G w q := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  intro q hq hq8
  by_contra! hNo
  have symBare {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm, fun ⟨z,hzy,hzx⟩ => h.2 ⟨z,hzx,hzy⟩⟩
  have hNone (x : Fin 67) (hx : x ∈ H) (hx8 : spokes G H x = 8) : ¬ Bare G q x :=
    fun h => hNo x hx hx8 (symBare h)
  obtain ⟨u,hu,hu8,v,hv,hv8,huv⟩ := noP_nine_exists_mixed_edge
    hG hNo14 hH hLow hSpokes hAlpha hP hCount
  obtain ⟨J,_,_,_,_,_,_,_,_,T,hT,hT2,hLeaf⟩ :=
    noP_nine_mixed_twelve_has_two_X_leaves hG hNo14 hH hLow hSpokes hAlpha
      hP hCount hu hu8 hv hv8 huv
  obtain ⟨i,hiT,j,hjT,hij⟩ := one_lt_card.mp (show 1 < T.card by omega)
  obtain ⟨a,ha,hia⟩ := hLeaf i hiT
  obtain ⟨b,hb,hjb⟩ := hLeaf j hjT
  obtain ⟨haH,ha8⟩ := mem_filter.mp (mem_inter.mp ha).2
  obtain ⟨hbH,hb8⟩ := mem_filter.mp (mem_inter.mp hb).2
  obtain ⟨hiH,hiU⟩ := mem_sdiff.mp (mem_sdiff.mp (hT hiT)).1
  obtain ⟨hjH,hjU⟩ := mem_sdiff.mp (mem_sdiff.mp (hT hjT)).1
  have hi8 : spokes G H i ≠ 8 := fun h => hiU (mem_filter.mpr ⟨hiH,h⟩)
  have hj8 : spokes G H j ≠ 8 := fun h => hjU (mem_filter.mpr ⟨hjH,h⟩)
  have hqi : q ≠ i := fun h => hNone a haH ha8 (h ▸ hia)
  have hqj : q ≠ j := fun h => hNone b hbH hb8 (h ▸ hjb)
  obtain ⟨_,_,K,hK,hSat⟩ := repeat_at_nine_leaf hG hNo14 hH hLow hSpokes hAlpha
    hP hCount hq hq8 hNone hiH hi8 hqi haH ha8 hia
  obtain ⟨hqjBare,hj7,_,_,_⟩ := repeat_at_nine_leaf hG hNo14 hH hLow hSpokes hAlpha
    hP hCount hq hq8 hNone hjH hj8 hqj hbH hb8 hjb
  have hj10 := (noP_grade_caps_of_nine_eight_spoke_highs hG hNo14 hH hLow
    hSpokes hAlpha hP hCount.ge).2 j hjH (by omega)
  have hjNot10 := noP_nine_seven_spoke_grade_ne_ten hG hNo14 hH hLow hSpokes
    hAlpha hP hCount hjH hj7
  have hCut := bareContacts_H_eq_degree_sub_spokes (G := G) (H := H) j
  have hjCap : (H.filter (Bare G j)).card ≤ 2 := by
    change bareContacts G H j ≤ 2
    omega
  have hPair : ({q,b} : Finset (Fin 67)) ⊆ H.filter (Bare G j) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨hq,symBare hqjBare⟩
    · obtain rfl := mem_singleton.mp hx
      exact mem_filter.mpr ⟨hbH,hjb⟩
  have hqb : q ≠ b := fun h => hq8 (h ▸ hb8)
  have hRow := eq_of_subset_of_card_le hPair (by rw [card_pair hqb]; exact hjCap)
  have hK' : K ∩ X = {i} := hK
  have hqK : q ∉ K := by
    intro h
    have hqX : q ∈ X := mem_sdiff.mpr ⟨hq,fun e => hq8 (mem_filter.mp e).2⟩
    exact hqi (mem_singleton.mp (hK' ▸ mem_inter.mpr ⟨h,hqX⟩))
  have hSub : (K ∩ H).filter (Bare G j) ⊆ {b} := by
    intro x hx
    obtain ⟨hxK,hxH⟩ := mem_inter.mp (mem_filter.mp hx).1
    have h := mem_filter.mpr ⟨hxH,(mem_filter.mp hx).2⟩
    rw [← hRow] at h
    exact (mem_insert.mp h).resolve_left (fun e => hqK (e ▸ hxK))
  have hLe := card_le_card hSub
  rw [card_singleton] at hLe
  have hTwo := hSat j hjH hj8 hij.symm hqj.symm
  change bareContacts G (K ∩ H) j ≤ 1 at hLe
  omega

open Classical in
theorem noP_nine_eight_spoke_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 9) : False :=
  noP_nine_impossible_of_leaves hG hNo14 hH hLow hSpokes hAlpha hP hCount
    (noP_nine_every_centre_has_leaf hG hNo14 hH hLow hSpokes hAlpha hP hCount)

#print axioms noP_nine_every_centre_has_leaf
#print axioms noP_nine_eight_spoke_impossible

open Classical in
theorem noP_eight_spoke_count_four_through_eight
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅) :
    let U := H.filter fun y => spokes G H y = 8
    4 ≤ U.card ∧ U.card ≤ 8 := by
  obtain ⟨hLower,hUpper⟩ := noP_eight_spoke_count_range
    hG hNo14 hH hLow hSpokes hAlpha hP
  refine ⟨hLower,?_⟩
  by_contra! h
  exact noP_nine_eight_spoke_impossible hG hNo14 hH hLow hSpokes hAlpha hP (by omega)

#print axioms noP_eight_spoke_count_four_through_eight

end Erdos151.Order67.ThirteenHighThirteen
