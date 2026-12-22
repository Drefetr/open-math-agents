import Order67PEmptyEightMixedIsolates

/-! The shortage at the extra omitted hub in a single-centre terminal. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
private theorem single_centre_crossings_le
    {G : SimpleGraph (Fin 67)} {S U : Finset (Fin 67)} {v y : Fin 67}
    (hS : S \ U = {v}) :
    bareContacts G S y ≤ bareContacts G U y + (if Bare G v y then 1 else 0) := by
  have hSub : S.filter (Bare G y) ⊆
      U.filter (Bare G y) ∪ (({v} : Finset (Fin 67)).filter (Bare G y)) := by
    intro x hx
    obtain ⟨hxS,hyx⟩ := mem_filter.mp hx
    by_cases hxU : x ∈ U
    · exact mem_union_left _ (mem_filter.mpr ⟨hxU,hyx⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hS ▸ mem_sdiff.mpr ⟨hxS,hxU⟩,hyx⟩)
  have hLe := (card_le_card hSub).trans (card_union_le _ _)
  change bareContacts G S y ≤ bareContacts G U y + (({v} : Finset (Fin 67)).filter (Bare G y)).card at hLe
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨z,hzb,hza⟩ => h.2 ⟨z,hza,hzb⟩⟩
  by_cases h : Bare G v y
  · simpa [filter_singleton,h,hRev h] using hLe
  · have h' : ¬ Bare G y v := fun he => h (hRev he)
    simpa [filter_singleton,h,h'] using hLe

open Classical in
theorem noP_eight_one_isolate_single_shortage
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hZ1 : ((H.filter fun y => spokes G H y = 8).filter
      (fun y => bareContacts G H y = 0)).card = 1)
    (hNoPair : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∈ H, spokes G H y = 8 → ¬ Bare G x y)
    {v : Fin 67} (hv : v ∈ H) (hv8 : spokes G H v ≠ 8)
    (hv1 : bareContacts G (H.filter fun y => spokes G H y = 8) v = 1) :
    let U := H.filter fun y => spokes G H y = 8
    (7 - spokes G H v) +
      (∑ y ∈ (H \ U) \ {v},
        (2 - bareContacts G U y - (if Bare G v y then 1 else 0))) ≤ 1 := by
  let U := H.filter fun y => spokes G H y = 8
  let Z := U.filter (fun y => bareContacts G H y = 0)
  have hU : U.card = 8 := hCount
  have hZ : Z.card = 1 := hZ1
  have hvU : v ∉ U := fun h => hv8 (mem_filter.mp h).2
  have hvC : bareContacts G U v = 1 := hv1
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < bareContacts G U v)
  obtain ⟨huU,hvu⟩ := mem_filter.mp hu
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨z,hzb,hza⟩ => h.2 ⟨z,hza,hzb⟩⟩
  obtain ⟨J,_,_,hvJ,huJ,_,ht,_,hBudget,_,hCases⟩ :=
    noP_eight_bare_mixed_leaf_terminal hG hNo14 hH hLow hSpokes hAlpha
      hP hCount huH hu8 hv hv8 (hRev hvu)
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
  have hPart := card_sdiff_add_card_inter U J
  rw [inter_comm U J] at hPart
  change (U \ J).card + K.card = U.card at hPart
  let W := (H \ J).erase u
  let Y := (H \ U) \ {v}
  let V := (U \ J).erase u
  let D := ∑ x ∈ S, (7 - spokes G H x)
  let d (y : Fin 67) := 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
  let e (y : Fin 67) := 2 - bareContacts G U y - (if Bare G v y then 1 else 0)
  have hvcard : V.card = 1 := by
    change ((U \ J).erase u).card = 1
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huU,huJ⟩)]
    omega
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < V.card)
  obtain ⟨hzu,hzO⟩ := mem_erase.mp hz
  obtain ⟨hzU,hzJ⟩ := mem_sdiff.mp hzO
  obtain ⟨hzH,hz8⟩ := mem_filter.mp hzU
  have hzW : z ∈ W := mem_erase.mpr ⟨hzu,mem_sdiff.mpr ⟨hzH,hzJ⟩⟩
  have hUnique : U.filter (Bare G v) = {u} := by
    have hSub : ({u} : Finset (Fin 67)) ⊆ U.filter (Bare G v) :=
      singleton_subset_iff.mpr (mem_filter.mpr ⟨huU,hvu⟩)
    exact (eq_of_subset_of_card_le hSub (by rw [card_singleton]; exact hvC.le)).symm
  have hzBare : ¬ Bare G v z := fun h => hzu
    (mem_singleton.mp (hUnique ▸ mem_filter.mpr ⟨hzU,h⟩))
  have hzZero : bareContacts G U z = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun x hx =>
      hNoPair z hzH hz8 x (mem_filter.mp (mem_filter.mp hx).1).1
        (mem_filter.mp (mem_filter.mp hx).1).2 (mem_filter.mp hx).2
  have hzD : d z = 1 := by
    have hLe := single_centre_crossings_le (G := G) (y := z) hXS
    simp only [if_neg hzBare,hzZero,add_zero] at hLe
    simp only [d,if_pos hzU]
    omega
  have hY : Y ⊆ W := by
    intro y hy
    obtain ⟨hyX,hyv⟩ := mem_sdiff.mp hy
    obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hyX
    have hyJ : y ∉ J := by
      intro he
      have hm : y ∈ S \ U := mem_sdiff.mpr ⟨mem_inter.mpr ⟨he,hyH⟩,hyU⟩
      exact hyv (hXS ▸ hm)
    exact mem_erase.mpr ⟨fun he => hyU (he ▸ huU),mem_sdiff.mpr ⟨hyH,hyJ⟩⟩
  have hzY : z ∉ Y := fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 hzU
  have hSum := sum_le_sum_of_subset_of_nonneg (insert_subset_iff.mpr ⟨hzW,hY⟩)
    (f := d) (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert hzY,hzD] at hSum
  have hE : (∑ y ∈ Y, e y) ≤ ∑ y ∈ Y, d y := by
    apply sum_le_sum
    intro y hy
    have hyU := (mem_sdiff.mp (mem_sdiff.mp hy).1).2
    have hLe := single_centre_crossings_le (G := G) (y := y) hXS
    simp only [e,d,if_neg hyU,Nat.sub_zero]
    omega
  have hvD := single_le_sum (f := fun x => 7 - spokes G H x)
    (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hvJ,hv⟩ : v ∈ S)
  change 7 - spokes G H v ≤ D at hvD
  change D + _ + (∑ y ∈ W, d y) + 10 ≤ 2 * K.card at hBudget
  change 7 - spokes G H v + (∑ y ∈ Y, e y) ≤ 1
  omega

#print axioms noP_eight_one_isolate_single_shortage

end Erdos151.Order67.ThirteenHighThirteen
