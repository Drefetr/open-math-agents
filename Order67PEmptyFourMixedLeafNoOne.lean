import Order67PEmptyFourMixedLeaf

/-! A bare-leaf eleven-terminal cannot select just one hub. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_four_mixed_eleven_not_one_hub
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hJ : G.IsIndepSet J) (ht : (J ∩ H).card = 5) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    (∀ x ∈ J ∩ U, bareDegree G x = 9) →
    (∀ x ∈ J ∩ X, bareDegree G x = 10 ∧ spokes G H x = 7) →
    (∀ x ∈ (H \ J).erase u, bareContacts G (J ∩ H) x = if x ∈ U then 1 else 2) →
    (J ∩ U).card ≠ 1 := by
  intro U X hU9 hXType hCut hk
  let S := J ∩ H
  have hT4 : (J ∩ X).card = 4 := by
    have hPart := card_sdiff_add_card_inter S U
    have he : S ∩ U = J ∩ U := by ext y; simp only [S,U,mem_inter,mem_filter]; tauto
    have he' : S \ U = J ∩ X := by ext y; simp [S,X,and_assoc]
    rw [he,he',hk,show S.card = 5 from ht] at hPart
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (J ∩ X).card by omega)
  have haHX := (mem_sdiff.mp (mem_inter.mp ha).2).1
  have hUI : G.IsIndepSet U :=
    (noP_four_ten_seven_row_avoids_active_highs hG hNo14 hH hLow hSpokes hAlpha hP hCount
      haHX (hXType a ha).2 (hXType a ha).1).1
  obtain ⟨z,hzEq⟩ := card_eq_one.mp hk
  have hz : z ∈ J ∩ U := hzEq.symm ▸ mem_singleton_self z
  obtain ⟨hzJ,hzU⟩ := mem_inter.mp hz
  obtain ⟨hzH,hz8⟩ := mem_filter.mp hzU
  have h9 := hU9 z hz
  have hZrow : bareContacts G H z = 1 := by
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) z
    change spokes G H z = 8 at hz8
    omega
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (H.filter (Bare G z)).card by
    change 0 < bareContacts G H z; omega)
  obtain ⟨hyH,hzy⟩ := mem_filter.mp hy
  have hyU : y ∉ U := fun hyU => hUI hzU hyU hzy.1.ne hzy.1
  have hyJ : y ∉ J := fun hyJ => hJ hzJ hyJ hzy.1.ne hzy.1
  have hyne : y ≠ u := fun he => hyU (he ▸ mem_filter.mpr ⟨hu,hu8⟩)
  have hrow := hCut y (mem_erase.mpr ⟨hyne,mem_sdiff.mpr ⟨hyH,hyJ⟩⟩)
  rw [if_neg hyU] at hrow
  have hF : S.filter (Bare G y) ⊆ ({z} : Finset (Fin 67)) := by
    intro x hx
    obtain ⟨⟨hxJ,hxH⟩,hyx⟩ := (mem_filter.mp hx).imp_left mem_inter.mp
    by_cases hxU : x ∈ U
    · exact hzEq ▸ (mem_inter.mpr ⟨hxJ,hxU⟩ : x ∈ J ∩ U)
    · have hxT : x ∈ J ∩ X := mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hxH,hxU⟩⟩
      have hxy : Bare G x y := ⟨hyx.1.symm,fun ⟨t,htx,hty⟩ => hyx.2 ⟨t,hty,htx⟩⟩
      have hAvoid := (noP_four_ten_seven_row_avoids_active_highs hG hNo14 hH hLow hSpokes hAlpha hP
        hCount hxH (hXType x hxT).2 (hXType x hxT).1).2
      exact (hAvoid y hyH hxy z hzU hzy.1.symm).elim
  have hh := card_le_card hF
  rw [card_singleton] at hh
  change bareContacts G S y ≤ 1 at hh
  change bareContacts G S y = 2 at hrow
  omega

#print axioms noP_four_mixed_eleven_not_one_hub
end Erdos151.Order67.ThirteenHighThirteen
