import Order67PEmptyFourActiveElevenTwoDistinct
import Order67PEmptyFourLeafParents
import Order67PEmptySevenMixedPair

/-! A grade-eleven mixed parent has exactly one eight-spoke leaf. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_four_active_eleven_one_leaf
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H) (huv : Bare G u v)
    (hv11 : bareDegree G v = 11) :
    let U := H.filter fun y => spokes G H y = 8
    bareContacts G U v = 1 := by
  intro U
  let X := H \ U
  obtain ⟨hv5,hAll9,J,hJ,hLoc,hvJ,huJ,hn,ht,hr,hk,hOthers,hCut,hOff⟩ :=
    noP_four_active_eleven_leaf_profile hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv huv hv11
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hV8 : spokes G H v ≠ 8 := by
    intro h
    have hh := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hv h
    omega
  have hvX : v ∈ X := mem_sdiff.mpr ⟨hv,fun h => hV8 (mem_filter.mp h).2⟩
  have hvT : v ∈ J ∩ X := mem_inter.mpr ⟨hvJ,hvX⟩
  have huv' : Bare G v u := ⟨huv.1.symm,fun ⟨z,hzv,hzu⟩ => huv.2 ⟨z,hzu,hzv⟩⟩
  have hp : 0 < bareContacts G U v := card_pos.mpr ⟨u,mem_filter.mpr ⟨huU,huv'⟩⟩
  have hcap : bareContacts G U v ≤ 2 := by
    have hh : U.filter (Bare G v) ⊆ U \ J := fun x hx => by
      obtain ⟨hxU,hvx⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hxU,fun h => hJ hvJ h hvx.1.ne hvx.1⟩
    have hC := card_le_card hh
    have hPart := card_sdiff_add_card_inter U J
    rw [inter_comm U J,show U.card = 4 from hCount,show (J ∩ U).card = 2 from hk] at hPart
    change bareContacts G U v ≤ (U \ J).card at hC
    omega
  by_contra hNot
  have hTwo : bareContacts G U v = 2 := by omega
  obtain ⟨l₁,l₂,hl,heL⟩ := card_eq_two.mp hk
  have hl₁T : l₁ ∈ J ∩ U := heL.symm ▸ mem_insert_self _ _
  have hl₂T : l₂ ∈ J ∩ U := heL.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hX3 : (J ∩ X).card = 3 := by
    have hPart := card_sdiff_add_card_inter (J ∩ H) U
    have he : (J ∩ H) ∩ U = J ∩ U := by ext x; simp only [U,mem_inter,mem_filter]; tauto
    have he' : (J ∩ H) \ U = J ∩ X := by ext x; simp [X,and_assoc]
    rw [he,he',hk,ht] at hPart
    omega
  obtain ⟨a,b,hab,heAB⟩ := card_eq_two.mp (show ((J ∩ X).erase v).card = 2 by
    rw [card_erase_of_mem hvT,hX3])
  have ha : a ∈ (J ∩ X).erase v := heAB.symm ▸ mem_insert_self _ _
  have hb : b ∈ (J ∩ X).erase v := heAB.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have heX : J ∩ X = {v,a,b} := by rw [←insert_erase hvT,heAB]
  obtain ⟨f,hf⟩ := (noP_four_grade_nine_hub_parents hG hNo14 hH hLow hSpokes hAlpha hP hCount).2
  have hQ (l : Fin 67) (hl : l ∈ J ∩ U) : f l ∈ X \ J ∧ Bare G l (f l) := by
    obtain ⟨hlJ,hlU⟩ := mem_inter.mp hl
    obtain ⟨hqX,hlq,_⟩ := hf l hlU (hAll9 l hlU)
    exact ⟨mem_sdiff.mpr ⟨hqX,fun hqJ => hJ hlJ hqJ hlq.1.ne hlq.1⟩,hlq⟩
  obtain ⟨hq₁,hlq₁⟩ := hQ l₁ hl₁T
  obtain ⟨hq₂,hlq₂⟩ := hQ l₂ hl₂T
  by_cases he : f l₁ = f l₂
  · apply noP_four_active_eleven_two_leaves_no_shared_parent hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hu hu8 hJ ht hk hvT hq₁ (mem_of_mem_erase ha) (ne_of_mem_erase ha).symm
      hv11 hv5 hTwo (hOthers a ha).1 (hOthers a ha).2 _ hCut
    intro l hlT
    rw [heL] at hlT
    simp only [mem_insert,mem_singleton] at hlT
    rcases hlT with rfl | rfl
    · exact hlq₁
    · exact he.symm ▸ hlq₂
  · exact noP_four_active_eleven_two_leaves_no_distinct_parents hG hNo14 hH hLow hSpokes hAlpha hP
      hCount hu hu8 hJ heL hl heX (ne_of_mem_erase ha).symm hab hq₁ hq₂ he hlq₁ hlq₂
      hv11 hv5 hTwo (hOthers a ha).1 (hOthers a ha).2 (hOthers b hb).1 (hOthers b hb).2 hCut

#print axioms noP_four_active_eleven_one_leaf
end Erdos151.Order67.ThirteenHighThirteen
