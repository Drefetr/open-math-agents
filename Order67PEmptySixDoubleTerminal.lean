import Order67PEmptySixMixedLeafProfiles

/-! A double-leaf center forces a saturated four-hub terminal with two inactive companions. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_double_leaf_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {u p : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hp : p ∈ H) (hp8 : spokes G H p ≠ 8) (hup : Bare G u p) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let L := U.filter (Bare G p)
    let D := X.filter fun x => bareContacts G U x = 0
    L.card = 2 →
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ p ∈ J ∩ X ∧ u ∉ J ∧
      U \ J = L ∧ (J ∩ D).card = 2 ∧ J ∩ X = insert p (J ∩ D) ∧
      bareContacts G (J \ H) u = 5 ∧ bareRemainingExcess G H J u = 0 ∧
      (∀ x ∈ J ∩ X, bareDegree G x = 9 ∧ spokes G H x = 7) ∧
      (∀ x ∈ X, x ∉ J → 2 ≤ bareContacts G (J ∩ H) x) := by
  intro U X L D hL2
  have hpX : p ∈ X := mem_sdiff.mpr ⟨hp,fun h => hp8 (mem_filter.mp h).2⟩
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  obtain ⟨J,hJ,hLocal,hpJ,huJ,hn,ht,hr,hk,hBudget⟩ :=
    noP_six_bare_high_edge_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hp hup
  have hLsub : L ⊆ U \ J := by
    intro x hx
    obtain ⟨hxU,hpx⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hxU,fun hxJ => hJ hpJ hxJ hpx.1.ne hpx.1⟩
  have hLle := card_le_card hLsub
  have hUcut := card_sdiff_add_card_inter U J
  rw [inter_comm U J,show U.card = 6 from hCount] at hUcut
  change (J ∩ U).card = 4 ∨ (J ∩ U).card = 5 at hk
  have hk4 : (J ∩ U).card = 4 := by omega
  have hO : U \ J = L := (eq_of_subset_of_card_le hLsub (by omega)).symm
  have hpS : p ∈ J ∩ H := mem_inter.mpr ⟨hpJ,hp⟩
  obtain ⟨_,hRem,hGrade,hQuota⟩ :=
    noP_six_bare_mixed_four_profile hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hu8 hJ hLocal huJ hpS hup hn ht hr hk4 hBudget
  have hMate (x : Fin 67) (hx : x ∈ J ∩ X) (hxp : x ≠ p) : bareContacts G U x = 0 := by
    by_contra hn
    have hPos : 0 < bareContacts G U x := by omega
    obtain ⟨y,hy⟩ := card_pos.mp hPos
    obtain ⟨hyU,hxy⟩ := mem_filter.mp hy
    obtain ⟨hyH,hy8⟩ := mem_filter.mp hyU
    have hyJ : y ∉ J := fun he => hJ (mem_inter.mp hx).1 he hxy.1.ne hxy.1
    have hyL : y ∈ L := hO ▸ mem_sdiff.mpr ⟨hyU,hyJ⟩
    have hpy := (mem_filter.mp hyL).2
    have hyp : Bare G y p := ⟨hpy.1.symm,fun ⟨z,hyz,hpz⟩ => hpy.2 ⟨z,hpz,hyz⟩⟩
    exact hxp (noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
      hyH hy8 hp hyp x (mem_sdiff.mp (mem_inter.mp hx).2).1 hxy.1.symm)
  have hpD : p ∉ D := by
    intro h
    have h0 := (mem_filter.mp h).2
    change L.card = 0 at h0
    omega
  have hComp : J ∩ X = insert p (J ∩ D) := by
    ext x
    constructor
    · intro hx
      by_cases he : x = p
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp hx).1,
          mem_filter.mpr ⟨(mem_inter.mp hx).2,hMate x hx he⟩⟩)
    · intro hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_inter.mpr ⟨hpJ,hpX⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).1⟩
  have hComp2 : (J ∩ D).card = 2 := by
    have hPart := card_sdiff_add_card_inter (J ∩ H) U
    have hEq : J ∩ H ∩ U = J ∩ U := by
      ext x
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_filter.mp h.2).1⟩,h.2⟩⟩
    have hDiff : (J ∩ H) \ U = J ∩ X := by ext x; simp [X,and_assoc]
    rw [hEq,hDiff,hk4,ht,hComp,card_insert_of_notMem (fun h => hpD (mem_inter.mp h).2)] at hPart
    omega
  refine ⟨J,hJ,mem_inter.mpr ⟨hpJ,hpX⟩,huJ,hO,hComp2,hComp,hr,hRem,?_,?_⟩
  · intro x hx
    obtain ⟨hxJ,hxH,hxU⟩ := (mem_inter.mp hx).imp_right mem_sdiff.mp
    obtain ⟨h9,h78⟩ := hGrade x (mem_inter.mpr ⟨hxJ,hxH⟩)
    exact ⟨h9,h78.resolve_right (fun he => hxU (mem_filter.mpr ⟨hxH,he⟩))⟩
  · intro x hx hxJ
    obtain ⟨hxH,hxU⟩ := mem_sdiff.mp hx
    have hxu : x ≠ u := fun h => hxU (h ▸ huU)
    have hh := hQuota x (mem_erase.mpr ⟨hxu,mem_sdiff.mpr ⟨hxH,hxJ⟩⟩)
    change (if x ∈ U then 1 else 2) ≤ bareContacts G (J ∩ H) x at hh
    simpa [hxU] using hh

#print axioms noP_six_double_leaf_terminal
end Erdos151.Order67.ThirteenHighThirteen
