import Order67ThirteenHighTwelveNoPTenMixedCenterLowFullMatchingRound4
import Order67ThirteenHighTwelveNoPTenMixedMatchingSuccessorRound4
import Order67ThirteenHighTwelveNoPTenMixedSixShapeRound4
import Order67ThirteenHighTwelveNoPTenMixedOneCenterRound4
/-! The mixed ten-eight-spoke case forces four distinct discarded lows among three. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_ten_mixed_impossible_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10) : False := by
  let U := H.filter (fun x => spokes G H x = 8)
  let X := H \ U
  let F := fun p => U.filter (Bare G p)
  let L := X.biUnion F
  let M := U \ L
  have hMatch := rank_twelve_no_p_ten_mixed_four_matching_round4 ctx hH hAlpha hP h10
  have hM4 : M.card = 4 := hMatch.1
  obtain ⟨u,huM⟩ := card_pos.mp (by omega : 0 < M.card)
  obtain ⟨v,hvM,huv,J,hJ,hJ12,hvJ,hJ7,hRet,hJ6,hNoEx⟩ :=
    rank_twelve_no_p_ten_mixed_matching_successor_round4 ctx hH hAlpha hP h10 u huM
  have huU := (mem_sdiff.mp huM).1
  have huH := (mem_filter.mp huU).1
  have hu8 := (mem_filter.mp huU).2
  have hvH := (mem_filter.mp (mem_sdiff.mp hvM).1).1
  have hTerm := rank_twelve_no_p_ten_mixed_any_mate_terminal_round4 ctx hH hAlpha hP h10
    huH hu8 hvH hvJ huv hJ hJ12 hJ7 hRet
  have huJ : u ∉ J := hTerm.1
  have hCap := hTerm.2.2.2.2.2
  have hShape := rank_twelve_no_p_ten_mixed_six_shape_round4 ctx hH hAlpha hP h10 hJ hCap hJ6
  have hJL4 : (J ∩ L).card = 4 := hShape.1
  have hJM2 : (J ∩ M).card = 2 := hShape.2
  obtain ⟨p,hpX,hpJ,hJX⟩ := rank_twelve_no_p_ten_mixed_one_center_round4 hJ7 hJ6
  have hpH := (mem_sdiff.mp hpX).1
  have hpNotU := (mem_sdiff.mp hpX).2
  let C := (lows H).filter (Bare G u)
  let D := C \ J
  have hC8 : C.card = 8 := hu8
  have hCEq : C ∩ J = (J \ H).filter (Bare G u) := by
    ext t
    simp only [C,lows,mem_inter,mem_filter,mem_sdiff,mem_univ,true_and]
    tauto
  have hCJ5 : (C ∩ J).card = 5 := by
    rw [hCEq]
    exact hRet
  have hD3 : D.card = 3 := by
    have hh := card_sdiff_add_card_inter C J
    change D.card + (C ∩ J).card = C.card at hh
    omega
  have hMJ2 : (M \ J).card = 2 := by
    have hh := card_sdiff_add_card_inter M J
    rw [inter_comm M J] at hh
    omega
  let W := J ∩ L
  have hW4 : W.card = 4 := hJL4
  have hForEach (x : Fin 67) : ∃ z, x ∈ W → z ∈ D ∧ bareContacts G L z = 1 ∧ Bare G x z := by
    by_cases hxW : x ∈ W
    · have hxJ := (mem_inter.mp hxW).1
      have hxL := (mem_inter.mp hxW).2
      obtain ⟨a,haX,hxFa⟩ := mem_biUnion.mp hxL
      have hxU := (mem_filter.mp hxFa).1
      have hxH := (mem_filter.mp hxU).1
      have hx8 := (mem_filter.mp hxU).2
      have haH := (mem_sdiff.mp haX).1
      have ha8 : spokes G H a ≠ 8 := fun he => (mem_sdiff.mp haX).2 (mem_filter.mpr ⟨haH,he⟩)
      have hxa := flipBare (mem_filter.mp hxFa).2
      obtain ⟨K,z,hz,hK,hK12,hKX,hK6,hKD3,hKSel,hKNoEx,hOther,hz1,hKMeet⟩ :=
        rank_twelve_no_p_ten_mixed_center_low_full_matching_round4 ctx hH hAlpha hP h10 hxH hx8 haH ha8 hxa
      have hzC := (mem_sdiff.mp hz).1
      have hzH : z ∉ H := (mem_sdiff.mp (mem_filter.mp hzC).1).2
      have hxz := (mem_filter.mp hzC).2
      have hpa : p ≠ a := by
        intro he
        subst a
        exact hJ hxJ hpJ hxa.1.ne hxa.1
      have hpz : Bare G p z := hOther p (mem_erase.mpr ⟨hpa,hpX⟩)
      have hzJ : z ∉ J := fun hzJ => hJ hxJ hzJ hxz.1.ne hxz.1
      have hzu : z ≠ u := fun he => hzH (he ▸ huH)
      have hzCap := hNoEx z hzJ hzu
      have hAvoid : ∀ y ∈ J ∩ M, ¬ Bare G y z := by
        intro y hy hyz
        have hyJ := (mem_inter.mp hy).1
        have hyM := (mem_inter.mp hy).2
        have hyU := (mem_sdiff.mp hyM).1
        have hyNotL := (mem_sdiff.mp hyM).2
        have hpx : p ≠ x := fun he => hpNotU (he ▸ hxU)
        have hpy : p ≠ y := fun he => hpNotU (he ▸ hyU)
        have hxy : x ≠ y := fun he => hyNotL (he ▸ hxL)
        have hSub : ({p,x,y} : Finset (Fin 67)) ⊆ J.filter (Bare G z) := by
          intro t ht
          simp only [mem_insert,mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨hpJ,flipBare hpz⟩
          · exact mem_filter.mpr ⟨hxJ,flipBare hxz⟩
          · exact mem_filter.mpr ⟨hyJ,flipBare hyz⟩
        have h3 : ({p,x,y} : Finset (Fin 67)).card = 3 := by simp [hpx,hpy,hxy]
        have hh := card_le_card hSub
        rw [h3] at hh
        change 3 ≤ bareContacts G J z at hh
        omega
      have hKCap (l : Fin 67) (hlH : l ∉ H) : bareContacts G (K ∩ H) l ≤ 2 := by
        by_cases hlK : l ∈ K
        · have hEmpty : (K ∩ H).filter (Bare G l) = ∅ := by
            ext t
            constructor
            · intro ht
              have hlt := (mem_filter.mp ht).2
              exact False.elim (hK hlK (mem_inter.mp (mem_filter.mp ht).1).1 hlt.1.ne hlt.1)
            · intro ht; simp at ht
          change ((K ∩ H).filter (Bare G l)).card ≤ 2
          rw [hEmpty]; simp
        · have hlx : l ≠ x := fun he => hlH (he ▸ hxH)
          have hh := hKNoEx l hlK hlx
          have hc := card_le_card (filter_subset_filter (Bare G l) (show K ∩ H ⊆ K from inter_subset_left))
          change bareContacts G (K ∩ H) l ≤ bareContacts G K l at hc
          omega
      have hKShape := rank_twelve_no_p_ten_mixed_six_shape_round4 ctx hH hAlpha hP h10 hK hKCap hK6
      have hKM2 : (K ∩ M).card = 2 := hKShape.2
      have hSub : K ∩ M ⊆ M \ J := by
        intro y hy
        refine mem_sdiff.mpr ⟨(mem_inter.mp hy).2,?_⟩
        intro hyJ
        exact hAvoid y (mem_inter.mpr ⟨hyJ,(mem_inter.mp hy).2⟩) (hKMeet y hy)
      have hEq : K ∩ M = M \ J := eq_of_subset_of_card_le hSub (by omega)
      have huK : u ∈ K ∩ M := hEq.symm ▸ mem_sdiff.mpr ⟨huM,huJ⟩
      have huz := hKMeet u huK
      refine ⟨z,fun _ => ⟨?_,hz1,hxz⟩⟩
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hzC).1,huz⟩,hzJ⟩
    · exact ⟨x,fun h => False.elim (hxW h)⟩
  choose f hf using hForEach
  have hMap : ∀ x ∈ W, f x ∈ D := fun x hx => (hf x hx).1
  have hInj : Set.InjOn f ↑W := by
    intro x hx y hy he
    have hxData := hf x hx
    have hyData := hf y hy
    have hxL := (mem_inter.mp hx).2
    have hyL := (mem_inter.mp hy).2
    have hCard : (L.filter (Bare G (f x))).card = 1 := hxData.2.1
    obtain ⟨t,ht⟩ := card_eq_one.mp hCard
    have hxFilt : x ∈ L.filter (Bare G (f x)) := mem_filter.mpr ⟨hxL,flipBare hxData.2.2⟩
    have hyFilt : y ∈ L.filter (Bare G (f x)) := by
      rw [he]
      exact mem_filter.mpr ⟨hyL,flipBare hyData.2.2⟩
    rw [ht] at hxFilt hyFilt
    exact (mem_singleton.mp hxFilt).trans (mem_singleton.mp hyFilt).symm
  have hh := card_le_card_of_injOn f hMap hInj
  omega
#print axioms rank_twelve_no_p_ten_mixed_impossible_round4
end Erdos151.Order67
