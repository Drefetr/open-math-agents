import Order67ThirteenHighTwelveAfterIsolationTenSixCrossing
import Order67ThirteenHighTwelveAfterIsolationNineSeven

/-! At three marks, the sole additional (10,6) anchor forces a conflicting (9,7) probe. -/
namespace Erdos151.Order67.AfterIsolation

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow bare_row_cut)
open RankTwelveCrossing (flipBare)
open TwelveHighUpper (eightTenHighs)
open scoped Classical

theorem three_marks_no_ten_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0)
    (hCount : (H.filter fun u => spokes G H u = 8).card = 3)
    (hGrade : ∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u))
    (hTight : ∀ u ∈ H, spokes G H u ≠ 8 → bareDegree G u = 9 + (7 - spokes G H u) →
      spokes G H u = 6 ∨ spokes G H u = 7)
    (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx6 : spokes G H x = 6) : False := by
  obtain ⟨e,hxJ,hM,hKeep,_,_,_,_,hType,hOld,h12,h8,_,hDef,_⟩ :=
    ten_six_remaining_counts ctx hH hAlpha hP hIso (by rw [hCount]; decide) hGrade hTight hxH hx10 hx6
  let S := e.J ∩ H
  let T := S \ e.marks
  let O := bareRow G x ∩ H
  let Y := (H \ e.J).erase x
  have hm3 : e.marks.card = 3 := hCount
  have hDef1 : e.deficit = 1 := by omega
  have hOld4 : O.card = 4 := by
    have hh := (bare_row_cut (G := G) (H := H) x).1
    change O.card + spokes G H x = bareDegree G x at hh
    omega
  have hS8 : S.card = 8 := h8
  have hMS : e.marks ⊆ S := fun y hy => mem_inter.mpr ⟨hM hy,(mem_filter.mp hy).1⟩
  have hT5 : T.card = 5 := by
    change (S \ e.marks).card = 5
    rw [card_sdiff_of_subset hMS,hS8,hm3]
  have hOS : O ⊆ S := fun y hy => mem_inter.mpr ⟨hKeep hy,(mem_inter.mp hy).2⟩
  have hOT : O ⊆ T := by
    intro y hy
    refine mem_sdiff.mpr ⟨hOS hy,fun h => ?_⟩
    have h7 := (hOld y hy).2
    have h8 := (mem_filter.mp h).2
    omega
  obtain ⟨z,hOnly⟩ := card_eq_one.mp (show (T \ O).card = 1 by rw [card_sdiff_of_subset hOT,hT5,hOld4])
  have hz : z ∈ T \ O := hOnly.symm ▸ mem_singleton_self z
  have hzT := (mem_sdiff.mp hz).1
  have hzO := (mem_sdiff.mp hz).2
  have hzS := (mem_sdiff.mp hzT).1
  have ⟨hzJ,hzH⟩ := mem_inter.mp hzS
  have hzType : bareDegree G z = 10 ∧ spokes G H z = 6 := by
    rcases hType z hzT with h | h
    · exact h
    · have hZero (a : Fin 67) (ha : a ∈ S) : 7 - spokes G H a = 0 := by
        by_cases haM : a ∈ e.marks
        · simp [(mem_filter.mp haM).2]
        · have haT : a ∈ T := mem_sdiff.mpr ⟨ha,haM⟩
          by_cases haO : a ∈ O
          · simp [(hOld a haO).2]
          · have haZ := mem_singleton.mp (hOnly ▸ mem_sdiff.mpr ⟨haT,haO⟩)
            simp [haZ,h.2]
      have he : e.deficit = 0 := sum_eq_zero hZero
      omega
  have hY4 : Y.card = 4 := by
    have hPart := card_sdiff_add_card_inter H e.J
    rw [inter_comm,hH] at hPart
    change (H \ e.J).card + S.card = 13 at hPart
    change ((H \ e.J).erase x).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨hxH,hxJ⟩)]
    omega
  have hZNeighbors : bareRow G z ∩ H = Y := by
    have hSub : bareRow G z ∩ H ⊆ Y := by
      intro y hy
      obtain ⟨hyA,hyH⟩ := mem_inter.mp hy
      have hzy := (mem_filter.mp hyA).2
      have hyJ : y ∉ e.J := fun hj => e.independent hzJ hj hzy.1.ne hzy.1
      refine mem_erase.mpr ⟨fun he => hzO (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hzH⟩),
        mem_sdiff.mpr ⟨hyH,hyJ⟩⟩
      exact flipBare (he ▸ hzy)
    apply eq_of_subset_of_card_le hSub
    have hh := (bare_row_cut (G := G) (H := H) z).1
    change (bareRow G z ∩ H).card + spokes G H z = bareDegree G z at hh
    omega
  obtain ⟨K,_,_,_,_,_,_,_,_,hKO,_,_,_,_,_⟩ :=
    ten_six_remaining_counts ctx hH hAlpha hP hIso (by rw [hCount]; decide) hGrade hTight hzH hzType.1 hzType.2
  have hYType (y : Fin 67) (hy : y ∈ Y) : bareDegree G y = 9 ∧ spokes G H y = 7 :=
    hKO y (hZNeighbors.symm ▸ hy)
  have hGradeElse (y : Fin 67) (hy : y ∈ H) (hyx : y ≠ x) (hyz : y ≠ z) : bareDegree G y ≤ 9 := by
    by_cases hyJ : y ∈ e.J
    · by_cases hyM : y ∈ e.marks
      · have hy8 := (mem_filter.mp hyM).2
        have hg := hGrade y hy
        omega
      · have hyT : y ∈ T := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hyJ,hy⟩,hyM⟩
        have hyO : y ∈ O := by
          by_contra hn
          exact hyz (mem_singleton.mp (hOnly ▸ mem_sdiff.mpr ⟨hyT,hn⟩))
        exact (hOld y hyO).1.le
    · exact (hYType y (mem_erase.mpr ⟨hyx,mem_sdiff.mpr ⟨hy,hyJ⟩⟩)).1.le
  have hTop (y : Fin 67) (hy : y ∈ H) : bareDegree G y ≤ 10 := by
    by_cases hyx : y = x
    · simp [hyx,hx10]
    by_cases hyz : y = z
    · simp [hyz,hzType.1]
    exact (hGradeElse y hy hyx hyz).trans (by decide)
  have hTen : (H.filter fun y => bareDegree G y = 10).card ≤ 2 := by
    have hSub : (H.filter fun y => bareDegree G y = 10) ⊆ {x,z} := by
      intro y hy
      obtain ⟨hyH,hy10⟩ := mem_filter.mp hy
      by_contra hyNot
      have hneX : y ≠ x := fun h => hyNot (mem_insert.mpr (Or.inl h))
      have hneZ : y ≠ z := fun h => hyNot (mem_insert_of_mem (mem_singleton.mpr h))
      have hb := hGradeElse y hyH hneX hneZ
      omega
    exact (card_le_card hSub).trans ((card_insert_le x {z}).trans (by rw [card_singleton]))
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < O.card by omega)
  obtain ⟨haA,haH⟩ := mem_inter.mp ha
  have haType := hOld a ha
  have hAx : Bare G a x := flipBare (mem_filter.mp haA).2
  have hA2 : (bareRow G a ∩ H).card = 2 := by
    have hh := (bare_row_cut (G := G) (H := H) a).1
    change (bareRow G a ∩ H).card + spokes G H a = bareDegree G a at hh
    omega
  have hxA : x ∈ bareRow G a ∩ H :=
    mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hAx⟩,hxH⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((bareRow G a ∩ H).erase x).card by
    rw [card_erase_of_mem hxA,hA2]; decide)
  obtain ⟨hyNe,hyA⟩ := mem_erase.mp hy
  have haJ := hKeep ha
  have hAy := (mem_filter.mp (mem_inter.mp hyA).1).2
  have hyJ : y ∉ e.J := fun h => e.independent haJ h hAy.1.ne hAy.1
  have hyY : y ∈ Y := mem_erase.mpr ⟨hyNe,mem_sdiff.mpr ⟨(mem_inter.mp hyA).2,hyJ⟩⟩
  have hZy := (mem_filter.mp (mem_inter.mp (hZNeighbors.symm ▸ hyY)).1).2
  obtain ⟨R,haR,hAR,hProfile⟩ := nine_seven_endpoint ctx hH hAlpha hIso (Or.inr hCount) hGrade hTop hTen
    haH haType.1 haType.2
  have hxR := hAR hxA
  have hyR := hAR hyA
  have hzR : z ∉ R.J := fun hzR => R.independent hzR hyR hZy.1.ne hZy.1
  have hRD : 1 ≤ R.deficit := by
    have hd := single_le_sum (s := R.J ∩ H) (f := fun u => 7 - spokes G H u)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hxR,hxH⟩)
    change 7 - spokes G H x ≤ R.deficit at hd
    omega
  rcases hProfile with h | h
  · have ht : ((R.J ∩ H).filter (fun u => bareDegree G u = 10)).card ≤ 1 := by
      have hSub : ((R.J ∩ H).filter (fun u => bareDegree G u = 10)) ⊆ {x} := by
        intro u hu
        obtain ⟨huRH,hu10⟩ := mem_filter.mp hu
        obtain ⟨huR,huH⟩ := mem_inter.mp huRH
        by_contra huNot
        have hneX : u ≠ x := fun q => huNot (mem_singleton.mpr q)
        have hneZ : u ≠ z := fun q => hzR (q ▸ huR)
        have hg := hGradeElse u huH hneX hneZ
        omega
      exact (card_le_card hSub).trans (by simp)
    have hB := R.isolated_budget ctx hH hIso haH haR
    rw [haType.2,if_neg (by decide : (7 : ℕ) ≠ 8)] at hB
    have hRF : R.floor = 74 := by simp [Endpoint.floor,h.1]
    have hRM : R.marks.card = 3 := hCount
    have hKeepR := R.bare_row_bounds
    omega
  · have hRM : R.marks.card = 3 := hCount
    have hRMarks : R.marks ⊆ R.J := by
      have hPart := card_sdiff_add_card_inter R.marks R.J
      rw [inter_comm] at hPart
      change (R.marks \ R.J).card + R.markCount = R.marks.card at hPart
      exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    have heSize := e.size
    rw [TwelveHighUpper.bare_row_card,hx10] at heSize
    have hFull : e.width = (bareRow G x ∩ H).card + 2 * e.steps := by change e.width = O.card + _; omega
    have hC := common_mark_capacity ctx hH hAlpha hP e hFull hxJ hM R.independent hxR hRMarks
    change e.marks.card ≤ e.steps + R.lowExcess at hC
    omega

theorem four_or_more_marks_no_ten_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0)
    (hCount : 4 ≤ (H.filter fun u => spokes G H u = 8).card)
    (hGrade : ∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u))
    (hTight : ∀ u ∈ H, spokes G H u ≠ 8 → bareDegree G u = 9 + (7 - spokes G H u) →
      spokes G H u = 6 ∨ spokes G H u = 7)
    (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx6 : spokes G H x = 6) : False := by
  obtain ⟨e,_,_,_,_,_,_,_,_,_,_,_,_,_,hm⟩ :=
    ten_six_remaining_counts ctx hH hAlpha hP hIso (Nat.le_trans (by decide) hCount) hGrade hTight hxH hx10 hx6
  exact (by decide : ¬ 4 ≤ 3) ((show 4 ≤ e.marks.card from hCount).trans hm)

#print axioms three_marks_no_ten_six
#print axioms four_or_more_marks_no_ten_six
end Erdos151.Order67.AfterIsolation
