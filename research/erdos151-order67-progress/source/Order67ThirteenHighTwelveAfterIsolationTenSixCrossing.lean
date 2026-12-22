import Order67ThirteenHighTwelveAfterIsolationTenSix
import Order67ThirteenHighTwelveAfterIsolationCommonMarks

/-! Crossing through current and adjacent (10,6) roots excludes the tight small supports. -/
namespace Erdos151.Order67.AfterIsolation

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs)
open scoped Classical

theorem ten_six_no_old_ten_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x y : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0)
    (hGrade : ∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u))
    (hTight : ∀ u ∈ H, spokes G H u ≠ 8 → bareDegree G u = 9 + (7 - spokes G H u) →
      spokes G H u = 6 ∨ spokes G H u = 7)
    (hxH : x ∈ H) (hyH : y ∈ H) (hy10 : bareDegree G y = 10) (hy6 : spokes G H y = 6)
    (hxy : Bare G x y) (e : Endpoint G H (bareRow G x))
    (hxJ : x ∉ e.J) (hMarks : e.marks ⊆ e.J) (hGain : e.width = (bareRow G x ∩ H).card + 2 * e.steps)
    (hSteps : e.steps < e.marks.card) : False := by
  have hPos : 1 ≤ (H.filter fun u => spokes G H u = 8).card := by
    change 1 ≤ e.marks.card
    omega
  obtain ⟨K,_,hKMarks,hKeep,hEx,_⟩ := ten_six_endpoint ctx hH hAlpha hIso hPos hGrade hTight hyH hy10 hy6
  have hxK : x ∈ K.J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,RankTwelveCrossing.flipBare hxy⟩,hxH⟩)
  have hCap := common_mark_capacity ctx hH hAlpha hP e hGain hxJ hMarks K.independent hxK hKMarks
  change e.marks.card ≤ e.steps + K.lowExcess at hCap
  omega

private theorem ten_six_old_eq_nonmarks
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (e : Endpoint G H (bareRow G x))
    (hIso : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0)
    (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx6 : spokes G H x = 6)
    (hMarks : e.marks ⊆ e.J) (hKeep : bareRow G x ∩ H ⊆ e.J)
    (hWidth : e.width = 4 + e.marks.card) :
    bareRow G x ∩ H = (e.J ∩ H) \ e.marks := by
  have hHigh := (bare_row_cut (G := G) (H := H) x).1
  change (bareRow G x ∩ H).card + spokes G H x = bareDegree G x at hHigh
  have hMarksSub : e.marks ⊆ e.J ∩ H := fun u hu => mem_inter.mpr ⟨hMarks hu,(mem_filter.mp hu).1⟩
  have hSub : bareRow G x ∩ H ⊆ (e.J ∩ H) \ e.marks := by
    intro u hu
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨hKeep hu,(mem_inter.mp hu).2⟩,fun huM => ?_⟩
    obtain ⟨huH,hu8⟩ := mem_filter.mp huM
    have hHit : 0 < bareContacts G H u := card_pos.mpr
      ⟨x,mem_filter.mpr ⟨hxH,RankTwelveCrossing.flipBare (mem_filter.mp (mem_inter.mp hu).1).2⟩⟩
    rw [hIso u huH hu8] at hHit
    exact (Nat.lt_irrefl 0) hHit
  apply eq_of_subset_of_card_le hSub
  rw [card_sdiff_of_subset hMarksSub]
  change e.width - e.marks.card ≤ (bareRow G x ∩ H).card
  omega

theorem ten_six_remaining_counts
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0)
    (hCount : 2 ≤ (H.filter fun u => spokes G H u = 8).card)
    (hGrade : ∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u))
    (hTight : ∀ u ∈ H, spokes G H u ≠ 8 → bareDegree G u = 9 + (7 - spokes G H u) →
      spokes G H u = 6 ∨ spokes G H u = 7)
    (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx6 : spokes G H x = 6) :
    ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧ e.marks ⊆ e.J ∧
      bareRow G x ∩ H ⊆ e.J ∧ e.lowExcess = 0 ∧ e.retainedLow x = 4 ∧
      (∀ y ∈ (H \ e.J).erase x, bareContacts G (e.J ∩ H) y = 2) ∧
      (∀ l ∈ e.J \ H, ∀ y ∈ H, Bare G l y → y = x) ∧
      (∀ u ∈ (e.J ∩ H) \ e.marks,
        (bareDegree G u = 10 ∧ spokes G H u = 6) ∨ (bareDegree G u = 9 ∧ spokes G H u = 7)) ∧
      (∀ y ∈ bareRow G x ∩ H, bareDegree G y = 9 ∧ spokes G H y = 7) ∧
      e.J.card = 12 ∧ e.width = 8 ∧ e.raw = 90 ∧ e.deficit + 2 = e.marks.card ∧ e.marks.card ≤ 3 := by
  obtain ⟨e,hxJ,hM,hKeep,hEx,hRet,hCols,hPriv,hTypes,hDef,hCases⟩ :=
    ten_six_endpoint ctx hH hAlpha hIso (Nat.le_trans (by decide) hCount) hGrade hTight hxH hx10 hx6
  have hCount' : 2 ≤ e.marks.card := hCount
  have hHigh := (bare_row_cut (G := G) (H := H) x).1
  change (bareRow G x ∩ H).card + spokes G H x = bareDegree G x at hHigh
  have hSize := e.size
  rw [TwelveHighUpper.bare_row_card x,hx10] at hSize
  have hFull : e.width = (bareRow G x ∩ H).card + 2 * e.steps := by rcases hCases with h | h <;> omega
  have hExcluded (hWidth : e.width = 4 + e.marks.card) (hd : 0 < e.deficit) (hSteps : e.steps < e.marks.card) : False := by
    have hOld := ten_six_old_eq_nonmarks e hIso hxH hx10 hx6 hM hKeep hWidth
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((e.J ∩ H).filter fun u => spokes G H u = 6).card by omega)
    obtain ⟨hyS,hy6⟩ := mem_filter.mp hy
    have hyM : y ∉ e.marks := fun h => by have := (mem_filter.mp h).2; omega
    have hyNew : y ∈ (e.J ∩ H) \ e.marks := mem_sdiff.mpr ⟨hyS,hyM⟩
    have hyOld := hOld.symm ▸ hyNew
    have hy10 : bareDegree G y = 10 := by rcases hTypes y hyNew with h | h <;> omega
    exact ten_six_no_old_ten_six ctx hH hAlpha hP hIso hGrade hTight hxH (mem_inter.mp hyOld).2 hy10 hy6
      (mem_filter.mp (mem_inter.mp hyOld).1).2 e hxJ hM hFull hSteps
  rcases hCases with h | h
  · exact (hExcluded (by omega) (by omega) (by omega)).elim
  · have hLe : e.marks.card ≤ 3 := by
      by_contra! hBig
      exact hExcluded (by omega) (by omega) (by omega)
    refine ⟨e,hxJ,hM,hKeep,hEx,by omega,hCols,hPriv,hTypes,?_,h.1,h.2.1,h.2.2.1,h.2.2.2.1,hLe⟩
    intro y hy
    have hyH := (mem_inter.mp hy).2
    have hxy := (mem_filter.mp (mem_inter.mp hy).1).2
    have hyM : y ∉ e.marks := by
      intro hyM
      have hHit : 0 < bareContacts G H y := card_pos.mpr
        ⟨x,mem_filter.mpr ⟨hxH,RankTwelveCrossing.flipBare hxy⟩⟩
      rw [hIso y hyH (mem_filter.mp hyM).2] at hHit
      exact (Nat.lt_irrefl 0) hHit
    rcases hTypes y (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hKeep hy,hyH⟩,hyM⟩) with hType | hType
    · by_cases hm2 : e.marks.card = 2
      · have hPos : 0 < ((e.J ∩ H).filter fun u => spokes G H u = 6).card :=
          card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_inter.mpr ⟨hKeep hy,hyH⟩,hType.2⟩⟩
        omega
      · exact (ten_six_no_old_ten_six ctx hH hAlpha hP hIso hGrade hTight hxH hyH hType.1 hType.2
          hxy e hxJ hM hFull (by omega)).elim
    · exact hType

#print axioms ten_six_no_old_ten_six
#print axioms ten_six_remaining_counts
end Erdos151.Order67.AfterIsolation
