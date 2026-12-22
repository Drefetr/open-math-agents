import Order67ThirteenHighTwelveTwoMarkOutsideGrade

/-! The two-mark (10,6) support has at most two grade-ten highs globally. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem two_mark_global_ten_grade_cap
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0)
    (hMarks : (H.filter fun u => spokes G H u = 8).card = 2)
    (hGrade : ∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u))
    (hTight : ∀ u ∈ H, spokes G H u ≠ 8 → bareDegree G u = 9 + (7 - spokes G H u) →
      spokes G H u = 6 ∨ spokes G H u = 7)
    {x : Fin 67} (e : LocalEndpoint.Endpoint G H (bareRow G x))
    (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hxJ : x ∉ e.J) (hWidth : e.width = 8) (hDef : e.deficit = 0)
    (hKeep : bareRow G x ∩ H ⊆ e.J)
    (hCols : ∀ y ∈ (H \ e.J).erase x, bareContacts G (e.J ∩ H) y = 2)
    (hTypes : ∀ y ∈ (e.J ∩ H) \ e.marks,
      (bareDegree G y = 10 ∧ spokes G H y = 6) ∨ (bareDegree G y = 9 ∧ spokes G H y = 7)) :
    (∀ y ∈ H, bareDegree G y ≤ 10) ∧ (H.filter (fun y => bareDegree G y = 10)).card ≤ 2 := by
  let Y := (H \ e.J).erase x
  let S := e.J ∩ H
  have hY4 : Y.card = 4 := (two_mark_outside_high_degree_le_five hH e hxH hxJ hWidth hKeep hCols).1
  have hOutside := two_mark_outside_grade_ten_geometry ctx hH hAlpha hP hIso (by omega) hGrade hTight e hxH hxJ hWidth hKeep hCols
  have hSelected (y : Fin 67) (hy : y ∈ S) : bareDegree G y ≤ 9 := by
    have hyH := (mem_inter.mp hy).2
    by_cases hyM : y ∈ e.marks
    · have hy8 := (mem_filter.mp hyM).2
      have hZero := hIso y hyH hy8
      obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) y
      rw [he] at hc
      omega
    · rcases hTypes y (mem_sdiff.mpr ⟨hy,hyM⟩) with h10 | h9
      · have hh := single_le_sum (s := S) (f := fun z => 7 - spokes G H z)
          (fun _ _ => Nat.zero_le _) hy
        change 7 - spokes G H y ≤ e.deficit at hh
        omega
      · omega
  have hPairwise : (Y.filter (fun y => bareDegree G y = 10)).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    by_contra hyz
    obtain ⟨hyY,hy10⟩ := mem_filter.mp hy
    obtain ⟨hzY,hz10⟩ := mem_filter.mp hz
    have hRemain : 0 < ((Y.erase y).erase z).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨(fun he => hyz he.symm),hzY⟩),card_erase_of_mem hyY,hY4]
      decide
    obtain ⟨t,ht⟩ := card_pos.mp hRemain
    have htY : t ∈ Y := mem_of_mem_erase (mem_of_mem_erase ht)
    have hty : t ≠ y := ne_of_mem_erase (mem_of_mem_erase ht)
    have htz : t ≠ z := ne_of_mem_erase ht
    have hyAll := (hOutside y hyY).2 hy10 |>.2
    have hzAll := (hOutside z hzY).2 hz10 |>.2
    have hyzB := hyAll z (mem_erase.mpr ⟨(fun he => hyz he.symm),hzY⟩)
    have hytB := hyAll t (mem_erase.mpr ⟨hty,htY⟩)
    have hztB := hzAll t (mem_erase.mpr ⟨htz,htY⟩)
    exact hyzB.2 ⟨t,hytB.1.symm,hztB.1.symm⟩
  have hAll (y : Fin 67) (hyH : y ∈ H) : bareDegree G y ≤ 10 := by
    by_cases hyx : y = x
    · subst y
      omega
    · by_cases hyJ : y ∈ e.J
      · have hh := hSelected y (mem_inter.mpr ⟨hyJ,hyH⟩)
        omega
      · have hyY : y ∈ Y := mem_erase.mpr ⟨hyx,mem_sdiff.mpr ⟨hyH,hyJ⟩⟩
        exact (hOutside y hyY).1
  have hSub : H.filter (fun y => bareDegree G y = 10) ⊆ insert x (Y.filter (fun y => bareDegree G y = 10)) := by
    intro y hy
    obtain ⟨hyH,hy10⟩ := mem_filter.mp hy
    by_cases hyx : y = x
    · exact mem_insert.mpr (Or.inl hyx)
    · by_cases hyJ : y ∈ e.J
      · have hh := hSelected y (mem_inter.mpr ⟨hyJ,hyH⟩)
        omega
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hyx,mem_sdiff.mpr ⟨hyH,hyJ⟩⟩,hy10⟩)
  have hh := (card_le_card hSub).trans (card_insert_le x (Y.filter (fun y => bareDegree G y = 10)))
  exact ⟨hAll,by omega⟩

#print axioms two_mark_global_ten_grade_cap
end Erdos151.Order67.AfterIsolation
