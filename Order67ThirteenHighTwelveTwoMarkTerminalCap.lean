import Order67ThirteenHighTwelveTwoMarkGradeCap

/-! Original two-mark (10,6) terminal with the global grade cap and all support data. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem two_mark_ten_six_terminal_with_global_cap
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0)
    (hMarks : (H.filter fun u => spokes G H u = 8).card = 2)
    (hGrade : ∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u))
    (hTight : ∀ u ∈ H, spokes G H u ≠ 8 → bareDegree G u = 9 + (7 - spokes G H u) →
      spokes G H u = 6 ∨ spokes G H u = 7)
    {x : Fin 67} (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx6 : spokes G H x = 6) :
    ∃ e : LocalEndpoint.Endpoint G H (bareRow G x), x ∉ e.J ∧ e.marks ⊆ e.J ∧
      bareRow G x ∩ H ⊆ e.J ∧ e.lowExcess = 0 ∧ e.retainedLow x = 4 ∧
      (∀ y ∈ (H \ e.J).erase x, bareContacts G (e.J ∩ H) y = 2) ∧
      (∀ l ∈ e.J \ H, ∀ y ∈ H, Bare G l y → y = x) ∧
      (∀ y ∈ (e.J ∩ H) \ e.marks, bareDegree G y = 9 ∧ spokes G H y = 7) ∧
      (∀ y ∈ bareRow G x ∩ H, bareDegree G y = 9 ∧ spokes G H y = 7) ∧
      e.J.card = 12 ∧ e.width = 8 ∧ e.raw = 90 ∧ e.deficit = 0 ∧
      (∀ y ∈ H, bareDegree G y ≤ 10) ∧ (H.filter (fun y => bareDegree G y = 10)).card ≤ 2 ∧
      ((H \ e.J).erase x).card = 4 := by
  obtain ⟨e,hxJ,hM,hKeep,hEx,hRet,hCols,hPriv,hTypes,hOldQ,hn,hw,hr,hd,hm3⟩ :=
    ten_six_remaining_counts ctx hH hAlpha hP hIso (by omega) hGrade hTight hxH hx10 hx6
  have hm2 : e.marks.card = 2 := hMarks
  have hd0 : e.deficit = 0 := by omega
  have hAllQ (y : Fin 67) (hy : y ∈ (e.J ∩ H) \ e.marks) :
      bareDegree G y = 9 ∧ spokes G H y = 7 := by
    rcases hTypes y hy with hP | hQ
    · have hh := single_le_sum (s := e.J ∩ H) (f := fun z => 7 - spokes G H z)
        (fun _ _ => Nat.zero_le _) (mem_sdiff.mp hy).1
      change 7 - spokes G H y ≤ e.deficit at hh
      omega
    · exact hQ
  obtain ⟨hTop,hTen⟩ := two_mark_global_ten_grade_cap ctx hH hAlpha hP hIso hMarks hGrade hTight
    e hxH hx10 hxJ hw hd0 hKeep hCols hTypes
  have hY4 := (two_mark_outside_high_degree_le_five hH e hxH hxJ hw hKeep hCols).1
  exact ⟨e,hxJ,hM,hKeep,hEx,hRet,hCols,hPriv,hAllQ,hOldQ,hn,hw,hr,hd0,hTop,hTen,hY4⟩

#print axioms two_mark_ten_six_terminal_with_global_cap
end Erdos151.Order67.AfterIsolation
