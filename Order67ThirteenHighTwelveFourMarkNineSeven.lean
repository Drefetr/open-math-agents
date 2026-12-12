import Order67ThirteenHighTwelveFourMarksGrade
import Order67ThirteenHighTwelveAfterIsolationGradeSums

/-! At four marks the bare row of a (9,7) high forces a width-eight maximum twelve. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

theorem two_per_selected_ten (h : Conclusion G H) {I : Finset (Fin 67)} (e : Endpoint G H I) :
    2 * ((e.J ∩ H).filter (fun y => bareDegree G y = 10)).card ≤ e.deficit := by
  have hEach (y : Fin 67) (hy : y ∈ e.J ∩ H) :
      (if bareDegree G y = 10 then 2 else 0) ≤ 7 - spokes G H y := by
    split
    · rename_i hb
      have hh := (h.2 y (mem_inter.mp hy).2).2 hb.ge
      omega
    · exact Nat.zero_le _
  have hSum := sum_le_sum hEach
  rw [← sum_filter,sum_const,smul_eq_mul,Nat.mul_comm] at hSum
  exact hSum

theorem four_marks_nine_seven_maximum (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 12) (h : Conclusion G H)
    (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9 + (7 - spokes G H y))
    (hm : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hxH : x ∈ H) (hx9 : bareDegree G x = 9) (hx7 : spokes G H x = 7) :
    ∃ f : Endpoint G H (bareRow G x), f.J.card = 12 ∧ f.width = 8 ∧ f.markCount = 4 ∧
      x ∉ f.J ∧ bareRow G x ∩ H ⊆ f.J ∧ 6 ≤ f.totalContacts x := by
  have hIso (y : Fin 67) (hy : y ∈ H) (h8 : spokes G H y = 8) : bareContacts G H y = 0 :=
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun v hv =>
      (h.1 y hy h8).1 v (mem_filter.mp hv).1 (mem_filter.mp hv).2.1))
  have hTop (y : Fin 67) (hy : y ∈ H) := (four_marks_grade_ten_pure ctx hH hAlpha h hm.ge hy).1
  obtain ⟨f⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) x)
  obtain ⟨hs,hw,hl,hr⟩ := f.bare_row_bounds
  have hf := f.floor_cases (by omega) hAlpha
  have hMax := f.independent.card_le_indepNum.trans_eq hAlpha
  have hxo := TwelveHighUpper.omitted_of_positive_low_contacts f.independent (show 0 < f.retainedLow x by omega)
  have hm4 : f.marks.card = 4 := hm
  have hkm : f.markCount ≤ f.marks.card := card_le_card inter_subset_right
  have hb := f.isolated_budget ctx hH hIso hxH hxo
  rw [if_neg (by omega : spokes G H x ≠ 8)] at hb
  have hRoot := f.raw_root_floor ctx hxH hxo
  have hRaw := (f.raw_with_grade_ten_count ctx (marked_grade h) hTop hGrade).1
  have hTen := two_per_selected_ten h f
  have hPart := card_sdiff_add_card_inter f.J H
  change (f.J \ H).card + f.width = f.J.card at hPart
  have hLow : f.retainedLow x ≤ (f.J \ H).card := card_filter_le _ _
  have hOut : f.J.card = 12 ∧ f.width = 8 ∧ f.markCount = 4 ∧
      ((bareRow G x ∩ H) \ f.J).card = 0 := by
    rcases hf with hf | hf | hf | hf <;> omega
  exact ⟨f,hOut.1,hOut.2.1,hOut.2.2.1,hxo,sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hOut.2.2.2),by omega⟩

#print axioms two_per_selected_ten
#print axioms four_marks_nine_seven_maximum
end Erdos151.Order67.AfterIsolation
