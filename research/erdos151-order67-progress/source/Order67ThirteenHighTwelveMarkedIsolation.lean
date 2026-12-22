import Order67ThirteenHighTwelveMarkedReciprocalGrowth
import Order67ThirteenHighTwelveMarkedSelectGradeNine

/-! Reciprocal marked endpoints rule out every (9,8) mark. -/
namespace Erdos151.Order67.LocalEndpoint
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs bare_row_independent)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem gen03_marked_endpoint_omits_root
    {u : Fin 67} (e : Endpoint G H (bareRow G u))
    (hAlpha : G.indepNum = 12) (hu9 : bareDegree G u = 9) : u ∉ e.J := by
  obtain ⟨hSize,_,_,hContacts⟩ := e.bare_row_bounds
  rw [hu9] at hSize hContacts
  have hMax := e.independent.card_le_indepNum
  have hPos : 0 < e.totalContacts u := by omega
  intro huJ
  obtain ⟨x,hx⟩ := card_pos.mp hPos
  have hux := (mem_filter.mp hx).2
  exact e.independent huJ (mem_filter.mp hx).1 hux.1.ne hux.1

theorem gen03_no_grade_nine_marks
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hm : (H.filter (fun y => spokes G H y = 8)).card ≤ 5)
    (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9 + (7 - spokes G H y))
    {u : Fin 67} (huH : u ∈ H) (hu8 : spokes G H u = 8) (hu9 : bareDegree G u = 9) : False := by
  obtain ⟨e⟩ := exists_endpoint (G := G) (H := H) (bare_row_independent u)
  have huJ := gen03_marked_endpoint_omits_root e hAlpha hu9
  have hme : e.marks.card ≤ 5 := hm
  obtain ⟨v,hvSel,hv9⟩ := gen03_marked_terminal_selects_grade_nine_mark e ctx hH hAlpha hP hme hGrade huH hu9 hu8 huJ
  have hvJ := (mem_inter.mp hvSel).1
  have hvM := (mem_inter.mp hvSel).2
  have hvH := (mem_filter.mp hvM).1
  have hv8 := (mem_filter.mp hvM).2
  have huv : u ≠ v := fun h => huJ (h ▸ hvJ)
  obtain ⟨f⟩ := exists_endpoint (G := G) (H := H) (bare_row_independent v)
  have hvK := gen03_marked_endpoint_omits_root f hAlpha hv9
  have hmf : f.marks.card ≤ 5 := hm
  obtain ⟨_,_,_,hk,_,_⟩ := gen03_marked_endpoint_twelve f ctx hH hAlpha hP hmf hGrade hvH hv9 hv8 hvK
  have hOne : (f.marks \ f.J).card = 1 := by
    have hh := card_sdiff_add_card_inter f.marks f.J
    rw [inter_comm] at hh
    change (f.marks \ f.J).card + f.markCount = f.marks.card at hh
    omega
  have hSingleton : f.marks \ f.J = {v} := by
    obtain ⟨a,ha⟩ := card_eq_one.mp hOne
    have hv : v ∈ f.marks \ f.J := mem_sdiff.mpr ⟨hvM,hvK⟩
    have he : v = a := by simpa [ha] using hv
    simpa [he] using ha
  have huK : u ∈ f.J := by
    by_contra hn
    have huM : u ∈ f.marks := mem_filter.mpr ⟨huH,hu8⟩
    have hh : u ∈ f.marks \ f.J := mem_sdiff.mpr ⟨huM,hn⟩
    rw [hSingleton] at hh
    exact huv (mem_singleton.mp hh)
  have hEF := gen03_marked_reciprocal_growth e f ctx hH hAlpha hP hme hGrade huH hu9 hu8 huJ hvH hv9 hv8 hvK huK
  have hFE := gen03_marked_reciprocal_growth f e ctx hH hAlpha hP hmf hGrade hvH hv9 hv8 hvK huH hu9 hu8 huJ hvJ
  omega

theorem gen03_marks_bare_isolated
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hm : (H.filter (fun y => spokes G H y = 8)).card ≤ 5)
    (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9 + (7 - spokes G H y)) :
    ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0 := by
  intro u huH hu8
  have hCap := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP huH
  obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) u
  rw [he] at hc
  by_contra hn
  have hu9 : bareDegree G u = 9 := by omega
  exact gen03_no_grade_nine_marks ctx hH hAlpha hP hm hGrade huH hu8 hu9

#print axioms gen03_marked_endpoint_omits_root
#print axioms gen03_no_grade_nine_marks
#print axioms gen03_marks_bare_isolated
end Erdos151.Order67.LocalEndpoint
