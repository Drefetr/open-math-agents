import Order67ThirteenHighTwelveMarkedTwelveSaturation

/-! A marked terminal necessarily selects another grade-nine mark. -/
namespace Erdos151.Order67.LocalEndpoint
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem gen03_marked_terminal_selects_grade_nine_mark
    {u : Fin 67} (e : Endpoint G H (bareRow G u))
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hm : e.marks.card ≤ 5)
    (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9 + (7 - spokes G H y))
    (huH : u ∈ H) (hu9 : bareDegree G u = 9) (hu8 : spokes G H u = 8)
    (huJ : u ∉ e.J) :
    ∃ v ∈ e.J ∩ e.marks, bareDegree G v = 9 := by
  obtain ⟨hm4,hn12,hw7,hk,hr88,hd⟩ :=
    gen03_marked_endpoint_twelve e ctx hH hAlpha hP hm hGrade huH hu9 hu8 huJ
  by_contra hn
  have hNo : ∀ v ∈ e.J ∩ e.marks, bareDegree G v ≠ 9 := by simpa using hn
  let U := e.marks
  let S := e.J ∩ H
  let L := e.J \ H
  have hEach (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x + (if x ∈ U then 1 else 0) ≤ 9 + (7 - spokes G H x) := by
    have hxH := (mem_inter.mp hx).2
    have hCap := hGrade x hxH
    by_cases hxU : x ∈ U
    · have hx8 := (mem_filter.mp hxU).2
      have hNe := hNo x (mem_inter.mpr ⟨(mem_inter.mp hx).1,hxU⟩)
      simp only [hxU,if_true]
      omega
    · simpa [hxU] using hCap
  have hSU : S.filter (fun x => x ∈ U) = e.J ∩ U := by
    ext x
    simp only [S,U,Endpoint.marks,mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩⟩
  have hIndicator : (∑ x ∈ S, (if x ∈ U then 1 else 0)) = e.markCount := by
    rw [← sum_filter,hSU,sum_const,smul_eq_mul,mul_one]
    rfl
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib,sum_add_distrib,hIndicator,sum_const,smul_eq_mul] at hHigh
  change (∑ x ∈ S, bareDegree G x) + e.markCount ≤ S.card * 9 + e.deficit at hHigh
  have hLow := sum_le_sum (s := L) (fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLow
  have hPart := card_sdiff_add_card_inter e.J H
  change L.card + S.card = e.J.card at hPart
  have hRaw := sum_sdiff (f := bareDegree G) (show S ⊆ e.J from inter_subset_left)
  rw [sdiff_inter_self_left] at hRaw
  change (∑ x ∈ L, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = e.raw at hRaw
  change S.card = 7 at hw7
  omega

#print axioms gen03_marked_terminal_selects_grade_nine_mark
end Erdos151.Order67.LocalEndpoint
