import Order67ThirteenHighTwelveAfterIsolationHighGrade

/-! Isolated positive marks bound all high grades by eleven, with selected marks at eight. -/
namespace Erdos151.Order67.LocalEndpoint.Endpoint
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} (e : Endpoint G H I)

theorem gen03_isolated_raw_eleven
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hm : 1 ≤ e.marks.card)
    (hIso : ∀ y ∈ H, spokes G H y = 8 → bareContacts G H y = 0) :
    e.raw + 3 * e.markCount ≤ 5 * e.J.card + 6 * e.width := by
  let U := e.marks
  let S := e.J ∩ H
  let L := e.J \ H
  have hMax (x : Fin 67) (hxH : x ∈ H) : bareDegree G x ≤ 11 := by
    have h12 := (bare_degree_le_independence_number G x).trans hAlpha.le
    by_contra hn
    have he : bareDegree G x = 12 := by omega
    have h := gen03_isolated_high_grade_restriction ctx hH hAlpha hP hIso hxH (by omega)
    have hz := h.1 he
    change 1 ≤ (H.filter (fun y => spokes G H y = 8)).card at hm
    omega
  have hEach (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x + (if x ∈ U then 3 else 0) ≤ 11 := by
    have hxH := (mem_inter.mp hx).2
    by_cases hxU : x ∈ U
    · have hx8 := (mem_filter.mp hxU).2
      have hZero := hIso x hxH hx8
      obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) x
      rw [he] at hc
      simp only [hxU,if_true]
      omega
    · simpa [hxU] using hMax x hxH
  have hSU : S.filter (fun x => x ∈ U) = e.J ∩ U := by
    ext x
    simp only [S,U,Endpoint.marks,mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩⟩
  have hIndicator : (∑ x ∈ S, (if x ∈ U then 3 else 0)) = e.markCount * 3 := by
    rw [← sum_filter,hSU,sum_const,smul_eq_mul]
    rfl
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib,hIndicator,sum_const,smul_eq_mul] at hHigh
  have hLow := sum_le_sum (s := L) (fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLow
  have hPart := card_sdiff_add_card_inter e.J H
  change L.card + S.card = e.J.card at hPart
  have hRaw := sum_sdiff (f := bareDegree G) (show S ⊆ e.J from inter_subset_left)
  rw [sdiff_inter_self_left] at hRaw
  change (∑ x ∈ L, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = e.raw at hRaw
  change e.raw + 3 * e.markCount ≤ 5 * e.J.card + 6 * S.card
  omega

#print axioms gen03_isolated_raw_eleven
end Erdos151.Order67.LocalEndpoint.Endpoint
