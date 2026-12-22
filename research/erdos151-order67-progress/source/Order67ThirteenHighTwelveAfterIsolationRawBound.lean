import Order67ThirteenHighTwelveLocalEndpointBudget

/-! Isolated selected marks each save one unit in the Section 2 grade envelope. -/
namespace Erdos151.Order67.LocalEndpoint.Endpoint
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} (e : Endpoint G H I)

theorem gen03_isolated_raw_bound
    (ctx : ManyHigh.Context G H)
    (hIso : ∀ y ∈ H, spokes G H y = 8 → bareContacts G H y = 0)
    (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9 + (7 - spokes G H y)) :
    e.raw + e.markCount ≤ 5 * e.J.card + 4 * e.width + e.deficit := by
  let U := e.marks
  let S := e.J ∩ H
  let L := e.J \ H
  have hEach (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x + (if x ∈ U then 1 else 0) ≤ 9 + (7 - spokes G H x) := by
    have hxH := (mem_inter.mp hx).2
    by_cases hxU : x ∈ U
    · have hx8 := (mem_filter.mp hxU).2
      have hZero := hIso x hxH hx8
      obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) x
      rw [he] at hc
      simp only [hxU,if_true]
      omega
    · simpa [hxU] using hGrade x hxH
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
  change e.raw + e.markCount ≤ 5 * e.J.card + 4 * S.card + e.deficit
  omega

#print axioms gen03_isolated_raw_bound
end Erdos151.Order67.LocalEndpoint.Endpoint
