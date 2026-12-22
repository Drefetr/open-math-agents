import Order67ThirteenHighTwelveAfterIsolationEquality
import Order67ThirteenHighTwelveAfterIsolationRawBound

/-! Equality in the isolated raw bound forces the selected deficit below the unmarked count. -/
namespace Erdos151.Order67.LocalEndpoint.Endpoint
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} (e : Endpoint G H I)

theorem gen03_isolated_raw_equality_each_unmarked
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hm : 1 ≤ e.marks.card)
    (hIso : ∀ y ∈ H, spokes G H y = 8 → bareContacts G H y = 0)
    (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9 + (7 - spokes G H y))
    (hEq : e.raw + e.markCount = 5 * e.J.card + 4 * e.width + e.deficit) :
    ∀ x ∈ (e.J ∩ H) \ e.marks, bareDegree G x = 9 + (7 - spokes G H x) := by
  let U := e.marks
  let S := e.J ∩ H
  let L := e.J \ H
  let a (x : Fin 67) := bareDegree G x + (if x ∈ U then 1 else 0)
  let b (x : Fin 67) := 9 + (7 - spokes G H x)
  have hEach (x : Fin 67) (hx : x ∈ S) : a x ≤ b x := by
    have hxH := (mem_inter.mp hx).2
    by_cases hxU : x ∈ U
    · have hx8 := (mem_filter.mp hxU).2
      have hZero := hIso x hxH hx8
      obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) x
      rw [he] at hc
      simp only [a,b,hxU,if_true]
      omega
    · simpa [a,b,hxU] using hGrade x hxH
  have hSU : S.filter (fun x => x ∈ U) = e.J ∩ U := by
    ext x
    simp only [S,U,Endpoint.marks,mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩⟩
  have hIndicator : (∑ x ∈ S, (if x ∈ U then 1 else 0)) = e.markCount := by
    rw [← sum_filter,hSU,sum_const,smul_eq_mul,mul_one]
    rfl
  have hASum : (∑ x ∈ S, a x) = (∑ x ∈ S, bareDegree G x) + e.markCount := by
    simp only [a,sum_add_distrib]
    rw [hIndicator]
  have hBSum : (∑ x ∈ S, b x) = S.card * 9 + e.deficit := by
    simp only [b,sum_add_distrib,sum_const,smul_eq_mul]
    rfl
  have hLow := sum_le_sum (s := L) (fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLow
  have hPart := card_sdiff_add_card_inter e.J H
  change L.card + S.card = e.J.card at hPart
  have hRaw := sum_sdiff (f := bareDegree G) (show S ⊆ e.J from inter_subset_left)
  rw [sdiff_inter_self_left] at hRaw
  change (∑ x ∈ L, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = e.raw at hRaw
  have hLe := sum_le_sum hEach
  rw [hASum,hBSum] at hLe
  have hSwidth : S.card = e.width := rfl
  have hSumEq : (∑ x ∈ S, a x) = ∑ x ∈ S, b x := by
    rw [hASum,hBSum]
    omega
  have hTight := (sum_eq_sum_iff_of_le hEach).mp hSumEq
  intro x hx
  have hxS : x ∈ S := (mem_sdiff.mp hx).1
  have hxU : x ∉ U := (mem_sdiff.mp hx).2
  have hh := hTight x hxS
  simpa [a,b,hxU] using hh

#print axioms gen03_isolated_raw_equality_each_unmarked
end Erdos151.Order67.LocalEndpoint.Endpoint
