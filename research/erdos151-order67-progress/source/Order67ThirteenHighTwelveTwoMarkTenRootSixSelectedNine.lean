import Order67ThirteenHighTwelveLocalEndpoint

/-! A raw-93 width-nine terminal has at least six selected grade-nine highs. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open scoped Classical

theorem width_nine_raw_ninety_three_six_grade_nines
    {G : SimpleGraph (Fin 67)} {H I N M : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (e : Endpoint G H I)
    (hn : e.J.card = 12) (hw : e.width = 9)
    (hSplit : e.J ∩ H = N ∪ M) (hDis : Disjoint N M)
    (hN7 : N.card = 7) (hM2 : M.card = 2)
    (hNcap : ∀ z ∈ N, bareDegree G z ≤ 9)
    (hMcap : ∀ z ∈ M, bareDegree G z ≤ 8)
    (hRaw : 93 ≤ e.raw) :
    6 ≤ (N.filter fun z => bareDegree G z = 9).card := by
  have hEach (z : Fin 67) (hz : z ∈ N) :
      bareDegree G z ≤ 8 + (if bareDegree G z = 9 then 1 else 0) := by
    have hh := hNcap z hz
    split <;> omega
  have hNsum := sum_le_sum hEach
  rw [sum_add_distrib,← sum_filter] at hNsum
  simp only [sum_const,smul_eq_mul,mul_one] at hNsum
  have hMsum := sum_le_sum hMcap
  simp only [sum_const,smul_eq_mul] at hMsum
  have hUpper := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card + (∑ z ∈ e.J ∩ H, bareDegree G z) at hUpper
  rw [hSplit,sum_union hDis] at hUpper
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + e.width = e.J.card at hPart
  omega

theorem width_nine_raw_ninety_three_selected_at_least_eight
    {G : SimpleGraph (Fin 67)} {H I N M : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (e : Endpoint G H I)
    (hn : e.J.card = 12) (hw : e.width = 9)
    (hSplit : e.J ∩ H = N ∪ M) (hDis : Disjoint N M)
    (hN7 : N.card = 7) (hM2 : M.card = 2)
    (hNcap : ∀ z ∈ N, bareDegree G z ≤ 9)
    (hMcap : ∀ z ∈ M, bareDegree G z ≤ 8)
    (hRaw : 93 ≤ e.raw) :
    ∀ z ∈ N, 8 ≤ bareDegree G z := by
  intro v hv
  by_contra hBad
  have hEraseSum := sum_le_sum (s := N.erase v) (fun z hz => hNcap z (mem_of_mem_erase hz))
  simp only [sum_const,smul_eq_mul] at hEraseSum
  have hEraseCard : (N.erase v).card = 6 := by rw [card_erase_of_mem hv,hN7]
  have hNsum := sum_erase_add N (bareDegree G) hv
  have hMsum := sum_le_sum hMcap
  simp only [sum_const,smul_eq_mul] at hMsum
  have hUpper := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card + (∑ z ∈ e.J ∩ H, bareDegree G z) at hUpper
  rw [hSplit,sum_union hDis] at hUpper
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + e.width = e.J.card at hPart
  omega

theorem two_parts_six_grade_nines
    {G : SimpleGraph (Fin 67)} {D C : Finset (Fin 67)}
    (hDis : Disjoint D C) (hD5 : D.card = 5) (hC2 : C.card = 2)
    (hSix : 6 ≤ ((D ∪ C).filter fun z => bareDegree G z = 9).card) :
    4 ≤ (D.filter fun z => bareDegree G z = 9).card ∧
      1 ≤ (C.filter fun z => bareDegree G z = 9).card := by
  rw [filter_union,card_union_of_disjoint (hDis.mono (filter_subset _ _) (filter_subset _ _))] at hSix
  have hDle := card_le_card (filter_subset (fun z => bareDegree G z = 9) D)
  have hCle := card_le_card (filter_subset (fun z => bareDegree G z = 9) C)
  omega

#print axioms width_nine_raw_ninety_three_six_grade_nines
#print axioms width_nine_raw_ninety_three_selected_at_least_eight
#print axioms two_parts_six_grade_nines
end Erdos151.Order67.AfterIsolation
