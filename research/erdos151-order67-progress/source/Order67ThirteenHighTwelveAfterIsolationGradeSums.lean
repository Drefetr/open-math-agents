import Order67ThirteenHighTwelveLocalEndpoint

/-! Raw grade bounds and equality profiles for independent high-low supports. -/
namespace Erdos151.Order67.LocalEndpoint.Endpoint

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} (e : Endpoint G H I)

theorem discounted_raw (ctx : ManyHigh.Context G H)
    (hGrade : ∀ x ∈ H, bareDegree G x + (if spokes G H x = 8 then 1 else 0) ≤ 9 + (7 - spokes G H x)) :
    e.raw + e.markCount ≤ 5 * e.J.card + 4 * e.width + e.deficit ∧
    (e.raw + e.markCount = 5 * e.J.card + 4 * e.width + e.deficit →
      (∀ l ∈ e.J \ H, bareDegree G l = 5) ∧
      ∀ x ∈ e.J ∩ H, bareDegree G x + (if spokes G H x = 8 then 1 else 0) = 9 + (7 - spokes G H x)) := by
  let S := e.J ∩ H
  let L := e.J \ H
  let w (x : Fin 67) := if spokes G H x = 8 then 1 else 0
  have hLow (l : Fin 67) (hl : l ∈ L) : bareDegree G l ≤ 5 := ctx.lowGrade l (mem_sdiff.mp hl).2
  have hHigh (x : Fin 67) (hx : x ∈ S) : bareDegree G x + w x ≤ 9 + (7 - spokes G H x) :=
    hGrade x (mem_inter.mp hx).2
  have hL := sum_le_sum hLow
  have hS := sum_le_sum hHigh
  have hSel : S.filter (fun x => spokes G H x = 8) = e.J ∩ e.marks := by
    ext x
    simp [S,marks,and_assoc]
  have hwSum : (∑ x ∈ S, w x) = e.markCount := by
    dsimp [w]
    rw [← sum_filter,hSel,sum_const,smul_eq_mul,mul_one]
    rfl
  have hHighSum : (∑ x ∈ S, (9 + (7 - spokes G H x))) = 9 * e.width + e.deficit := by
    rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm]
    rfl
  have hPart := card_sdiff_add_card_inter e.J H
  change L.card + e.width = e.J.card at hPart
  have hRaw := sum_sdiff (f := bareDegree G) (show S ⊆ e.J from inter_subset_left)
  rw [show S = e.J ∩ H from rfl,sdiff_inter_self_left] at hRaw
  change (∑ x ∈ L, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = e.raw at hRaw
  have hLs : (∑ _x ∈ L, (5 : ℕ)) = 5 * L.card := by simp [Nat.mul_comm]
  have hLowSum : (∑ x ∈ L, bareDegree G x) ≤ 5 * L.card := by simpa only [hLs] using hL
  rw [sum_add_distrib,hwSum,hHighSum] at hS
  refine ⟨by omega,fun hEq => ?_⟩
  have hLExact : (∑ x ∈ L, bareDegree G x) = ∑ _x ∈ L, (5 : ℕ) := by rw [hLs]; omega
  have hSExact : (∑ x ∈ S, (bareDegree G x + w x)) = ∑ x ∈ S, (9 + (7 - spokes G H x)) := by
    rw [sum_add_distrib,hwSum,hHighSum]
    omega
  exact ⟨(sum_eq_sum_iff_of_le hLow).mp hLExact,(sum_eq_sum_iff_of_le hHigh).mp hSExact⟩

theorem raw_with_grade_ten_count (ctx : ManyHigh.Context G H)
    (hMark : ∀ x ∈ H, spokes G H x = 8 → bareDegree G x = 8)
    (hTop : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9 + (7 - spokes G H x)) :
    let t := ((e.J ∩ H).filter fun x => bareDegree G x = 10).card
    e.raw + e.markCount ≤ 5 * e.J.card + 4 * e.width + t ∧ t ≤ e.deficit := by
  intro t
  let S := e.J ∩ H
  let w (x : Fin 67) := if spokes G H x = 8 then 1 else 0
  let a (x : Fin 67) := if bareDegree G x = 10 then 1 else 0
  have hEach (x : Fin 67) (hx : x ∈ S) : bareDegree G x + w x ≤ 9 + a x := by
    have hxH := (mem_inter.mp hx).2
    have h := hTop x hxH
    by_cases hc : spokes G H x = 8
    · simp [w,a,hc,hMark x hxH hc]
    · by_cases hb : bareDegree G x = 10 <;> simp [w,a,hc,hb] <;> omega
  have hCost (x : Fin 67) (hx : x ∈ S) : a x ≤ 7 - spokes G H x := by
    have h := hGrade x (mem_inter.mp hx).2
    dsimp [a]
    split <;> omega
  have hSel : S.filter (fun x => spokes G H x = 8) = e.J ∩ e.marks := by
    ext x
    simp [S,marks,and_assoc]
  have hwSum : (∑ x ∈ S, w x) = e.markCount := by
    dsimp [w]
    rw [← sum_filter,hSel,sum_const,smul_eq_mul,mul_one]
    rfl
  have haSum : (∑ x ∈ S, a x) = t := by
    dsimp [a]
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib,hwSum,sum_add_distrib,sum_const,smul_eq_mul,haSum] at hSum
  have hRaw := ctx.raw_partition_bound e.J
  change e.raw ≤ 5 * (e.J \ H).card + ∑ x ∈ S, bareDegree G x at hRaw
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + S.card = e.J.card at hPart
  change (∑ x ∈ S, bareDegree G x) + e.markCount ≤ S.card * 9 + t at hSum
  change e.raw + e.markCount ≤ 5 * e.J.card + 4 * S.card + t ∧ t ≤ e.deficit
  refine ⟨by omega,?_⟩
  have hD := sum_le_sum hCost
  rw [haSum] at hD
  exact hD

#print axioms discounted_raw
#print axioms raw_with_grade_ten_count

end Erdos151.Order67.LocalEndpoint.Endpoint
