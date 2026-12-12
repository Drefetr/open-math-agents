import Order67ThirteenHighTwelveFourMarkTightContacts
import Order67ThirteenHighTwelveAfterIsolationGradeSums

/-! The residual selected nonmark has seven spokes in the tight profile. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

theorem four_marks_ten_residual_seven
    (ctx : ManyHigh.Context G H) (h : Conclusion G H)
    (hGrade : ∀ z ∈ H, bareDegree G z ≤ 9 + (7 - spokes G H z))
    (hTop : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hNoTenSix : ∀ z ∈ H, bareDegree G z = 10 → spokes G H z ≠ 6)
    (e : LocalEndpoint.Endpoint G H I) (hn : e.J.card = 10) (hw : e.width = 4)
    (hk : e.markCount = 1) (hr : e.raw = 67) (hd : e.deficit ≤ 4)
    (z : Fin 67) (hz : z ∈ e.J ∩ H) (hz10 : bareDegree G z ≠ 10)
    (hz8 : spokes G H z ≠ 8) : spokes G H z = 7 := by
  obtain ⟨hTwo,hDef,hSpokes⟩ := four_marks_ten_profile_two_grade_tens ctx h hGrade hTop hNoTenSix e hn hw hk hr hd
  let S := e.J ∩ H
  let T := S.filter fun x => bareDegree G x = 10
  have hzT : z ∉ T := by simp [T,hz10]
  have hSub : insert z T ⊆ S := insert_subset hz (filter_subset _ _)
  have hSum := sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _)
    (f := fun x => 7 - spokes G H x)
  rw [sum_insert hzT] at hSum
  have hEach (x : Fin 67) (hx : x ∈ T) : 2 ≤ 7 - spokes G H x := by
    have hs := hSpokes x hx
    omega
  have hTSum := sum_le_sum hEach
  have hTc : T.card = 2 := hTwo
  have hConst : (∑ _x ∈ T, (2 : ℕ)) = 4 := by simp [hTc]
  rw [hConst] at hTSum
  change (7 - spokes G H z) + (∑ x ∈ T, (7 - spokes G H x)) ≤ e.deficit at hSum
  have hCap := ctx.spokesCap z (mem_inter.mp hz).2
  omega

#print axioms four_marks_ten_residual_seven
end Erdos151.Order67.AfterIsolation

/-! Equality case of the grade-ten count raw bound. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

theorem raw_grade_ten_count_equality
    (ctx : ManyHigh.Context G H)
    (hMark : ∀ x ∈ H, spokes G H x = 8 → bareDegree G x = 8)
    (hTop : ∀ x ∈ H, bareDegree G x ≤ 10)
    (e : LocalEndpoint.Endpoint G H I)
    (hEq : e.raw + e.markCount = 5 * e.J.card + 4 * e.width +
      ((e.J ∩ H).filter fun x => bareDegree G x = 10).card) :
    (∀ x ∈ e.J \ H, bareDegree G x = 5) ∧
    ∀ x ∈ e.J ∩ H, bareDegree G x + (if spokes G H x = 8 then 1 else 0) =
      9 + (if bareDegree G x = 10 then 1 else 0) := by
  let S := e.J ∩ H
  let L := e.J \ H
  let w (x : Fin 67) := if spokes G H x = 8 then 1 else 0
  let a (x : Fin 67) := if bareDegree G x = 10 then 1 else 0
  have hLow (x : Fin 67) (hx : x ∈ L) : bareDegree G x ≤ 5 :=
    ctx.lowGrade x (mem_sdiff.mp hx).2
  have hHigh (x : Fin 67) (hx : x ∈ S) : bareDegree G x + w x ≤ 9 + a x := by
    have hxH := (mem_inter.mp hx).2
    have ht := hTop x hxH
    by_cases hc : spokes G H x = 8
    · simp [w,a,hc,hMark x hxH hc]
    · by_cases hb : bareDegree G x = 10 <;> simp [w,a,hc,hb] <;> omega
  have hL := sum_le_sum hLow
  have hS := sum_le_sum hHigh
  have hFilter : S.filter (fun x => spokes G H x = 8) = e.J ∩ e.marks := by
    ext x
    simp [S,LocalEndpoint.Endpoint.marks,and_assoc]
  have hwSum : (∑ x ∈ S, w x) = e.markCount := by
    dsimp [w]
    rw [← sum_filter,hFilter,sum_const,smul_eq_mul,mul_one]
    rfl
  have haSum : (∑ x ∈ S, a x) = ((e.J ∩ H).filter fun x => bareDegree G x = 10).card := by
    dsimp [a]
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  have hPart := card_sdiff_add_card_inter e.J H
  change L.card + e.width = e.J.card at hPart
  have hRaw := sum_sdiff (f := bareDegree G) (show S ⊆ e.J from inter_subset_left)
  rw [show S = e.J ∩ H from rfl,sdiff_inter_self_left] at hRaw
  change (∑ x ∈ L, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = e.raw at hRaw
  have hLs : (∑ _x ∈ L, (5 : ℕ)) = 5 * L.card := by simp [Nat.mul_comm]
  have hSs : (∑ x ∈ S, (9 + a x)) = 9 * e.width +
      ((e.J ∩ H).filter fun x => bareDegree G x = 10).card := by
    rw [sum_add_distrib,sum_const,smul_eq_mul,haSum]
    simp [S,LocalEndpoint.Endpoint.width,Nat.mul_comm]
  have hLExact : (∑ x ∈ L, bareDegree G x) = ∑ _x ∈ L, (5 : ℕ) := by
    rw [hLs] at hL ⊢
    rw [sum_add_distrib,hwSum,hSs] at hS
    omega
  have hSExact : (∑ x ∈ S, (bareDegree G x + w x)) = ∑ x ∈ S, (9 + a x) := by
    rw [hLs] at hLExact
    rw [sum_add_distrib,hwSum,hSs] at hS ⊢
    omega
  exact ⟨(sum_eq_sum_iff_of_le hLow).mp hLExact,(sum_eq_sum_iff_of_le hHigh).mp hSExact⟩

#print axioms raw_grade_ten_count_equality
end Erdos151.Order67.AfterIsolation

/-! Tight four-mark rows have grade-five lows and a grade-nine residual high. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

theorem four_marks_ten_grade_row_exact
    (ctx : ManyHigh.Context G H) (h : Conclusion G H)
    (hGrade : ∀ z ∈ H, bareDegree G z ≤ 9 + (7 - spokes G H z))
    (hTop : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hNoTenSix : ∀ z ∈ H, bareDegree G z = 10 → spokes G H z ≠ 6)
    (e : LocalEndpoint.Endpoint G H I) (hn : e.J.card = 10) (hw : e.width = 4)
    (hk : e.markCount = 1) (hr : e.raw = 67) (hd : e.deficit ≤ 4) :
    (∀ z ∈ e.J \ H, bareDegree G z = 5) ∧
    (∀ z ∈ e.J ∩ H, bareDegree G z ≠ 10 → spokes G H z ≠ 8 →
       bareDegree G z = 9 ∧ spokes G H z = 7) := by
  obtain ⟨hTwo,_,_⟩ := four_marks_ten_profile_two_grade_tens ctx h hGrade hTop hNoTenSix e hn hw hk hr hd
  have hEq : e.raw + e.markCount = 5 * e.J.card + 4 * e.width +
      ((e.J ∩ H).filter fun x => bareDegree G x = 10).card := by omega
  obtain ⟨hLow,hHigh⟩ := raw_grade_ten_count_equality ctx (marked_grade h) hTop e hEq
  refine ⟨hLow,?_⟩
  intro z hz hz10 hz8
  have hh := hHigh z hz
  have hs := four_marks_ten_residual_seven ctx h hGrade hTop hNoTenSix e hn hw hk hr hd z hz hz10 hz8
  simp [hz10,hz8] at hh
  exact ⟨hh,hs⟩

#print axioms four_marks_ten_grade_row_exact
end Erdos151.Order67.AfterIsolation
