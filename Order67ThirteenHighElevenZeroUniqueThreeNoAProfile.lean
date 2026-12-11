import Order67ThirteenHighElevenZeroUniqueFourCenter
import Order67ThirteenHighElevenZeroUniqueThreeNoDSpoke

/-! Exact old-row grades when the three-spoke hub has no nine-seven spoke. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_zero_unique_three_no_old_A_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hNoA : ∀ x ∈ H.filter (Bare G p), bareDegree G x = 9 → spokes G H x ≠ 7) :
    let S := H.filter (Bare G p)
    (∑ x ∈ S, (7 - spokes G H x)) = 4 ∧
      (∑ x ∈ S, bareDegree G x) = 68 ∧
      ∀ x ∈ S, (bareDegree G x = 8 ∧ spokes G H x = 7) ∨
        (bareDegree G x = 9 ∧ spokes G H x = 6) ∨
        (bareDegree G x = 10 ∧ spokes G H x = 5) := by
  intro S
  have hBHigh : bareRow G p ∩ H = S := by ext x; simp [S,bareRow,and_comm]
  obtain ⟨hDelta,hRaw⟩ := rank_eleven_zero_grade_eleven_center_profile
    c hH hAlpha hZero hpH hp11 hBHigh
  unfold sevenDeficit at hDelta
  rw [hBHigh] at hDelta
  have hS8 : S.card = 8 := by
    have h := (bare_row_cut (G := G) (H := H) p).1
    rw [hBHigh] at h
    omega
  have hSp (x : Fin 67) (hx : x ∈ S) : spokes G H x ≤ 7 := by
    have hxH := (mem_filter.mp hx).1
    have hCap := c.spokesCap x hxH
    by_contra! hn
    have hEight : spokes G H x = 8 := by omega
    have hIso : x ∈ isolates G H := mem_filter.mpr ⟨hxH,hEight⟩
    have hPos := card_pos.mpr ⟨x,hIso⟩
    omega
  have hEach : ∀ x ∈ S, bareDegree G x ≤ 8 + (7 - spokes G H x) := by
    intro x hx
    obtain ⟨hxH,hpx⟩ := mem_filter.mp hx
    have hxCap := hUnique x hxH hpx.1.ne.symm
    by_cases h10 : bareDegree G x = 10
    · have hNo6 := rank_eleven_zero_unique_three_no_D_spoke
        c hH hAlpha hZero hpH hp11 hp3 hUnique hx h10
      have hPoint := rank_eleven_pointwise_raw_deficit_cap c hH hAlpha hxH
      omega
    · by_cases h9 : bareDegree G x = 9
      · have hn := hNoA x hx h9
        have hsp := hSp x hx
        omega
      · omega
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib,sum_const,smul_eq_mul,hS8] at hSum
  have hD4 : (∑ x ∈ S, (7 - spokes G H x)) = 4 := by omega
  have hB68 : (∑ x ∈ S, bareDegree G x) = 68 := by omega
  refine ⟨hD4,hB68,?_⟩
  intro x hx
  have hEq : bareDegree G x = 8 + (7 - spokes G H x) := by
    by_contra! hn
    have hStrict := sum_lt_sum hEach ⟨x,hx,by have := hEach x hx; omega⟩
    rw [sum_add_distrib,sum_const,smul_eq_mul,hS8,hD4,hB68] at hStrict
    omega
  have hSpX := hSp x hx
  obtain ⟨hxH,hpx⟩ := mem_filter.mp hx
  have hCap := hUnique x hxH hpx.1.ne.symm
  omega

#print axioms rank_eleven_zero_unique_three_no_old_A_profile

open Classical in
theorem rank_eleven_zero_unique_three_no_old_A_no_ten_count
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hNoA : ∀ x ∈ H.filter (Bare G p), bareDegree G x = 9 → spokes G H x ≠ 7)
    (hNoTen : ∀ x ∈ H.filter (Bare G p), bareDegree G x ≠ 10) :
    let S := H.filter (Bare G p)
    (S.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).card = 4 ∧
      (S.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card = 4 := by
  intro S
  obtain ⟨hDef,_,hTypes⟩ := rank_eleven_zero_unique_three_no_old_A_profile
    c hH hAlpha hZero hpH hp11 hp3 hUnique hNoA
  change (∑ x ∈ S, (7 - spokes G H x)) = 4 at hDef
  have hS8 : S.card = 8 := by
    obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
    rw [hr] at h
    change S.card + spokes G H p = bareDegree G p at h
    omega
  have hType (x : Fin 67) (hx : x ∈ S) :
      (bareDegree G x = 8 ∧ spokes G H x = 7) ∨ (bareDegree G x = 9 ∧ spokes G H x = 6) := by
    rcases hTypes x hx with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hNoTen x hx h.1).elim
  let T := fun x => bareDegree G x = 9 ∧ spokes G H x = 6
  let L := fun x => bareDegree G x = 8 ∧ spokes G H x = 7
  have hEach : (∑ x ∈ S, (7 - spokes G H x)) = ∑ x ∈ S, (if T x then 1 else 0) := by
    apply sum_congr rfl
    intro x hx
    rcases hType x hx with h | h <;> simp [T,h.1,h.2]
  rw [←sum_filter,sum_const,smul_eq_mul,mul_one] at hEach
  change (∑ x ∈ S, (7 - spokes G H x)) = (S.filter T).card at hEach
  have hL : S.filter (fun x => ¬ T x) = S.filter L := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx,hn⟩
      exact ⟨hx,(hType x hx).resolve_right hn⟩
    · rintro ⟨hx,hl⟩
      exact ⟨hx,fun ht => by have := hl.1; have := ht.1; omega⟩
  have hCard := card_filter_add_card_filter_not (s := S) T
  rw [hL] at hCard
  change (S.filter T).card + (S.filter L).card = S.card at hCard
  change (S.filter T).card = 4 ∧ (S.filter L).card = 4
  omega

#print axioms rank_eleven_zero_unique_three_no_old_A_no_ten_count
end Erdos151.Order67
