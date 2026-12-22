import Order67ThirteenHighTwelveNoPEightMixedRegular
import Order67PEmptyLowPuritySuccessors

/-! A five-mark terminal has no shortages and pays all excess at its named high. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)
open ThirteenHighThirteen (raw_sum_ge_floor_add_center_excess)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}

open Classical in
theorem raw_sum_lower (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hAlpha : G.indepNum = 12) (hpH : p ∈ H) (hup : Bare G u p) :
    88 ≤ ∑ x ∈ K.anchors, bareDegree G x := by
  have hFloor := effective_floor_at_local_twelve ctx.fourFree ctx.no14 K.indep
    (ordinary_local_of_maximum_independent K.indep (K.card.trans hAlpha.symm)) K.card
  have hRaw := raw_sum_ge_floor_add_center_excess K.indep K.root_omitted hFloor
  have hpHit : 0 < bareContacts G (K.anchors ∩ H) u := card_pos.mpr
    ⟨p,mem_filter.mpr ⟨mem_inter.mpr ⟨K.center_selected,hpH⟩,hup⟩⟩
  have h := bareContacts_partition (G := G) (I := K.anchors) (H := H) u
  rw [K.retained] at h
  omega

open Classical in
theorem five_spokes_and_columns (K : EightMixedProbe G H u p)
    (hFive : (K.anchors ∩ H.filter (fun x => spokes G H x = 8)).card = 5) :
    let U := H.filter fun x => spokes G H x = 8
    (∀ x ∈ K.anchors ∩ H, 7 ≤ spokes G H x) ∧
      (∀ y ∈ (H \ K.anchors).erase u, (if y ∈ U then 1 else 2) ≤ bareContacts G (K.anchors ∩ H) y) := by
  intro U
  let S := K.anchors ∩ H
  let O := (H \ K.anchors).erase u
  let q (y : Fin 67) := 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hBudget := K.budget
  dsimp only at hBudget
  change 10 + δ + _ + (∑ y ∈ O, q y) ≤ 2 * (K.anchors ∩ U).card at hBudget
  rw [show (K.anchors ∩ U).card = 5 from hFive] at hBudget
  have hShort : (∑ y ∈ O, q y) = 0 := by omega
  constructor
  · intro x hx
    have h := single_le_sum (s := S) (f := fun z => 7 - spokes G H z) (fun _ _ => Nat.zero_le _) hx
    change _ ≤ δ at h
    omega
  · intro y hy
    have h := single_le_sum (s := O) (f := q) (fun _ _ => Nat.zero_le _) hy
    have hq : q y = 0 := by omega
    by_cases hyU : y ∈ U
    · simp only [q,if_pos hyU] at hq
      simp only [if_pos hyU]
      change 1 ≤ bareContacts G S y
      omega
    · simp only [q,if_neg hyU,Nat.sub_zero] at hq
      simp only [if_neg hyU]
      change 2 ≤ bareContacts G S y
      omega

#print axioms raw_sum_lower
#print axioms five_spokes_and_columns

open Classical in
theorem grade_nine_terminal (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hAlpha : G.indepNum = 12) (hpH : p ∈ H) (hup : Bare G u p)
    (hGrade : ∀ x ∈ K.anchors ∩ H, bareDegree G x ≤ 9) :
    (∀ x ∈ K.anchors ∩ H, bareDegree G x = 9) ∧ (∀ y ≠ u, bareContacts G K.anchors y ≤ 2) := by
  let J := K.anchors
  let S := J ∩ H
  let E := univ \ J
  let f (q : Fin 67) := bareContacts G J q - 2
  have hB : (∑ x ∈ S, bareDegree G x) ≤ 63 := by
    have h := sum_le_sum (s := S) (g := fun _ => 9) hGrade
    simpa [show S.card = 7 from K.width] using h
  have hM := (card_sdiff_add_card_inter J H).trans K.card
  change (J \ H).card + S.card = 12 at hM
  have hS7 : S.card = 7 := K.width
  have hRaw := ctx.raw_partition_bound J
  change (∑ x ∈ J, bareDegree G x) ≤ 5 * (J \ H).card + ∑ x ∈ S, bareDegree G x at hRaw
  have hLow := K.raw_sum_lower ctx hAlpha hpH hup
  change 88 ≤ ∑ x ∈ J, bareDegree G x at hLow
  have hEq : (∑ x ∈ S, bareDegree G x) = ∑ _x ∈ S, (9 : ℕ) := by
    rw [sum_const,smul_eq_mul,hS7]
    omega
  refine ⟨(sum_eq_sum_iff_of_le hGrade).mp hEq,?_⟩
  have hF := effective_floor_at_local_twelve ctx.fourFree ctx.no14 K.indep
    (ordinary_local_of_maximum_independent K.indep (K.card.trans hAlpha.symm)) K.card
  have hRawEq := bareDegree_sum_eq_effective_add_excess K.indep
  change (∑ x ∈ J, bareDegree G x) = effective G J + (∑ q ∈ E, f q) at hRawEq
  have h6 : 6 ≤ bareContacts G J u := by
    have hP := bareContacts_partition (G := G) (I := J) (H := H) u
    have hR : bareContacts G (J \ H) u = 5 := K.retained
    have hHit : 0 < bareContacts G (J ∩ H) u := card_pos.mpr
      ⟨p,mem_filter.mpr ⟨mem_inter.mpr ⟨K.center_selected,hpH⟩,hup⟩⟩
    omega
  have huE : u ∈ E := mem_sdiff.mpr ⟨mem_univ _,K.root_omitted⟩
  have hTerm := single_le_sum (s := E) (f := f) (fun _ _ => Nat.zero_le _) huE
  have hAll : (∑ y ∈ E, f y) = f u := by
    have hu4 : 4 ≤ f u := by dsimp [f]; omega
    change 84 ≤ effective G J at hF
    omega
  intro y hy
  by_cases hyJ : y ∈ J
  · have hEmpty : J.filter (Bare G y) = ∅ := filter_eq_empty_iff.mpr
      (fun t ht hyt => K.indep hyJ ht hyt.1.ne hyt.1)
    change (J.filter (Bare G y)).card ≤ 2
    rw [hEmpty,card_empty]
    decide
  · exact bareContacts_le_two_of_concentrated_excess K.root_omitted hyJ hy hAll

open Classical in
theorem five_terminal_grade (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8) (hpH : p ∈ H) (hup : Bare G u p)
    (hFive : (K.anchors ∩ H.filter (fun x => spokes G H x = 8)).card = 5) :
    (∀ x ∈ K.anchors ∩ H, bareDegree G x = 9) ∧ (∀ y ≠ u, bareContacts G K.anchors y ≤ 2) := by
  apply K.grade_nine_terminal ctx hAlpha hpH hup
  intro x hx
  have hxH := (mem_inter.mp hx).2
  have hxSp := ctx.spokesCap x hxH
  have hxLo := (K.five_spokes_and_columns hFive).1 x hx
  have hxB := rank_twelve_no_p_eight_mark_grade_le_ten ctx hH hAlpha hP h8 hxH
  have hEnv := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hxH
  have hxNo (h : bareDegree G x = 10) : spokes G H x ≠ 7 :=
    rank_twelve_no_p_large_excludes_ten_seven ctx hH hAlpha hP h8.ge hxH h
  omega

#print axioms five_terminal_grade
end Erdos151.Order67.EightMixedProbe
