import Order67FourMarkedRanksFoundation
import Order67FiveMarkedRanksBudget
import Order67FourMarkedRanksRaw
import Order67PEmptyFourMaximum


/-! Exact widths and hub counts at near-spoke local terminals. -/

namespace Erdos151.Order67.FourMarkedRanks

open ThirteenHighThirteen FiveMarkedRanks
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem four_isolated_near_terminal
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    (hu : u ∈ H) (hu8 : spokes G H u = 8) (huJ : u ∉ J)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hn : 9 ≤ J.card)
    (ht : (J ∩ H).card + 16 ≤ 2 * J.card)
    (hr : 16 ≤ J.card + bareContacts G (J \ H) u) :
    let k := (J ∩ H.filter fun y => spokes G H y = 8).card
    let d := ∑ x ∈ J ∩ H, (7 - spokes G H x)
    let B := ∑ x ∈ J, bareDegree G x
    (J ∩ H).card + 16 = 2 * J.card ∧
      ((J.card = 10 ∧ k = 1 ∧ d ≤ 4 ∧ 67 ≤ B) ∨
       (J.card = 11 ∧ ((k = 2 ∧ d ≤ 2) ∨ (k = 3 ∧ d ≤ 5)) ∧ 77 ≤ B) ∨
       (J.card = 12 ∧ k = 3 ∧ d ≤ 1 ∧ 86 ≤ B)) := by
  intro k d B
  let U := H.filter fun y => spokes G H y = 8
  let S := J ∩ H
  let r := bareContacts G (J \ H) u
  have hU4 : U.card = 4 := hCount
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hk3 : k ≤ 3 := by
    have hsub : J ∩ U ⊆ U.erase u := fun x hx =>
      mem_erase.mpr ⟨fun he => huJ (he ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
    have hh := card_le_card hsub
    rw [card_erase_of_mem huU,hU4] at hh
    exact hh
  have hNoMixed (a : Fin 67) (ha : a ∈ H) (ha8 : spokes G H a = 8)
      (x : Fin 67) (hx : x ∈ H) (_ : spokes G H x ≠ 8) : ¬ Bare G a x :=
    fun h => hIso a ha ha8 x hx h.1
  have hGrade (x : Fin 67) (hx : x ∈ H) : bareDegree G x ≤ 10 := by
    have h11 := four_no_mixed_no_eleven hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoMixed hx
    have h12 := four_bare_grade_ne_twelve hG hNo14 hH hLow hSpokes hAlpha hP hCount hx
    have h13 := bare_grade_ne_thirteen hG hNo14 hH hLow hSpokes hAlpha hP hx
    have hh := (bare_degree_le_independence_number G x).trans (show G.indepNum ≤ 13 by rcases hAlpha with h | h <;> omega)
    omega
  have hU8 (x : Fin 67) (hx : x ∈ U) : bareDegree G x = 8 := by
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hx
    have he : H.filter (Bare G x) = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
      hIso x hxH hx8 y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1
    have hzero : bareContacts G H x = 0 := by
      change (H.filter (Bare G x)).card = 0
      rw [he,card_empty]
    obtain ⟨hc,hh⟩ := bare_row_cut (G := G) (H := H) x
    change spokes G H x = 8 at hx8
    omega
  have hEach (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x + (if x ∈ U then 2 else 0) ≤ 10 := by
    by_cases hxU : x ∈ U
    · simp [hxU,hU8 x hxU]
    · simpa [hxU] using hGrade x (mem_inter.mp hx).2
  have hSel : S.filter (fun x => x ∈ U) = J ∩ U := by
    ext x
    simp only [S,U,mem_filter,mem_inter]
    tauto
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib,←sum_filter,hSel,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hSum
  change (∑ x ∈ S, bareDegree G x) + k * 2 ≤ S.card * 10 at hSum
  have hL := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hL
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
  change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  have hPlain : B + 2 * k ≤ 5 * J.card + 5 * S.card := by omega
  have hRaw := four_isolated_double_raw_budget (I := J) hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso
  change 2 * B + 2 * k ≤ 10 * J.card + 8 * S.card + d at hRaw
  have hMark (f : ℕ) (hf : f ≤ effective G J) : f + r + d ≤ 5 * J.card + 20 + 3 * k := by
    have hh := isolated_marked_budget_by_count hG hNo14 hH hLow hSpokes hAlpha hP hIso hJ hu huJ
    change effective G J + r + d ≤ 5 * J.card + 2 * (13 - U.card) + 3 * k +
      (if spokes G H u = 8 then 2 else 0) at hh
    rw [hU4,if_pos hu8] at hh
    omega
  have hCenter := effective_add_center_excess_le_raw (H := H) hJ huJ
  change effective G J + (r - 2) ≤ B at hCenter
  have hTop := hJ.card_le_indepNum.trans (show G.indepNum ≤ 13 by rcases hAlpha with h | h <;> omega)
  change S.card + 16 ≤ 2 * J.card at ht
  change 16 ≤ J.card + r at hr
  have hRank : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  change S.card + 16 = 2 * J.card ∧ _
  rcases hRank with h | h | h | h | h
  · have hf : 52 ≤ effective G J := effective_floor_at_local_nine hG hNo14 hJ hLocal h
    omega
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal h
    have hm := hMark 63 hf
    refine ⟨?_,Or.inl ⟨h,?_,?_,?_⟩⟩ <;> omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    have hm := hMark 74 hf
    refine ⟨?_,Or.inr (Or.inl ⟨h,?_,?_⟩)⟩ <;> omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    have hm := hMark 84 hf
    refine ⟨?_,Or.inr (Or.inr ⟨h,?_,?_,?_⟩)⟩ <;> omega
  · obtain ⟨hUJ,_,_,_⟩ := four_hubs_maximum_equality hG hNo14 hH hLow hSpokes hAlpha hP hCount hJ h
    exact (huJ (hUJ huU)).elim

#print axioms four_isolated_near_terminal
end Erdos151.Order67.FourMarkedRanks