import Order67PEmptyFourNoTwelve
import Order67PEmptyRawGradeBudget

/-! Exact local terminal profiles at a four-hub bare mixed edge. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_four_mixed_leaf_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H) (huv : Bare G u v) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ v ∈ J ∧ u ∉ J ∧
      ((J.card = 11 ∧ (J ∩ H).card = 5 ∧ bareContacts G (J \ H) u = 6 ∧
        (∀ x ∈ J ∩ U, bareDegree G x = 9) ∧
        (∀ x ∈ J ∩ X, (bareDegree G x = 10 ∧ spokes G H x = 7) ∨
          (bareDegree G x = 11 ∧ spokes G H x = 5)) ∧
        ((J ∩ X).filter (fun x => bareDegree G x = 11)).card + 1 = (J ∩ U).card ∧
        (∀ x ∈ (H \ J).erase u,
          bareContacts G (J ∩ H) x = if x ∈ U then 1 else 2) ∧
        (∀ x, x ≠ u → bareContacts G J x ≤ 2)) ∨
       (J.card = 12 ∧ (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧ (J ∩ U).card = 3 ∧
        (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) = 0)) := by
  intro U X
  have hMiss (y : Fin 67) (hy : y ∈ (lows H).filter (Bare G u)) : ¬ G.Adj v y :=
    fun h => huv.2 ⟨y,(mem_filter.mp hy).2.1.symm,h.symm⟩
  obtain ⟨J,hJ,hLoc,hvJ,huJ,h⟩ :=
    noP_four_missed_high_exact_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv hMiss
  refine ⟨J,hJ,hLoc,hvJ,huJ,?_⟩
  rcases h with ⟨hn,ht,hr,hB,hBudget⟩ | h
  swap
  · exact Or.inr h
  let S := J ∩ H
  let k := (J ∩ U).card
  let d := ∑ x ∈ S, (7 - spokes G H x)
  let B := ∑ x ∈ J, bareDegree G x
  let W := (H \ J).erase u
  let q (x : Fin 67) := 2 - bareContacts G S x - (if x ∈ U then 1 else 0)
  have hB79 : 79 ≤ B := by change (if Bare G u v then 79 else 78) ≤ B at hB; simpa [huv] using hB
  change S.card = 5 at ht
  change d + 2 ≤ 2 * k at hBudget
  have hEach (x : Fin 67) (hx : x ∈ S) :
      2 * bareDegree G x + 2 * (if x ∈ U then 1 else 0) ≤ 20 + (7 - spokes G H x) := by
    have hxH := (mem_inter.mp hx).2
    have h17 := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP hxH
    by_cases hxU : x ∈ U
    · have hx8 : spokes G H x = 8 := (mem_filter.mp hxU).2
      rw [if_pos hxU]
      omega
    · have h13 := noP_bare_grade_ne_thirteen hG hNo14 hH hLow hSpokes hAlpha hP hxH
      have h12 := noP_four_bare_grade_ne_twelve hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH
      have hLe := (bare_degree_le_independence_number G x).trans_eq hAlpha
      rw [if_neg hxU,mul_zero,add_zero]
      by_cases h11 : bareDegree G x = 11
      · have h6 : spokes G H x ≠ 6 := fun h =>
          noP_four_no_eleven_six hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH h h11
        omega
      · omega
  have hSel : S.filter (fun x => x ∈ U) = J ∩ U := by
    ext x
    simp only [S,U,mem_inter,mem_filter]
    tauto
  have hs := sum_le_sum hEach
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←sum_filter,hSel,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hs
  change 2 * (∑ x ∈ S, bareDegree G x) + 2 * k ≤ S.card * 20 + d at hs
  have hL := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hL
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
  change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  have hBexact : B = 79 := by omega
  have hDexact : d + 2 = 2 * k := by omega
  have hEq : (∑ x ∈ S, (2 * bareDegree G x + 2 * (if x ∈ U then 1 else 0))) =
      ∑ x ∈ S, (20 + (7 - spokes G H x)) := by
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←sum_filter,hSel,
      sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one]
    change 2 * (∑ x ∈ S, bareDegree G x) + 2 * k = S.card * 20 + d
    omega
  have hPoint := (sum_eq_sum_iff_of_le hEach).mp hEq
  have hU9 (x : Fin 67) (hx : x ∈ J ∩ U) : bareDegree G x = 9 := by
    obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
    have hh := hPoint x (mem_inter.mpr ⟨hxJ,hxH⟩)
    change spokes G H x = 8 at hx8
    simp [hxU,hx8] at hh
    omega
  have hXType (x : Fin 67) (hx : x ∈ J ∩ X) :
      (bareDegree G x = 10 ∧ spokes G H x = 7) ∨
      (bareDegree G x = 11 ∧ spokes G H x = 5) := by
    obtain ⟨hxJ,hxH,hxU⟩ := (mem_inter.mp hx).imp_right mem_sdiff.mp
    have hh := hPoint x (mem_inter.mpr ⟨hxJ,hxH⟩)
    rw [if_neg hxU,mul_zero,add_zero] at hh
    have h12 := noP_four_bare_grade_ne_twelve hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH
    have h13 := noP_bare_grade_ne_thirteen hG hNo14 hH hLow hSpokes hAlpha hP hxH
    have hLe := (bare_degree_le_independence_number G x).trans_eq hAlpha
    have hxS := hSpokes x hxH
    have hn8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
    omega
  have hCountD : ((J ∩ X).filter (fun x => bareDegree G x = 11)).card + 1 = k := by
    have hDef (x : Fin 67) (hx : x ∈ S) :
        7 - spokes G H x = if x ∈ X ∧ bareDegree G x = 11 then 2 else 0 := by
      obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
      by_cases hxU : x ∈ U
      · have hx8 : spokes G H x = 8 := (mem_filter.mp hxU).2
        have hnX : x ∉ X := fun h => (mem_sdiff.mp h).2 hxU
        simp [hx8,hnX]
      · have hxX : x ∈ X := mem_sdiff.mpr ⟨hxH,hxU⟩
        rcases hXType x (mem_inter.mpr ⟨hxJ,hxX⟩) with ⟨hb,hc⟩ | ⟨hb,hc⟩ <;>
          simp [hxX,hb,hc]
    have hh := sum_congr (s₁ := S) rfl hDef
    have he : S.filter (fun x => x ∈ X ∧ bareDegree G x = 11) =
        (J ∩ X).filter (fun x => bareDegree G x = 11) := by
      ext x
      simp only [S,X,mem_filter,mem_sdiff,mem_inter]
      tauto
    rw [←sum_filter,he,sum_const,smul_eq_mul] at hh
    change d = _ at hh
    omega
  have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLoc hn
  have hRoot : 7 ≤ bareContacts G J u := by
    have hSub : insert v ((J \ H).filter (Bare G u)) ⊆ J.filter (Bare G u) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨hvJ,huv⟩
      · obtain ⟨hxJH,hux⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨(mem_sdiff.mp hxJH).1,hux⟩
    have hh := card_le_card hSub
    rw [card_insert_of_notMem (fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hv)] at hh
    change bareContacts G (J \ H) u + 1 ≤ bareContacts G J u at hh
    omega
  have hOff (x : Fin 67) (hx : x ≠ u) : bareContacts G J x ≤ 2 := by
    by_cases hxJ : x ∈ J
    · have he : J.filter (Bare G x) = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
        hJ hxJ (mem_filter.mp hy).1 (mem_filter.mp hy).2.1.ne (mem_filter.mp hy).2.1
      change (J.filter (Bare G x)).card ≤ 2
      simp [he]
    · have hh := effective_sum_add_two_excess_le_bare_sum hJ huJ hxJ hx.symm
      change effective G J + (bareContacts G J u - 2) + (bareContacts G J x - 2) ≤ B at hh
      omega
  refine Or.inl ⟨hn,ht,hr,hU9,hXType,hCountD,?_,hOff⟩
  intro x hx
  have hMark := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes hAlpha hP hJ hu huJ hf
  change 74 + U.card + bareContacts G (J \ H) u + d + bareRemainingExcess G H J u +
      (∑ y ∈ W, q y) ≤ 5 * J.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * k at hMark
  rw [show U.card = 4 from hCount,if_pos hu8] at hMark
  have hOne := single_le_sum (s := W) (f := q) (fun _ _ => Nat.zero_le _) hx
  have hxne := (mem_erase.mp hx).1
  have hMono : bareContacts G S x ≤ bareContacts G J x :=
    card_le_card (filter_subset_filter _ inter_subset_left)
  change 2 - bareContacts G S x - (if x ∈ U then 1 else 0) ≤ _ at hOne
  by_cases hxU : x ∈ U
  · have hCap := noP_eight_spoke_high_contacts_le_one hG hNo14 hH hLow hSpokes hAlpha hP
      (mem_filter.mp hxU).1 (mem_filter.mp hxU).2
    have hSH : bareContacts G S x ≤ bareContacts G H x :=
      card_le_card (filter_subset_filter _ inter_subset_right)
    change bareContacts G S x = if x ∈ U then 1 else 2
    rw [if_pos hxU] at hOne ⊢
    omega
  · have hCap := hOff x hxne
    change bareContacts G S x = if x ∈ U then 1 else 2
    rw [if_neg hxU,tsub_zero] at hOne
    rw [if_neg hxU]
    omega

#print axioms noP_four_mixed_leaf_terminal
end Erdos151.Order67.ThirteenHighThirteen
