import Order67PEmptyEightBareSinglesDoubleExcess
import Order67PEmptyEightBareSinglesSingleExcess

/-! The adjacent-single-center case has no low excess at a mixed-leaf terminal. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
private theorem leaf_89_high_excess_low_cap
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u p q : Fin 67}
    (hJ : G.IsIndepSet J) (hEff : 84 ≤ effective G J)
    (huH : u ∈ H) (huJ : u ∉ J) (hp : p ∈ J ∩ H) (hup : Bare G u p)
    (hRet : bareContacts G (J \ H) u = 5)
    (hqH : q ∈ H) (hqu : q ≠ u) (hq3 : 3 ≤ bareContacts G (J ∩ H) q)
    (hRaw : (∑ x ∈ J, bareDegree G x) ≤ 89) :
    ∀ x ∉ H, bareContacts G J x ≤ 2 := by
  have hu6 : 6 ≤ bareContacts G J u := by
    let R := (J \ H).filter (Bare G u)
    have hSub : insert p R ⊆ J.filter (Bare G u) :=
      insert_subset (mem_filter.mpr ⟨(mem_inter.mp hp).1,hup⟩) (filter_subset_filter _ sdiff_subset)
    have h := card_le_card hSub
    rw [card_insert_of_notMem (fun he => (mem_sdiff.mp (mem_filter.mp he).1).2 (mem_inter.mp hp).2),
      show R.card = 5 from hRet] at h
    exact h
  have hqLe : bareContacts G (J ∩ H) q ≤ bareContacts G J q :=
    card_le_card (filter_subset_filter _ inter_subset_left)
  have hqJ : q ∉ J := by
    intro h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((J ∩ H).filter (Bare G q)).card from by
      change 0 < bareContacts G (J ∩ H) q
      omega)
    obtain ⟨⟨hxJ,_⟩,hqx⟩ := (mem_filter.mp hx).imp_left mem_inter.mp
    exact hJ h hxJ hqx.1.ne hqx.1
  intro x hxH
  by_cases hxJ : x ∈ J
  · have h0 : J.filter (Bare G x) = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
      hJ hxJ (mem_filter.mp hy).1 (mem_filter.mp hy).2.1.ne (mem_filter.mp hy).2.1
    simp [bareContacts,h0]
  · have hOutside : ({u,q,x} : Finset (Fin 67)) ⊆ univ \ J :=
      insert_subset (mem_sdiff.mpr ⟨mem_univ _,huJ⟩)
        (insert_subset (mem_sdiff.mpr ⟨mem_univ _,hqJ⟩)
          (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,hxJ⟩)))
    have hux : u ≠ x := fun he => hxH (he ▸ huH)
    have hqx : q ≠ x := fun he => hxH (he ▸ hqH)
    have hh := sum_le_sum_of_subset_of_nonneg (f := fun y => bareContacts G J y - 2) hOutside
      (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simp [hqu.symm,hux]),sum_pair hqx] at hh
    have he := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ v ∈ J, bareDegree G v) = effective G J + _ at he
    omega

open Classical in
theorem noP_eight_bare_singles_leaf_low_cap
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a b : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    (∀ u ∈ U, bareContacts G H u = 1) →
    (∀ u ∈ U, ∀ v ∈ U, ¬ Bare G u v) →
    a ∈ X → b ∈ X → Bare G a b → bareContacts G U a = 1 → bareContacts G U b = 1 →
    (∀ p ∈ X, p ≠ a → p ≠ b → bareContacts G U p = 2) →
    ∀ u ∈ U, ∀ p ∈ X, Bare G u p →
      ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ p ∈ J ∧ u ∉ J ∧
        J.card = 12 ∧ (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧
        ((J ∩ U).card = 5 ∨ (J ∩ U).card = 6) ∧
        (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
          (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + 10 ≤
          2 * (J ∩ U).card ∧
        (∀ x ∉ H, bareContacts G J x ≤ 2) ∧ 88 ≤ ∑ x ∈ J, bareDegree G x := by
  intro U X hOne hNoPair ha hb hab ha1 hb1 hD u hu p hp hup
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hp
  have hp8 : spokes G H p ≠ 8 := fun h => hpU (mem_filter.mpr ⟨hpH,h⟩)
  obtain ⟨hGrade,hGrade7⟩ := noP_eight_mixed_grade_caps hG hNo14 hH hLow hSpokes hAlpha hP hCount
    huH hu8 hpH hp8 hup.1
  obtain ⟨J,hJ,hLoc,hpJ,huJ,hn,ht,hr,hBudget,hRaw,hCases⟩ :=
    noP_eight_bare_mixed_leaf_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount huH hu8 hpH hp8 hup
  have hk : (J ∩ U).card = 5 ∨ (J ∩ U).card = 6 := hCases.imp And.left And.left
  refine ⟨J,hJ,hpJ,huJ,hn,ht,hr,hk,hBudget,?_,hRaw⟩
  have hLowCap (h : (∑ x ∈ J, bareDegree G x) ≤ 88) (x : Fin 67) (hx : x ∉ H) :
      bareContacts G J x ≤ 2 :=
    bare_mixed_local_twelve_no_excess_off_root hG hNo14 hJ hLoc hn huJ (mem_inter.mpr ⟨hpJ,hpH⟩)
      hup hr.ge h x (fun he => hx (he.symm ▸ huH))
  rcases hk with h5 | h6
  · have hDef := (noP_eight_mixed_five_saturates h5 hBudget).1
    have hType := noP_eight_mixed_five_selected_high_grades hLow hSpokes hGrade7 hn ht hRaw hDef
    apply hLowCap
    have hHi := sum_le_sum (s := J ∩ H) (g := fun _ => 9) (fun x hx => (hType x hx).1.le)
    have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => hLow x (mem_sdiff.mp hx).2)
    rw [sum_const,smul_eq_mul] at hHi hLo
    have hCards := card_sdiff_add_card_inter J H
    have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
    rw [sdiff_inter_self_left] at hSum
    omega
  · have hpJX : p ∈ J ∩ X := mem_inter.mpr ⟨hpJ,hp⟩
    obtain ⟨hJX,_,_,_⟩ := noP_eight_zero_pair_k6_rows hCount ht h6 hpJX
    have hSX : (J ∩ H) \ (J ∩ U) = J ∩ X := by ext x; simp [X,U]; tauto
    have hU9 (x : Fin 67) (hx : x ∈ H) (hx8 : spokes G H x = 8) : bareDegree G x ≤ 9 :=
      noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hx hx8
    have hBound := noP_eight_mixed_six_raw_add_selected_isolates_le_of_grade hLow
      (g := bareDegree G p) (by
        intro x hx
        change x ∈ (J ∩ H) \ (J ∩ U) at hx
        rw [hSX,hJX] at hx
        rw [mem_singleton.mp hx]) hU9 hn ht h6
    have hRaw' : (∑ x ∈ J, bareDegree G x) ≤ 79 + bareDegree G p := by omega
    by_cases h9 : bareDegree G p ≤ 9
    · exact hLowCap (by omega)
    have hp10 : bareDegree G p = 10 := by have := hGrade p hpH; omega
    have hp6 : spokes G H p ≤ 6 := by
      by_contra! h
      have he := hGrade7 p hpH h
      omega
    have hSmall :
        (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
          (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y -
            (if y ∈ U then 1 else 0))) ≤ 2 := by
      change (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y -
          (if y ∈ U then 1 else 0))) + 10 ≤ 2 * (J ∩ U).card at hBudget
      rw [h6] at hBudget
      omega
    have hHighExcess : ∃ q ∈ X, 3 ≤ bareContacts G (J ∩ H) q := by
      by_cases heA : p = a
      · subst p
        exact noP_eight_k6_single_ten_high_excess hCount hJ ht hOne hNoPair hu h6 hpJX hup
          hp10 hp6 ha1 hb hb1 hD hSmall
      · by_cases heB : p = b
        · subst p
          exact noP_eight_k6_single_ten_high_excess hCount hJ ht hOne hNoPair hu h6 hpJX hup
            hp10 hp6 hb1 ha ha1 (fun x hx hxb hxa => hD x hx hxa hxb) hSmall
        · exact noP_eight_k6_double_ten_high_excess hCount hJ ht hab hu h6 hpJX hp10 hp6
            (hD p hp heA heB) ha hb ha1 hb1 hD hSmall
    obtain ⟨q,hq,hq3⟩ := hHighExcess
    have hEff : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLoc hn
    exact leaf_89_high_excess_low_cap hJ hEff huH huJ (mem_inter.mpr ⟨hpJ,hpH⟩) hup hr
      (mem_sdiff.mp hq).1 (fun h => (mem_sdiff.mp hq).2 (h.symm ▸ hu)) hq3 (by omega)

#print axioms noP_eight_bare_singles_leaf_low_cap
end Erdos151.Order67.ThirteenHighThirteen
