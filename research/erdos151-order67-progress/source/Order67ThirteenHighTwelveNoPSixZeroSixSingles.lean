import Order67ThirteenHighTwelveNoPSixZeroLeafProfiles
import Order67ThirteenHighTwelveNoPSixZeroLeafGrades
import Order67PEmptyConeTerminal

/-! Six single-leaf centers force an inactive high into every mixed terminal. -/

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_six_zero_no_six_single_leaf_centers
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hNoException : ∀ x ∈ H, spokes G H x = 8 → bareContacts G H x = 1) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    (X.filter (fun p => bareContacts G U p = 1)).card ≠ 6 := by
  intro U X hSix
  let A := X.filter fun p => bareContacts G U p = 1
  let D := X \ A
  have hA6 : A.card = 6 := hSix
  have hU6 : U.card = 6 := hCount
  have hX7 : X.card = 7 := by
    change (H \ U).card = 7
    rw [card_sdiff_of_subset (filter_subset _ _),hH,hU6]
  have hD1 : D.card = 1 := by
    change (X \ A).card = 1
    rw [card_sdiff_of_subset (filter_subset _ _),hX7,hA6]
  obtain ⟨q,hq⟩ := card_eq_one.mp hD1
  have hqD : q ∈ D := hq.symm ▸ mem_singleton_self q
  obtain ⟨hqX,hqA⟩ := mem_sdiff.mp hqD
  obtain ⟨hqH,hqU⟩ := mem_sdiff.mp hqX
  have ⟨hUI,hUone,hCap,hCases⟩ := rank_twelve_no_p_six_zero_exception_leaf_profiles ctx hH hAlpha hP hCount hNoException
  let A2 := X.filter fun p => bareContacts G U p = 2
  have hD0 : A2.card = 0 := by
    change (A.card = 6 ∧ A2.card = 0) ∨ (A.card = 4 ∧ A2.card = 1) ∨
      (A.card = 2 ∧ A2.card = 2) ∨ (A.card = 0 ∧ A2.card = 3) at hCases
    omega
  have hqZero : bareContacts G U q = 0 := by
    have hNo1 : bareContacts G U q ≠ 1 := fun he => hqA (mem_filter.mpr ⟨hqX,he⟩)
    have hNo2 : bareContacts G U q ≠ 2 := by
      intro he
      have hq2 : q ∈ A2 := mem_filter.mpr ⟨hqX,he⟩
      have hPos := card_pos.mpr ⟨q,hq2⟩
      omega
    have h2 : bareContacts G U q ≤ 2 := hCap q hqX
    omega
  have hSymm {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨z,hyz,hxz⟩ => h.2 ⟨z,hxz,hyz⟩⟩
  have hAterm (p : Fin 67) (hp : p ∈ A) :
      ∃ (u : Fin 67) (J : Finset (Fin 67)), u ∈ U ∧ Bare G u p ∧
        G.IsIndepSet J ∧ OrdinaryLocal G J ∧ p ∈ J ∧ q ∈ J ∧ u ∉ J ∧
        J.card = 12 ∧ (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧
        ((J ∩ U).card = 4 ∨ (J ∩ U).card = 5) ∧
        (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
          (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + 8
          ≤ 2 * (J ∩ U).card := by
    obtain ⟨hpX,hp1⟩ := mem_filter.mp hp
    obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hpX
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < bareContacts G U p by omega)
    obtain ⟨huU,hpu⟩ := mem_filter.mp hu
    obtain ⟨huH,hu8⟩ := mem_filter.mp huU
    obtain ⟨J,hJ,hL,hpJ,huJ,hn,ht,hr,hk,hBudget⟩ :=
      rank_twelve_no_p_six_bare_edge_terminal_budget ctx hH hAlpha hP hCount huH hu8 hpH (hSymm hpu)
    refine ⟨u,J,huU,hSymm hpu,hJ,hL,hpJ,?_,huJ,hn,ht,hr,hk,hBudget⟩
    by_contra hqJ
    let T := J ∩ X
    have hTA : T ⊆ A := by
      intro x hx
      obtain ⟨hxJ,hxX⟩ := mem_inter.mp hx
      by_contra hxA
      have hxD : x ∈ D := mem_sdiff.mpr ⟨hxX,hxA⟩
      rw [hq] at hxD
      exact hqJ (mem_singleton.mp hxD ▸ hxJ)
    have hSum : (∑ x ∈ T, bareContacts G U x) = T.card := by
      rw [sum_congr rfl (fun x hx => (mem_filter.mp (hTA hx)).2),sum_const,smul_eq_mul,mul_one]
    rw [sum_bareContacts_comm T U] at hSum
    have hEach (x : Fin 67) (hx : x ∈ U \ J) : bareContacts G T x ≤ 1 := by
      have hh : bareContacts G T x ≤ bareContacts G X x :=
        card_le_card (filter_subset_filter _ inter_subset_right)
      exact hh.trans (hUone x (mem_sdiff.mp hx).1).le
    have hZero (x : Fin 67) (hx : x ∈ U ∩ J) : bareContacts G T x = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hyT,hxy⟩ := mem_filter.mp hy
      exact hJ (mem_inter.mp hx).2 (mem_inter.mp hyT).1 hxy.1.ne hxy.1
    have hCountT := sum_le_sum hEach
    rw [sum_const,smul_eq_mul,mul_one] at hCountT
    have hSumCut := sum_sdiff (f := fun x => bareContacts G T x) (show U ∩ J ⊆ U from inter_subset_left)
    rw [sdiff_inter_self_left,sum_eq_zero hZero,add_zero,hSum] at hSumCut
    have hUcut := card_sdiff_add_card_inter U J
    rw [inter_comm U J,hU6] at hUcut
    have hTcut := card_sdiff_add_card_inter (J ∩ H) U
    have hEq : J ∩ H ∩ U = J ∩ U := by
      ext x
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_filter.mp h.2).1⟩,h.2⟩⟩
    have hDiff : (J ∩ H) \ U = T := by ext x; simp [T,X,and_assoc]
    rw [hEq,hDiff,ht] at hTcut
    omega
  have hNoHigh (x : Fin 67) (hxH : x ∈ H) : ¬ Bare G q x := by
    intro hqx
    by_cases hxU : x ∈ U
    · have hh : 0 < bareContacts G U q := card_pos.mpr ⟨x,mem_filter.mpr ⟨hxU,hqx⟩⟩
      omega
    have hxX : x ∈ X := mem_sdiff.mpr ⟨hxH,hxU⟩
    have hxA : x ∈ A := by
      by_contra h
      have hxD : x ∈ D := mem_sdiff.mpr ⟨hxX,h⟩
      rw [hq] at hxD
      exact hqx.1.ne (mem_singleton.mp hxD).symm
    obtain ⟨u,J,_,_,hJ,_,hxJ,hqJ,_⟩ := hAterm x hxA
    exact hJ hqJ hxJ hqx.1.ne hqx.1
  have hq7 : bareDegree G q ≤ 7 := by
    have hQ : bareContacts G H q = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hNoHigh x (mem_filter.mp hx).1 (mem_filter.mp hx).2
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) q
    have hh := ctx.spokesCap q hqH
    have hqn8 : spokes G H q ≠ 8 := fun h => hqU (mem_filter.mpr ⟨hqH,h⟩)
    omega
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨u,J,hu,hup,hJ,hLocal,hpJ,hqJ,huJ,hn,ht,hr,hk,hBudget⟩ := hAterm p hp
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  have hpS : p ∈ J ∩ H := mem_inter.mpr ⟨hpJ,(mem_sdiff.mp (mem_filter.mp hp).1).1⟩
  have hqS : q ∈ J ∩ H := mem_inter.mpr ⟨hqJ,hqH⟩
  rcases hk with h4 | h5
  · have hq9 := (rank_twelve_no_p_six_mixed_four_geometry ctx hH hAlpha hP hCount
      hu8 hJ hLocal huJ hpS hup hn ht hr h4 hBudget).2.2.1 q hqS
    omega
  · let S := J ∩ H
    let B := ∑ x ∈ J, bareDegree G x
    have hEach (x : Fin 67) (hx : x ∈ S) : bareDegree G x +
        (if x = q then 3 else 0) + (if x ∈ U then 1 else 0) ≤ 10 := by
      have hxH := (mem_inter.mp hx).2
      by_cases hxq : x = q
      · subst x
        simp [hqU]
        omega
      · by_cases hxU : x ∈ U
        · have hh := rank_twelve_no_p_mark_grade_le_nine ctx hH hAlpha hP hxH
            (mem_filter.mp hxU).2
          simp [hxq,hxU]
          omega
        · simpa [hxq,hxU] using rank_twelve_no_p_six_high_grade_le_ten ctx hH hAlpha hP hCount hxH
    have hSU : S.filter (fun x => x ∈ U) = J ∩ U := by
      ext x
      simp only [S,mem_filter,mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_filter.mp h.2).1⟩,h.2⟩⟩
    have hSum := sum_le_sum hEach
    rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',if_pos hqS,← sum_filter,hSU,
      sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,h5] at hSum
    have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
    change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hSplit
    rw [sdiff_inter_self_left] at hSplit
    have hL := sum_le_sum (s := J \ H) fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2
    rw [sum_const,smul_eq_mul] at hL
    have hPart := card_sdiff_add_card_inter J H
    change (J \ H).card + S.card = J.card at hPart
    change S.card = 7 at ht
    have hf : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal hn
    have hDown := ThirteenHighThirteen.cone_terminal_raw_ge_floor_add_retained hJ huJ hpS hup hf
    change 84 + (bareContacts G (J \ H) u - 1) ≤ B at hDown
    omega

#print axioms rank_twelve_no_p_six_zero_no_six_single_leaf_centers
end Erdos151.Order67
