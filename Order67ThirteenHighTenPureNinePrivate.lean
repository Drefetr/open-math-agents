import Order67ThirteenHighTenPureNineFiberCaps
import Order67ThirteenHighTenJointCounts

/-! The grade-nine private-count test used in the rank-ten joint refinement. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private oneContact sum_fiber_sizes ordinaryContacts)
open ElevenHighThirteen (effective spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

private theorem ordinary_degree_eq_bare_of_pure {y : Fin 67} (h : PureAt G y) : G.degree y = bareDegree G y := by
  have he : G.neighborFinset y = bareRow G y := by
    ext z
    simp only [mem_neighborFinset,bareRow,mem_filter,mem_univ,true_and]
    exact ⟨h z,And.left⟩
  rw [← G.card_neighborFinset_eq_degree,he,bare_row_card]

private theorem old_three_grade_sum (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 10)
    (hTop : ∀ y ∈ H, bareDegree G y ≤ 9) (hx9 : bareDegree G x = 9) (hx6 : spokes G H x = 6) :
    26 ≤ ∑ y ∈ bareRow G x ∩ H, bareDegree G y := by
  let A := bareRow G x
  let S := A ∩ H
  have hA9 : A.card = 9 := (bare_row_card x).trans hx9
  have hAI : G.IsIndepSet A := bare_row_independent x
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  change S.card + spokes G H x = bareDegree G x at hCut
  have hS3 : S.card = 3 := by omega
  have hNonlocal : ¬ OrdinaryLocal G A := by
    intro hLocal
    have hf : 52 ≤ effective G A := effective_floor_at_local_nine ctx.fourFree ctx.no14 hAI hLocal hA9
    have hr : bareContacts G A x = 9 := by
      change (A.filter (Bare G x)).card = 9
      rw [(filter_eq_self (s := A)).mpr (fun y hy => (mem_filter.mp hy).2),hA9]
    have hxA : x ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
    have hxO : x ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ _,hxA⟩
    have hEx := single_le_sum (s := univ \ A) (f := fun y => bareContacts G A y - 2)
      (fun _ _ => Nat.zero_le _) hxO
    have hRaw := bareDegree_sum_eq_effective_add_excess hAI
    change (∑ y ∈ A, bareDegree G y) = effective G A + ∑ y ∈ univ \ A, (bareContacts G A y - 2) at hRaw
    have hCap := ctx.raw_partition_bound A
    have hHS := sum_le_sum (s := S) (fun y hy => hTop y (mem_inter.mp hy).2)
    rw [sum_const,smul_eq_mul,hS3] at hHS
    change (∑ y ∈ A, bareDegree G y) ≤ 5 * (A \ H).card + ∑ y ∈ S, bareDegree G y at hCap
    have hPart := card_sdiff_add_card_inter A H
    change (A \ H).card + S.card = A.card at hPart
    omega
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hAI hNonlocal
  obtain ⟨hJ5,hKeep,_,hJR⟩ := nine_six_enlargement_shape ctx hAlpha hTop hx9 hx6 hJ hStep
  have hSub : S ⊆ J ∩ H := fun y hy => mem_inter.mpr ⟨hKeep hy,(mem_inter.mp hy).2⟩
  have hRest2 : ((J ∩ H) \ S).card = 2 := by rw [card_sdiff_of_subset hSub,hJ5,hS3]
  have hRest := sum_le_sum (s := (J ∩ H) \ S) (fun y hy => hTop y (mem_inter.mp (mem_sdiff.mp hy).1).2)
  rw [sum_const,smul_eq_mul,hRest2] at hRest
  have hSplit := sum_sdiff (f := bareDegree G) hSub
  change 26 ≤ ∑ y ∈ S, bareDegree G y
  omega

private theorem low_fibres_eligible_highs (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hxH : x ∈ H) (hx9 : bareDegree G x = 9)
    (hx6 : spokes G H x = 6) (hOldNine : ∀ y ∈ bareRow G x ∩ H, bareDegree G y = 9) :
    let A := bareRow G x
    ∑ a ∈ A \ H, ((fiber G A (univ \ A) a) ∩ H).card ≤ 8 := by
  intro A
  let S := A ∩ H
  let L := A \ H
  have hxA : x ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hAI : G.IsIndepSet A := bare_row_independent x
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  change S.card + spokes G H x = bareDegree G x at hCut
  have hS3 : S.card = 3 := by omega
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < S.card by omega)
  have hpH := (mem_inter.mp hp).2
  have hpA := (mem_inter.mp hp).1
  have hpx : Bare G p x := by
    have hb : Bare G x p := (mem_filter.mp hpA).2
    exact ⟨hb.1.symm,fun ⟨z,hzp,hzx⟩ => hb.2 ⟨z,hzx,hzp⟩⟩
  have hpc := seven_spokes ctx hH hAlpha p hpH
  have hGpu := (bare_row_cut (G := G) (H := H) p).1
  rw [(bare_row_cut (G := G) (H := H) p).2,hOldNine p hp] at hGpu
  have hCount : 2 ≤ bareContacts G H p := by omega
  have hxF : x ∈ H.filter (Bare G p) := mem_filter.mpr ⟨hxH,hpx⟩
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((H.filter (Bare G p)).erase x).card by
    rw [card_erase_of_mem hxF]; change _ < bareContacts G H p - 1; omega)
  obtain ⟨hzx,hzF⟩ := mem_erase.mp hz
  obtain ⟨hzH,hpz⟩ := mem_filter.mp hzF
  have hzA : z ∉ A := fun hzA => hAI hpA hzA hpz.1.ne hpz.1
  let M := ((H \ A).erase x).erase z
  have hM8 : M.card = 8 := by
    have hx : x ∈ H \ A := mem_sdiff.mpr ⟨hxH,hxA⟩
    have hz : z ∈ (H \ A).erase x := mem_erase.mpr ⟨hzx,mem_sdiff.mpr ⟨hzH,hzA⟩⟩
    have hd := card_sdiff_add_card_inter H A
    rw [inter_comm H A,hH] at hd
    change (H \ A).card + S.card = 13 at hd
    change (((H \ A).erase x).erase z).card = 8
    rw [card_erase_of_mem hz,card_erase_of_mem hx]
    omega
  have hSub (a : Fin 67) (ha : a ∈ L) : fiber G A (univ \ A) a ∩ H ⊆ fiber G A M a := by
    intro y hy
    obtain ⟨hyF,hyH⟩ := mem_inter.mp hy
    have hyPriv := fiber_private hyF (mem_sdiff.mp (mem_filter.mp hyF).1).2
    have hpa : p ≠ a := fun he => (mem_sdiff.mp ha).2 (he ▸ hpH)
    have hyx : y ≠ x := fun he => hyPriv.2.2 p hpA hpa (he.symm ▸ hpx.1.symm)
    have hyz : y ≠ z := fun he => hyPriv.2.2 p hpA hpa (he.symm ▸ hpz.1.symm)
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hyz,mem_erase.mpr ⟨hyx,mem_sdiff.mpr ⟨hyH,hyPriv.1⟩⟩⟩,
      (mem_filter.mp hyF).2⟩
  have h1 := sum_le_sum (s := L) (fun a ha => card_le_card (hSub a ha))
  have h2 := sum_le_sum_of_subset_of_nonneg (f := fun a => (fiber G A M a).card)
    (show L ⊆ A from sdiff_subset) (fun _ _ _ => Nat.zero_le _)
  rw [sum_fiber_sizes G A M] at h2
  have h3 : (oneContact G A M).card ≤ M.card := card_le_card (filter_subset _ _)
  change ∑ a ∈ L, ((fiber G A (univ \ A) a) ∩ H).card ≤ 8
  omega

theorem nine_six_requires_old_eight_with_degree_eleven (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hTop : ∀ y ∈ H, bareDegree G y ≤ 9)
    (hPure : ∀ y ∈ H, bareDegree G y = 9 → PureAt G y)
    (hxH : x ∈ H) (hx9 : bareDegree G x = 9) (hx6 : spokes G H x = 6) :
    ∃ a ∈ bareRow G x ∩ H, bareDegree G a = 8 ∧ 11 ≤ G.degree a := by
  let A := bareRow G x
  let S := A ∩ H
  let L := A \ H
  let O := univ \ A
  let F := fiber G A O
  let P := (oneContact G A O).card
  have hA9 : A.card = 9 := (bare_row_card x).trans hx9
  have hAI : G.IsIndepSet A := bare_row_independent x
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  change S.card + spokes G H x = bareDegree G x at hCut
  have hS3 : S.card = 3 := by omega
  have hL6 : L.card = 6 := by
    have hs := card_sdiff_add_card_inter A H
    change L.card + S.card = A.card at hs
    omega
  have hS : S ⊆ A := inter_subset_left
  have hDom := nine_six_bare_row_dominates ctx hAlpha hTop hx9 hx6
  have hLedger := ordinary_private_card_add_degree_sum hAI hDom
  change (∑ a ∈ A, G.degree a) + P = 2 * (67 - A.card) + ∑ y ∈ O, (ordinaryContacts G A y - 2) at hLedger
  have hxA : x ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hxO : x ∈ O := mem_sdiff.mpr ⟨mem_univ _,hxA⟩
  have hxC : ordinaryContacts G A x = 9 := by
    change (A.filter (G.Adj x)).card = 9
    rw [filter_eq_self.mpr (fun y hy => (mem_filter.mp hy).2.1),hA9]
  have hEx := single_le_sum (s := O) (f := fun y => ordinaryContacts G A y - 2)
    (fun _ _ => Nat.zero_le _) hxO
  have hLower : 123 ≤ (∑ a ∈ A, G.degree a) + P := by omega
  have hD (a : Fin 67) : G.degree a ≤ 13 := by
    apply degree_le_thirteen_of_no_safe_fourteen ctx.fourFree _ a
    rintro ⟨I,h14,hSafe⟩
    have := ctx.no14 I hSafe
    omega
  have hDL : (∑ a ∈ L, G.degree a) ≤ 78 := by
    have hb := sum_le_sum (s := L) (g := fun _ => 13) (fun y _ => hD y)
    rwa [sum_const,smul_eq_mul,hL6] at hb
  have hDsplit := sum_sdiff (f := fun y => G.degree y) hS
  change (∑ a ∈ A \ (A ∩ H), G.degree a) + (∑ a ∈ S, G.degree a) = _ at hDsplit
  rw [sdiff_inter_self_left] at hDsplit
  change (∑ a ∈ L, G.degree a) + (∑ a ∈ S, G.degree a) = ∑ a ∈ A, G.degree a at hDsplit
  have hPsplit := sum_sdiff (f := fun a => (F a).card) hS
  change (∑ a ∈ A \ (A ∩ H), (F a).card) + (∑ a ∈ S, (F a).card) = _ at hPsplit
  rw [sdiff_inter_self_left] at hPsplit
  have hFP : (∑ a ∈ A, (F a).card) = P := sum_fiber_sizes G A O
  change (∑ a ∈ L, (F a).card) + (∑ a ∈ S, (F a).card) = _ at hPsplit
  rw [hFP] at hPsplit
  have hCap (a : Fin 67) (ha : a ∈ A) := nine_six_private_fibre_caps ctx hAlpha hTop hPure hx9 hx6 ha
  by_cases hOld : ∀ a ∈ S, bareDegree G a = 9
  · have hDS : (∑ a ∈ S, G.degree a) = 27 := by
      have ht := sum_congr (f := fun a => G.degree a) (g := fun _ => 9) (s₁ := S) rfl (fun a ha =>
        (ordinary_degree_eq_bare_of_pure (hPure a (mem_inter.mp ha).2 (hOld a ha))).trans (hOld a ha))
      rwa [sum_const,smul_eq_mul,hS3] at ht
    have hPS : (∑ a ∈ S, (F a).card) ≤ 3 := by
      have ht := sum_le_sum (s := S) (g := fun _ => 1) (fun a ha =>
        ((hCap a (mem_inter.mp ha).1).1 (mem_inter.mp ha).2).2 (hOld a ha))
      rwa [sum_const,smul_eq_mul,hS3] at ht
    have hInputs := low_fibres_eligible_highs ctx hH hAlpha hxH hx9 hx6 hOld
    change ∑ a ∈ L, ((F a) ∩ H).card ≤ 8 at hInputs
    have hPL := sum_le_sum (s := L) (fun a ha => (hCap a (mem_sdiff.mp ha).1).2.1 (mem_sdiff.mp ha).2)
    change (∑ a ∈ L, 3 * (F a).card) ≤ ∑ a ∈ L, (6 + ((F a) ∩ H).card) at hPL
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,hL6] at hPL
    omega
  · push Not at hOld
    obtain ⟨a,ha,haNot⟩ := hOld
    have ha8 : bareDegree G a ≤ 8 := by have := hTop a (mem_inter.mp ha).2; omega
    have hOld8 : ∃ y ∈ A ∩ H, bareDegree G y ≤ 8 := ⟨a,ha,ha8⟩
    have hRest2 : (S.erase a).card = 2 := by rw [card_erase_of_mem ha,hS3]
    have hGradeSum := old_three_grade_sum ctx hAlpha hTop hx9 hx6
    change 26 ≤ ∑ y ∈ S, bareDegree G y at hGradeSum
    have hGradePart := sum_erase_add S (bareDegree G) ha
    have hRestTop := sum_le_sum (s := S.erase a) (g := fun _ => 9) (fun y hy => hTop y (mem_inter.mp (mem_erase.mp hy).2).2)
    rw [sum_const,smul_eq_mul,hRest2] at hRestTop
    have haEq : bareDegree G a = 8 := by omega
    have hRestNine (y : Fin 67) (hy : y ∈ S.erase a) : bareDegree G y = 9 := by
      have hLeft := sum_erase_add (S.erase a) (bareDegree G) hy
      have hOne : ((S.erase a).erase y).card = 1 := by rw [card_erase_of_mem hy,hRest2]
      have hOneTop := sum_le_sum (s := (S.erase a).erase y) (g := fun _ => 9) (fun z hz =>
        hTop z (mem_inter.mp (mem_erase.mp (mem_erase.mp hz).2).2).2)
      rw [sum_const,smul_eq_mul,hOne] at hOneTop
      have := hTop y (mem_inter.mp (mem_erase.mp hy).2).2
      omega
    have hDS := sum_congr (s₁ := S.erase a) (f := fun y => G.degree y) (g := fun _ => 9) rfl (fun y hy =>
      (ordinary_degree_eq_bare_of_pure (hPure y (mem_inter.mp (mem_erase.mp hy).2).2 (hRestNine y hy))).trans
        (hRestNine y hy))
    rw [sum_const,smul_eq_mul,hRest2] at hDS
    have hDS' := sum_erase_add S (fun y => G.degree y) ha
    have hRestP := sum_le_sum (s := S.erase a) (g := fun _ => 1) (fun y hy =>
      (((hCap y (mem_inter.mp (mem_erase.mp hy).2).1).1 (mem_inter.mp (mem_erase.mp hy).2).2).2 (hRestNine y hy)))
    rw [sum_const,smul_eq_mul,hRest2] at hRestP
    change (∑ y ∈ S.erase a, (F y).card) ≤ 2 at hRestP
    have hPS := sum_erase_add S (fun y => (F y).card) ha
    have haP : (F a).card ≤ 2 := (hCap a (mem_inter.mp ha).1).2.2 hOld8
    have hPL := sum_le_sum (s := L) (g := fun _ => 2) (fun y hy =>
      (hCap y (mem_sdiff.mp hy).1).2.2 hOld8)
    rw [sum_const,smul_eq_mul,hL6] at hPL
    change (∑ y ∈ L, (F y).card) ≤ 12 at hPL
    exact ⟨a,ha,haEq,by omega⟩

#print axioms nine_six_requires_old_eight_with_degree_eleven

theorem nine_six_requires_old_eight_with_adjusted_degree_eleven (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hTop : ∀ y ∈ H, bareDegree G y ≤ 9)
    (hPure : ∀ y ∈ H, bareDegree G y = 9 → PureAt G y)
    (hxH : x ∈ H) (hx9 : bareDegree G x = 9) (hx6 : spokes G H x = 6) :
    ∃ a ∈ bareRow G x ∩ H, bareDegree G a = 8 ∧ 11 ≤ G.degree a - purity G a := by
  obtain ⟨a,ha,ha8,hD⟩ := nine_six_requires_old_eight_with_degree_eleven ctx hH hAlpha hTop hPure hxH hx9 hx6
  have hN : ¬ PureAt G a := by
    intro hp
    have he := ordinary_degree_eq_bare_of_pure hp
    omega
  exact ⟨a,ha,ha8,by simpa [purity,hN] using hD⟩

#print axioms nine_six_requires_old_eight_with_adjusted_degree_eleven
end Erdos151.Order67.RankTenJoint
