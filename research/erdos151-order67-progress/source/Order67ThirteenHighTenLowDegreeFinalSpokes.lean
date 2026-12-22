import Order67ThirteenHighTenLowDegreeFinalSwap
import Order67ThirteenHighTenBareEightSpokesSix

/-! A grade-seven ceiling is incompatible with an original rank-ten graph. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts enlargesIn induced_local_of_no_enlargement
  induced_incidence_bound sum_fiber_sizes fiber_card_le_two)
open ElevenHighThirteen (spokes lows sum_ordinaryContacts_comm
  exists_nonadjacent_pair_of_four_le_card)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {x : Fin 67}

private theorem low_local_ordinary_incidence_lower (ctx : ManyHigh.Context G H)
    (hJ : G.IsIndepSet J) (hJL : J ⊆ lows H) (hNo : ¬ enlargesIn G J (lows H)) :
    2 * ((lows H).card - J.card) ≤ (∑ a ∈ J, ordinaryContacts G (lows H) a) + 2 * J.card := by
  obtain ⟨hDom,hFib⟩ := induced_local_of_no_enlargement hJ hJL hNo
  have hInc := induced_incidence_bound hJ hJL hDom
  rw [← sum_fiber_sizes] at hInc
  have hPriv := sum_le_sum (s := J) (g := fun _ => 2) (fun a ha => fiber_card_le_two ctx.fourFree (hFib a ha))
  rw [sum_const,smul_eq_mul] at hPriv
  omega

private theorem retained_spokes_of_one_loss {K : Finset (Fin 67)}
    (hLoss : (J \ K).card ≤ 1) :
    bareContacts G J x ≤ bareContacts G K x + 1 := by
  let C := J.filter (Bare G x)
  have hDrop : (C \ K).card ≤ 1 :=
    (card_le_card (sdiff_subset_sdiff_left K (filter_subset (Bare G x) J))).trans hLoss
  have hKeep : (C ∩ K).card ≤ (K.filter (Bare G x)).card :=
    card_le_card (fun v hv => mem_filter.mpr ⟨(mem_inter.mp hv).2,(mem_filter.mp (mem_inter.mp hv).1).2⟩)
  have hPart := card_sdiff_add_card_inter C K
  change C.card ≤ (K.filter (Bare G x)).card + 1
  omega

private theorem degree_sum_cap (ctx : ManyHigh.Context G H) :
    (∑ y ∈ J, G.degree y) ≤ 13 * J.card := by
  have hDeg (y : Fin 67) : G.degree y ≤ 13 := by
    simpa using ctx.no14 (G.neighborFinset y)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G ctx.fourFree y)
  simpa [Nat.mul_comm] using sum_le_sum (s := J) (fun y _ => hDeg y)

private theorem low_seven_high_ordinary_incidence (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 10) (hGrade : ∀ y ∈ H, bareDegree G y ≤ 7)
    (hJ : G.IsIndepSet J) (hJ7 : J.card = 7) (hJL : J ⊆ lows H)
    (hxH : x ∈ H) (hKeep : 5 ≤ bareContacts G J x) :
    14 ≤ ∑ y ∈ H, ordinaryContacts G J y := by
  let M := H.filter (fun y => ordinaryContacts G J y = 0)
  let A := H \ M
  have hMsub : M ⊆ H := filter_subset _ _
  have hM3 : M.card ≤ 3 := by
    by_contra! hBig
    obtain ⟨y,hy,z,hz,hyz,hMiss⟩ := exists_nonadjacent_pair_of_four_le_card ctx.fourFree (by omega : 4 ≤ M.card)
    have hAvoid {v : Fin 67} (hv : v ∈ M) (w : Fin 67) (hw : w ∈ J) : ¬ G.Adj v w := by
      intro hadj
      have hn : 0 < ordinaryContacts G J v := card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,hadj⟩⟩
      exact (Nat.ne_of_gt hn) (mem_filter.mp hv).2
    have hYJ : y ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 (hMsub hy)
    have hZJ : z ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 (hMsub hz)
    have hYZ : y ∉ insert z J := by simp [hyz,hYJ]
    let K := insert y (insert z J)
    have hK : G.IsIndepSet K := indep_insert_of_misses
      (indep_insert_of_misses hJ (hAvoid hz)) (fun w hw => by
        rcases mem_insert.mp hw with rfl | hw
        · exact hMiss
        · exact hAvoid hy w hw)
    have hK9 : K.card = 9 := by
      rw [show K = insert y (insert z J) from rfl,card_insert_of_notMem hYZ,card_insert_of_notMem hZJ,hJ7]
    have hW : K ∩ H ⊆ ({y,z} : Finset (Fin 67)) := by
      intro w hw
      obtain ⟨hwK,hwH⟩ := mem_inter.mp hw
      rcases mem_insert.mp hwK with rfl | hw
      · simp
      rcases mem_insert.mp hw with rfl | hw
      · simp
      exact False.elim ((mem_sdiff.mp (hJL hw)).2 hwH)
    have hW3 : (K ∩ H).card ≤ 3 := (card_le_card hW).trans (by simp [hyz])
    exact nine_width_le_three_impossible_of_grade_seven ctx hAlpha hGrade hK hK9 hW3
  have hACard : 10 ≤ A.card := by
    change 10 ≤ (H \ M).card
    rw [card_sdiff_of_subset hMsub,hH]
    omega
  have hRoot : 5 ≤ ordinaryContacts G J x := hKeep.trans
    (card_le_card (fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.1⟩))
  have hxA : x ∈ A := mem_sdiff.mpr ⟨hxH,fun h => (by
    have hn := (mem_filter.mp h).2
    omega)⟩
  have hRest := sum_le_sum (s := A.erase x) (f := fun _ => 1)
    (g := fun y => ordinaryContacts G J y) (fun y hy => by
      obtain ⟨hyH,hyM⟩ := mem_sdiff.mp (mem_of_mem_erase hy)
      have hn : ordinaryContacts G J y ≠ 0 := fun h => hyM (mem_filter.mpr ⟨hyH,h⟩)
      omega)
  rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hxA] at hRest
  have hASum := sum_erase_add A (fun y => ordinaryContacts G J y) hxA
  have hSum := sum_le_sum_of_subset_of_nonneg (f := fun y => ordinaryContacts G J y)
    (show A ⊆ H from sdiff_subset) (fun _ _ _ => Nat.zero_le _)
  omega

theorem low_seven_five_spokes_of_six_impossible (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 10) (hGrade : ∀ y ∈ H, bareDegree G y ≤ 7)
    (hJ : G.IsIndepSet J) (hJ7 : J.card = 7) (hJL : J ⊆ lows H)
    (hxH : x ∈ H) (hx6 : spokes G H x = 6) (hKeep : 5 ≤ bareContacts G J x) : False := by
  have hNo : ¬ enlargesIn G J (lows H) := by
    rintro ⟨K,hKL,hK,hSize,hLoss⟩
    have hKeepK := retained_spokes_of_one_loss (G := G) (x := x) hLoss
    exact low_eight_four_spokes_of_six_impossible ctx hAlpha hGrade hK (by omega) hKL hxH hx6 (by omega)
  have hl : (lows H).card = 54 := by simp [lows,card_sdiff,hH]
  have hLow := low_local_ordinary_incidence_lower ctx hJ hJL hNo
  rw [hl,hJ7] at hLow
  have hHigh := low_seven_high_ordinary_incidence ctx hH hAlpha hGrade hJ hJ7 hJL hxH hKeep
  rw [← sum_ordinaryContacts_comm J H] at hHigh
  have hSplit := sum_congr rfl (fun y (_ : y ∈ J) => degree_partition G H y)
  rw [sum_add_distrib] at hSplit
  have hCap := degree_sum_cap (J := J) ctx
  rw [hJ7] at hCap
  omega

theorem grade_seven_spokes_le_five (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 10) (hGrade : ∀ y ∈ H, bareDegree G y ≤ 7)
    (hxH : x ∈ H) : spokes G H x ≤ 5 := by
  have hSix := ElevenHighThirteen.ten_spokes_le_six_of_thirteen_highs_of_bare_le_eight
    ctx.fourFree ctx.no14 hAlpha ctx.lowGrade hH (fun y hy => (hGrade y hy).trans (by decide)) hxH
  by_contra! hFive
  have hx6 : spokes G H x = 6 := by omega
  let C := (lows H).filter (Bare G x)
  have hC6 : C.card = 6 := hx6
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) x
  have hNo : ¬ enlargesIn G C (lows H) := by
    rintro ⟨K,hKL,hK,hSize,hLoss⟩
    have hRet : bareContacts G C x = 6 := by
      unfold bareContacts
      rw [filter_eq_self.mpr (fun y hy => (mem_filter.mp hy).2),hC6]
    have hKeep := retained_spokes_of_one_loss (G := G) (x := x) hLoss
    exact low_seven_five_spokes_of_six_impossible ctx hH hAlpha hGrade hK (by omega) hKL hxH hx6 (by omega)
  have hl : (lows H).card = 54 := by simp [lows,card_sdiff,hH]
  have hLow := low_local_ordinary_incidence_lower ctx hC hCL hNo
  rw [hl,hC6] at hLow
  have hEach (a : Fin 67) : ordinaryContacts G (lows H) a ≤ G.degree a := by
    have := degree_partition G H a
    omega
  have hCap := (sum_le_sum (s := C) (fun a _ => hEach a)).trans (degree_sum_cap (J := C) ctx)
  rw [hC6] at hCap
  omega

theorem original_grade_seven_impossible (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 10) (hGrade : ∀ x ∈ H, bareDegree G x ≤ 7) : False :=
  grade_seven_spokes_five_impossible ctx hH hAlpha hGrade (fun _ hx => grade_seven_spokes_le_five ctx hH hAlpha hGrade hx)

#print axioms low_seven_five_spokes_of_six_impossible
#print axioms grade_seven_spokes_le_five
#print axioms original_grade_seven_impossible
end Erdos151.Order67.RankTenJoint
