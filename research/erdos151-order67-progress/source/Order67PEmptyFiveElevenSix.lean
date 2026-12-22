import Order67PEmptyFiveNoTwelve

/-! The bare row of an eleven-grade six-spoke high requires a saturated twelve-set. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_five_eleven_six_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 5)
    {u : Fin 67} (hu : u ∈ H) (hu6 : spokes G H u = 6)
    (hb : bareDegree G u = 11) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ U ⊆ J ∧ (J ∩ X).card = 2 ∧
      bareRow G u ∩ H ⊆ J ∧
      (∀ x ∈ J ∩ X, bareDegree G x = 11 ∧ spokes G H x = 6) := by
  intro U X
  let A := bareRow G u
  have hA11 : A.card = 11 := (bare_row_card u).trans hb
  have hAI : G.IsIndepSet A := bare_row_independent u
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hAI
  obtain ⟨hSize,hLost,hGain⟩ := enlargement_chain_bounds hChain
  let S := J ∩ H
  let r := bareContacts G (J \ H) u
  let k := (J ∩ U).card
  let B := ∑ x ∈ J, bareDegree G x
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have hWidth := enlargement_chain_high_count (H := H) hChain
  change S.card + ((A ∩ H) \ J).card ≤ (A ∩ H).card + 2 * m at hWidth
  have hR : 6 ≤ r + m := by
    let C := A \ H
    have hPart := card_sdiff_add_card_inter A H
    have hC6 : C.card = 6 := by change (A \ H).card = 6; omega
    have hLoss : (C \ J).card ≤ m :=
      (card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : C ⊆ A))).trans hLost
    have hPartC := card_sdiff_add_card_inter C J
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨hxC,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxA,hxH⟩ := mem_sdiff.mp hxC
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
    have hLe : (C ∩ J).card ≤ r := card_le_card hSub
    omega
  have hAllR : 11 ≤ bareContacts G J u + m := by
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ J.filter (Bare G u) := by
      intro x hx
      obtain ⟨hxA,hxJ⟩ := mem_inter.mp hx
      exact mem_filter.mpr ⟨hxJ,(mem_filter.mp hxA).2⟩
    have hLe : (A ∩ J).card ≤ bareContacts G J u := card_le_card hSub
    omega
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < r)
  have hCenter := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ huJ
  simp only [sdiff_empty] at hCenter
  change effective G J + (bareContacts G J u - 2) ≤ B at hCenter
  have hU5 : U.card = 5 := hCount
  have hk5 : k ≤ 5 := (card_le_card inter_subset_right).trans hU5.le
  have hMark (f : ℕ) (hf : f ≤ effective G J) : f + 5 + r + δ ≤ 5 * J.card + 26 + 2 * k := by
    have hm := noP_marked_non_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP
      hJ hu (by omega : spokes G H u ≠ 8) huJ hf
    change f + U.card + r + δ + _ ≤ 5 * J.card + 26 + 2 * k at hm
    omega
  have hEach (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x + (if x ∈ U then 2 else 0) ≤ 11 := by
    have hxH := (mem_inter.mp hx).2
    by_cases hxU : x ∈ U
    · have h9 := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP
        hxH (mem_filter.mp hxU).2
      simp [hxU]
      omega
    · have h12 := noP_five_bare_grade_ne_twelve hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH
      have h13 := noP_bare_grade_ne_thirteen hG hNo14 hH hLow hSpokes hAlpha hP hxH
      have hUpper := (bare_degree_le_independence_number G x).trans_eq hAlpha
      simp [hxU]
      omega
  have hSum := sum_le_sum hEach
  have hSel : S.filter (fun x => x ∈ U) = J ∩ U := by
    ext x
    simp only [S,U,mem_filter,mem_inter]
    tauto
  rw [sum_add_distrib,← sum_filter,hSel,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hSum
  have hL := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hL
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
  change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  have hRaw : B + 2 * k ≤ 5 * J.card + 6 * S.card := by
    change (∑ x ∈ S, bareDegree G x) + k * 2 ≤ S.card * 11 at hSum
    omega
  obtain ⟨hSoft,_⟩ := noP_raw_upper_from_grade_bounds (J := J) hG hNo14 hH hLow hSpokes hAlpha hP
  change B + k ≤ 5 * J.card + 5 * S.card + δ at hSoft
  have hRank : J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    have hm := hMark 74 hf
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    have hm := hMark 84 hf
    have ht : S.card = 7 := by omega
    have hk : k = 5 := by omega
    have hd : δ = 2 := by omega
    have hbJ : B = 92 := by omega
    have hKeep : A ∩ H ⊆ J := by
      apply sdiff_eq_empty_iff_subset.mp
      apply card_eq_zero.mp
      omega
    have hUall : U ⊆ J := by
      have he : J ∩ U = U := eq_of_subset_of_card_le inter_subset_right (by change U.card ≤ k; omega)
      exact he ▸ inter_subset_left
    have hX2 : (J ∩ X).card = 2 := by
      have hPart := card_sdiff_add_card_inter S U
      have hEq : S ∩ U = J ∩ U := by
        ext x
        simp only [S,mem_inter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_filter.mp h.2).1⟩,h.2⟩⟩
      have hDiff : S \ U = J ∩ X := by ext x; simp [S,X,and_assoc]
      rw [hEq,hDiff,ht,show (J ∩ U).card = 5 from hk] at hPart
      omega
    have hEq : (∑ x ∈ S, (bareDegree G x + if x ∈ U then 2 else 0)) = ∑ _x ∈ S, 11 := by
      rw [sum_add_distrib,← sum_filter,hSel,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
      change (∑ x ∈ S, bareDegree G x) + k * 2 = S.card * 11
      omega
    have hExact := (sum_eq_sum_iff_of_le hEach).mp hEq
    have hXgrade (x : Fin 67) (hx : x ∈ J ∩ X) : x ∈ S ∧ bareDegree G x = 11 ∧ spokes G H x ≤ 6 := by
      obtain ⟨hxJ,hxH,hxU⟩ := (mem_inter.mp hx).imp_right mem_sdiff.mp
      have hxS : x ∈ S := mem_inter.mpr ⟨hxJ,hxH⟩
      have h11 : bareDegree G x = 11 := by simpa [hxU] using hExact x hxS
      have hb17 := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP hxH
      exact ⟨hxS,h11,by omega⟩
    refine ⟨J,hJ,hUall,hX2,hKeep,?_⟩
    intro x hx
    have hPos : 0 < ((J ∩ X).erase x).card := by rw [card_erase_of_mem hx,hX2]; decide
    obtain ⟨y,hy⟩ := card_pos.mp hPos
    obtain ⟨hyx,hyX⟩ := mem_erase.mp hy
    obtain ⟨hxS,hx11,hx6⟩ := hXgrade x hx
    obtain ⟨hyS,_,hy6⟩ := hXgrade y hyX
    have hSub : ({y,x} : Finset (Fin 67)) ⊆ S := insert_subset hyS (singleton_subset_iff.mpr hxS)
    have hTwo := sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _)
      (f := fun z => 7 - spokes G H z)
    rw [sum_insert (by simp [hyx]),sum_singleton] at hTwo
    change _ ≤ δ at hTwo
    exact ⟨hx11,by omega⟩
  · have hMax := noP_few_hubs_maximum_retains_at_most_one hG hNo14 hH hLow hSpokes hAlpha hP
      hCount.le hJ h hu huJ
    change r ≤ 1 at hMax
    omega

#print axioms noP_five_eleven_six_terminal

open Classical in
theorem noP_five_no_eleven_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 5)
    {u : Fin 67} (hu : u ∈ H) (hu6 : spokes G H u = 6)
    (hb : bareDegree G u = 11) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  have hLeaf (x : Fin 67) (hx : x ∈ H) (hx6 : spokes G H x = 6) (hx11 : bareDegree G x = 11) :
      ∃ v ∈ U, Bare G x v := by
    obtain ⟨J,_,_,hX2,hKeep,_⟩ := noP_five_eleven_six_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hx hx6 hx11
    by_contra! h
    have hRow : (bareRow G x ∩ H).card = 5 := by
      have hh := (ManyHigh.bare_row_cut (G := G) (H := H) x).1
      omega
    have hSub : bareRow G x ∩ H ⊆ J ∩ X := by
      intro y hy
      obtain ⟨hyB,hyH⟩ := mem_inter.mp hy
      refine mem_inter.mpr ⟨hKeep hy,mem_sdiff.mpr ⟨hyH,fun hyU => ?_⟩⟩
      exact h y hyU (mem_filter.mp hyB).2
    have hh := card_le_card hSub
    change (J ∩ X).card = 2 at hX2
    omega
  obtain ⟨J,hJ,hUJ,hX2,_,hGrade⟩ := noP_five_eleven_six_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu6 hb
  change (J ∩ X).card = 2 at hX2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (J ∩ X).card by omega)
  obtain ⟨hx11,hx6⟩ := hGrade x hx
  obtain ⟨v,hv,hxv⟩ := hLeaf x (mem_sdiff.mp (mem_inter.mp hx).2).1 hx6 hx11
  exact hJ (mem_inter.mp hx).1 (hUJ hv) hxv.1.ne hxv.1

#print axioms noP_five_no_eleven_six
end Erdos151.Order67.ThirteenHighThirteen