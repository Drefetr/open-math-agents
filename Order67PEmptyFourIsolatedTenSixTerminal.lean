import Order67PEmptyFourNoMixedIsolation
import Order67PEmptyFourNoTwelve

/-! Exact twelve-terminal at an isolated-four-hub (10,6) high. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_four_isolated_ten_six_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 →
      ∀ v ∈ H, spokes G H v ≠ 8 → ¬ Bare G u v)
    {u : Fin 67} (hu : u ∈ H) (hu6 : spokes G H u = 6)
    (hb : bareDegree G u = 10) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let D := X.filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 6)
    let N := H.filter (Bare G u)
    (N ∩ D).card = 2 ∧
      (∀ x ∈ N, x ∈ D ∨ (bareDegree G x = 9 ∧ spokes G H x = 7)) ∧
      (∀ x ∈ X, x ≠ u → ¬ Bare G u x → bareContacts G N x = 2) := by
  intro U X D N
  let A := bareRow G u
  have hA10 : A.card = 10 := (bare_row_card u).trans hb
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
  have hAllR : 10 ≤ bareContacts G J u + m := by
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
  have hIso := noP_four_no_mixed_isolation hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoMixed
  have hU4 : U.card = 4 := hCount
  have hk4 : k ≤ 4 := (card_le_card inter_subset_right).trans hU4.le
  have hkM : k ≤ 2 * m := by
    have hSub : J ∩ U ⊆ J \ A := fun x hx => by
      obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
      obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
      exact mem_sdiff.mpr ⟨hxJ,fun he => hIso x hxH hx8 u hu (mem_filter.mp he).2.1.symm⟩
    exact (card_le_card hSub).trans hGain
  have hMark (f : ℕ) (hf : f ≤ effective G J) : f + r + δ ≤ 5 * J.card + 18 + 3 * k := by
    have hh := noP_isolated_marked_budget_by_count hG hNo14 hH hLow hSpokes hAlpha hP hIso hJ hu huJ
    change effective G J + r + δ ≤ 5 * J.card + 2 * (13 - U.card) + 3 * k +
      (if spokes G H u = 8 then 2 else 0) at hh
    rw [hU4,if_neg (by omega : spokes G H u ≠ 8)] at hh
    omega
  have hGrade (x : Fin 67) (hx : x ∈ H) : bareDegree G x ≤ 10 := by
    have h11 := noP_four_no_mixed_no_eleven hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoMixed hx
    have h12 := noP_four_bare_grade_ne_twelve hG hNo14 hH hLow hSpokes hAlpha hP hCount hx
    have h13 := noP_bare_grade_ne_thirteen hG hNo14 hH hLow hSpokes hAlpha hP hx
    have hh := (bare_degree_le_independence_number G x).trans_eq hAlpha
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
      bareDegree G x + (if x ∈ U then 1 else 0) ≤ 9 + (7 - spokes G H x) := by
    have hxH := (mem_inter.mp hx).2
    by_cases hxU : x ∈ U
    · simp [hxU,hU8 x hxU,(mem_filter.mp hxU).2]
    · simp only [if_neg hxU,add_zero]
      have h10 := hGrade x hxH
      have hs := hSpokes x hxH
      have hn8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
      by_cases h7 : spokes G H x = 7
      · have hn10 : bareDegree G x ≠ 10 := fun hh =>
          noP_four_no_mixed_no_ten_seven hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoMixed hxH h7 hh
        omega
      · omega
  have hSel : S.filter (fun x => x ∈ U) = J ∩ U := by
    ext x
    simp only [S,U,mem_filter,mem_inter]
    tauto
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,hSel,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hSum
  change (∑ x ∈ S, bareDegree G x) + k ≤ S.card * 9 + δ at hSum
  have hL := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hL
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
  change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  have hRaw : B + k ≤ 5 * J.card + 4 * S.card + δ := by omega
  have hRank : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h | h
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal h
    have hh := hMark 63 hf
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    have hh := hMark 74 hf
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    have hh := hMark 84 hf
    have hT8 : S.card = 8 := by omega
    have hK4 : k = 4 := by omega
    have hR4 : r = 4 := by omega
    have hD2 : δ = 2 := by omega
    have hB90 : B = 90 := by omega
    have hKeep : A ∩ H ⊆ J := by
      apply sdiff_eq_empty_iff_subset.mp
      apply card_eq_zero.mp
      omega
    have heN : A ∩ H = N := by
      ext x
      simp [A,N,bareRow,and_comm]
    have hNX : N ⊆ X := by
      intro x hx
      obtain ⟨hxH,hux⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hxH,fun huX => hIso x hxH (mem_filter.mp huX).2 u hu hux.1.symm⟩
    have hJN : J ∩ X = N := by
      symm
      apply eq_of_subset_of_card_le (fun x hx => mem_inter.mpr ⟨hKeep (heN.symm ▸ hx),hNX hx⟩)
      have hc := card_sdiff_add_card_inter S U
      have hEq : S ∩ U = J ∩ U := by
        ext x
        simp only [S,U,mem_inter,mem_filter]
        tauto
      have hDiff : S \ U = J ∩ X := by ext x; simp [S,X,and_assoc]
      rw [hEq,hDiff,hT8] at hc
      change (J ∩ X).card + k = 8 at hc
      rw [←heN]
      omega
    have hEq : (∑ x ∈ S, (bareDegree G x + if x ∈ U then 1 else 0)) =
        ∑ x ∈ S, (9 + (7 - spokes G H x)) := by
      rw [sum_add_distrib,sum_add_distrib,←sum_filter,hSel,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one]
      change (∑ x ∈ S, bareDegree G x) + k = S.card * 9 + δ
      omega
    have hExact := (sum_eq_sum_iff_of_le hEach).mp hEq
    have hProfile (x : Fin 67) (hx : x ∈ N) :
        x ∈ D ∨ (bareDegree G x = 9 ∧ spokes G H x = 7) := by
      have hxX := hNX hx
      obtain ⟨hxH,hxU⟩ := mem_sdiff.mp hxX
      have hxJ := (mem_inter.mp (hJN.symm ▸ hx)).1
      have he := hExact x (mem_inter.mpr ⟨hxJ,hxH⟩)
      have hn := hGrade x hxH
      have hs := hSpokes x hxH
      have hn8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
      rw [if_neg hxU,add_zero] at he
      by_cases hx6 : spokes G H x = 6
      · exact Or.inl (mem_filter.mpr ⟨hxX,by omega⟩)
      · exact Or.inr (by omega)
    have hDcard : (N ∩ D).card = 2 := by
      have hDef (x : Fin 67) (hx : x ∈ S) : 7 - spokes G H x = if x ∈ D then 1 else 0 := by
        obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
        by_cases hxU : x ∈ U
        · have hx8 := (mem_filter.mp hxU).2
          have hxD : x ∉ D := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hxU
          simp [hxD,hx8]
        · have hxN : x ∈ N := hJN ▸ mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hxH,hxU⟩⟩
          rcases hProfile x hxN with hdx | ⟨h9,h7⟩
          · simp [hdx,(mem_filter.mp hdx).2.2]
          · have hnD : x ∉ D := fun h => by have := (mem_filter.mp h).2.1; omega
            simp [hnD,h7]
      have hh := sum_congr (s₁ := S) rfl hDef
      rw [←sum_filter,sum_const,smul_eq_mul,mul_one] at hh
      have he : S.filter (fun x => x ∈ D) = N ∩ D := by
        rw [←hJN]
        ext x
        simp only [S,mem_filter,mem_inter,mem_sdiff,X,D]
        tauto
      rw [he] at hh
      change δ = _ at hh
      omega
    refine ⟨hDcard,hProfile,?_⟩
    intro x hx hxu hux
    obtain ⟨hxH,hxU⟩ := mem_sdiff.mp hx
    have hxJ : x ∉ J := fun he => hux (mem_filter.mp (hJN ▸ mem_inter.mpr ⟨he,hx⟩)).2
    let W := (H \ J).erase u
    let q (y : Fin 67) := 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
    have hxW : x ∈ W := mem_erase.mpr ⟨hxu,mem_sdiff.mpr ⟨hxH,hxJ⟩⟩
    have hm := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes hAlpha hP hJ hu huJ hf
    change 84 + U.card + r + δ + bareRemainingExcess G H J u + (∑ y ∈ W, q y) ≤
      5 * J.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * k at hm
    rw [hU4,if_neg (by omega : spokes G H u ≠ 8)] at hm
    have hz := single_le_sum (s := W) (f := q) (fun _ _ => Nat.zero_le _) hxW
    change 2 - bareContacts G S x - (if x ∈ U then 1 else 0) ≤ _ at hz
    rw [if_neg hxU,tsub_zero] at hz
    have he : S.filter (Bare G x) = N.filter (Bare G x) := by
      rw [←hJN]
      apply Subset.antisymm _ (filter_subset_filter _ (inter_subset_inter Subset.rfl sdiff_subset))
      intro y hy
      obtain ⟨⟨hyJ,hyH⟩,hxy⟩ := (mem_filter.mp hy).imp_left mem_inter.mp
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hyJ,mem_sdiff.mpr ⟨hyH,fun hyU =>
        hIso y hyH (mem_filter.mp hyU).2 x hxH hxy.1.symm⟩⟩,hxy⟩
    have hCountEq : bareContacts G S x = bareContacts G N x := congrArg card he
    have hf2 := effective_sum_add_two_excess_le_bare_sum hJ huJ hxJ hxu.symm
    change effective G J + (bareContacts G J u - 2) + (bareContacts G J x - 2) ≤ B at hf2
    have hMono : bareContacts G S x ≤ bareContacts G J x :=
      card_le_card (filter_subset_filter _ inter_subset_left)
    omega
  · have hMax := noP_few_hubs_maximum_retains_at_most_one hG hNo14 hH hLow hSpokes hAlpha hP
      (by omega : U.card ≤ 5) hJ h hu huJ
    change r ≤ 1 at hMax
    omega

#print axioms noP_four_isolated_ten_six_terminal
end Erdos151.Order67.ThirteenHighThirteen