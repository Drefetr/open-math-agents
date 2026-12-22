import Order67ThirteenHighElevenFourGradeCap
import Order67ThirteenHighElevenFourNoNineSeven
import Order67ThirteenHighElevenIsolatedBudget

/-! Exact high profile at a four-isolate eleven-set retaining five spokes. -/

namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_four_near_spoke_profile
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (isolates G H).card = 4)
    (hTenCap : ∀ x ∈ H, bareDegree G x = 10 → spokes G H x ≤ 4)
    (hu : u ∈ isolates G H \ J)
    (hJ : G.IsIndepSet J) (hSize : J.card = 11)
    (hWidth : (J ∩ H).card ≤ 6)
    (hRet : 5 ≤ bareContacts G (J \ H) u) :
    let U := isolates G H
    let S := J ∩ H
    (S ∩ U).card = 3 ∧ (S \ U).card = 3 ∧
      (S.filter (fun x => bareDegree G x = 10)).card = 1 ∧
      (S.filter (fun x => bareDegree G x = 9)).card = 2 ∧
      (∀ x ∈ S, x ∈ U → bareDegree G x = 8) ∧
      (∀ x ∈ S, x ∉ U →
        (bareDegree G x = 10 → spokes G H x = 4) ∧
        (bareDegree G x = 9 → spokes G H x = 6)) ∧
      (∀ x ∈ S, x ∉ U → bareDegree G x = 10 ∨ bareDegree G x = 9) ∧
      (∀ x ∈ (H \ J).erase u, x ∉ U → 2 ≤ bareContacts G S x) := by
  classical
  intro U S
  have huH : u ∈ H := (isolates_subset (G := G) (H := H) (mem_sdiff.mp hu).1)
  have huU : u ∈ U := (mem_sdiff.mp hu).1
  have huJ : u ∉ J := (mem_sdiff.mp hu).2
  have hIso := rank_eleven_four_eights_high_isolation c hH hAlpha hMany
  have hWidth' : S.card ≤ 6 := by simpa [S] using hWidth
  have hKDef : (J ∩ U).card ≤ 3 := by
    have hsub : J ∩ U ⊆ U.erase u := by
      intro x hx
      exact mem_erase.mpr ⟨fun he => huJ (he ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
    have hh := card_le_card hsub
    rw [card_erase_of_mem huU, hMany] at hh
    exact hh
  let k := (J ∩ U).card
  let p := (S.filter fun x => bareDegree G x = 10).card
  let q := (S.filter fun x => bareDegree G x = 9).card
  let δ := sevenDeficit G H J
  have hLocal : OrdinaryLocal G J := ordinary_local_of_maximum_independent hJ (hSize.trans hAlpha.symm)
  have hFloor : 74 ≤ effective G J :=
    effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hSize
  have hMark := rank_eleven_isolated_marked_budget c hH hIso hJ
    (mem_sdiff.mpr ⟨huH,huJ⟩)
  have hBudget :
      effective G J + bareContacts G (J \ H) u + δ + 8 ≤ 83 + 3 * k := by
    rw [hMany, hSize, if_pos huU] at hMark
    have hAux : effective G J + bareContacts G (J \ H) u +
        sevenDeficit G H J + 8 ≤ 83 + 3 * (J ∩ isolates G H).card := by omega
    simpa [U, k, δ] using hAux
  have hDelta : δ ≤ 3 * k - 4 := by omega
  have hEffExcess := single_le_sum (s := univ \ J)
    (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
    (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  have hRawIdentity := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRawIdentity
  have hCenterContacts : 5 ≤ bareContacts G J u := by
    have hSub : (J \ H).filter (Bare G u) ⊆ J.filter (Bare G u) :=
      filter_subset_filter _ sdiff_subset
    have := card_le_card hSub
    change bareContacts G (J \ H) u ≤ bareContacts G J u at this
    omega
  have hB77 : 77 ≤ ∑ x ∈ J, bareDegree G x := by omega
  have hRaw := rank_eleven_four_eights_raw_discount c hH hAlpha hMany (J := J)
  obtain ⟨hRaw,hTenDef,hPV⟩ := hRaw
  change (∑ x ∈ J, bareDegree G x) + (J ∩ isolates G H).card ≤
    5 * J.card + 4 * (J ∩ H).card + ((J ∩ H).filter (fun x => bareDegree G x = 10)).card at hRaw
  rw [hSize] at hRaw
  change 2 * p ≤ δ at hTenDef
  have hPSub : p ≤ S.card := card_le_card (filter_subset _ _)
  have hQSub : q ≤ S.card := card_le_card (filter_subset _ _)
  have hTenCount : (∑ x ∈ S, if bareDegree G x = 10 then 1 else 0) = p := by
    rw [← sum_filter]
    simp [p]
  have hNineCount : (∑ x ∈ S, if bareDegree G x = 9 then 1 else 0) = q := by
    rw [← sum_filter]
    simp [q]
  have hTenDouble : (∑ x ∈ S, 2 * (if bareDegree G x = 10 then 1 else 0)) = 2 * p := by
    rw [← mul_sum,hTenCount]
  have hTenDefSum : (∑ x ∈ S, if bareDegree G x = 10 then 3 else 0) = 3 * p := by
    calc
      _ = ∑ x ∈ S, 3 * (if bareDegree G x = 10 then 1 else 0) := by
        apply sum_congr rfl
        intro x hx
        split_ifs <;> norm_num
      _ = 3 * p := by rw [← mul_sum,hTenCount]
  have hNineDefSum : (∑ x ∈ S, if bareDegree G x = 9 then 1 else 0) = q := hNineCount
  have hGradeCap (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 10 := by
    have hxH := (mem_inter.mp hx).2
    have hb := (bare_degree_le_independence_number G x).trans_eq hAlpha
    have hn11 := rank_eleven_four_eights_no_bare_degree_eleven c hH hAlpha hMany hxH
    omega
  have hHighLower : 22 + 5 * S.card ≤ ∑ x ∈ S, bareDegree G x := by
    have hLow := sum_le_sum (s := J \ H) (g := fun _ => 5)
      (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const, smul_eq_mul] at hLow
    have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : S ⊆ J)
    have hDiff : J \ (J ∩ H) = J \ H := by ext x; simp [S]
    rw [hDiff] at hSplit
    have hSplit' :
        (∑ x ∈ J, bareDegree G x) =
          (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := by
      simpa [S] using hSplit.symm
    have hCards := card_sdiff_add_card_inter J H
    change (J \ H).card + S.card = J.card at hCards
    have hBsum : 77 ≤
        (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := by
      calc
        77 ≤ ∑ x ∈ J, bareDegree G x := hB77
        _ = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := hSplit'
    omega
  have hGradeUpper :
      (∑ x ∈ S, bareDegree G x) ≤ 8 * S.card + 2 * p + q := by
    have hPoint (x : Fin 67) (hx : x ∈ S) :
        bareDegree G x ≤ 8 + 2 * (if bareDegree G x = 10 then 1 else 0) +
          (if bareDegree G x = 9 then 1 else 0) := by
      have hb := hGradeCap x hx
      split_ifs <;> omega
    have hh := sum_le_sum hPoint
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const, smul_eq_mul,
      hTenDouble,hNineCount] at hh
    simpa [Nat.mul_comm] using hh
  have hDeltaPoint (x : Fin 67) (hx : x ∈ S) :
      (if bareDegree G x = 10 then 3 else 0) +
        (if bareDegree G x = 9 then 1 else 0) ≤ 7 - spokes G H x := by
    by_cases hb10 : bareDegree G x = 10
    · have hc10 := hTenCap x (mem_inter.mp hx).2 hb10
      simp [hb10]
      omega
    · by_cases hb9 : bareDegree G x = 9
      · have hxH := (mem_inter.mp hx).2
        have hSpokeCap := c.spokesCap x hxH
        have h8not : spokes G H x ≠ 8 := by
          intro hh
          have hxU : x ∈ U := mem_filter.mpr ⟨hxH,hh⟩
          have hb8 := rank_eleven_four_eights_grade_eight c hH hAlpha hMany hxU
          omega
        have h7not : spokes G H x ≠ 7 := by
          intro hh
          have hb8 := rank_eleven_four_eights_seven_spoke_grade_le_eight c hH hAlpha hMany hxH hh
          omega
        have hSpokesLe6 : spokes G H x ≤ 6 := by omega
        simp [hb10,hb9]
        omega
      · simp [hb10,hb9]
  have hDeltaLower : 3 * p + q ≤ δ := by
    have hh := sum_le_sum hDeltaPoint
    rw [Finset.sum_add_distrib,hTenDefSum,hNineDefSum] at hh
    simpa [δ,sevenDeficit] using hh
  have hDelta5 : δ ≤ 5 := by omega
  have hT6 : S.card = 6 := by
    have hGain : 22 - 3 * S.card ≤ 2 * p + q := by omega
    have hGainMax : 2 * p + q ≤ 5 := by omega
    omega
  have hK3 : k = 3 := by
    have hGain : 4 ≤ 2 * p + q := by rw [hT6] at hHighLower; omega
    have hCost : 4 ≤ δ := le_trans hGain (by omega : 2 * p + q ≤ 3 * p + q) |>.trans hDeltaLower
    omega
  have hPPos : 1 ≤ p := by
    by_contra hn
    have hp0 : p = 0 := by omega
    have hRaw' : ∑ x ∈ J, bareDegree G x ≤ 76 := by
      rw [hT6] at hRaw
      change (∑ x ∈ J, bareDegree G x) + k ≤ 79 + p at hRaw
      rw [hK3,hp0] at hRaw
      omega
    omega
  have hProfileCounts : p = 1 ∧ q = 2 ∧ δ = 5 := by
    have hGain : 4 ≤ 2 * p + q := by rw [hT6] at hHighLower; omega
    omega
  rcases hProfileCounts with ⟨hp,hq,hDeltaEq⟩
  have hRawK : (∑ x ∈ J, bareDegree G x) + k ≤ 55 + 4 * S.card + p := by
    simpa [k,S,p] using hRaw
  have hBLe77 : (∑ x ∈ J, bareDegree G x) ≤ 77 := by
    rw [hT6,hK3,hp] at hRawK
    norm_num at hRawK
    omega
  have hBExact : (∑ x ∈ J, bareDegree G x) = 77 := by omega
  have hEffExcessExact :
      effective G J = 74 ∧ (∑ y ∈ univ \ J, (bareContacts G J y - 2)) = 3 := by
    rw [hBExact] at hRawIdentity
    have hCtr0 : 3 ≤ bareContacts G J u - 2 := by omega
    have hCtr : 3 ≤ (∑ y ∈ univ \ J, (bareContacts G J y - 2)) :=
      hCtr0.trans hEffExcess
    have hUpper : (∑ y ∈ univ \ J, (bareContacts G J y - 2)) ≤ 3 := by omega
    exact ⟨by omega, Nat.le_antisymm hUpper hCtr⟩
  have hExcessExact := hEffExcessExact.2
  have hCenterExact : bareContacts G J u = 5 := by
    have hCeil : bareContacts G J u - 2 ≤ 3 := by
      calc
        _ ≤ ∑ y ∈ univ \ J, (bareContacts G J y - 2) := hEffExcess
        _ = 3 := hExcessExact
    omega
  have hRetExact : bareContacts G (J \ H) u = 5 := by
    have hSub : (J \ H).filter (Bare G u) ⊆ J.filter (Bare G u) :=
      filter_subset_filter _ sdiff_subset
    have hLe := card_le_card hSub
    change bareContacts G (J \ H) u ≤ bareContacts G J u at hLe
    omega
  let d10 : Fin 67 → ℕ := fun x => if bareDegree G x = 10 then 3 else 0
  let d9 : Fin 67 → ℕ := fun x => if bareDegree G x = 9 then 1 else 0
  have hPointSum : (∑ x ∈ S, (d10 x + d9 x)) = 3 * p + q := by
    rw [Finset.sum_add_distrib]
    rw [show (∑ x ∈ S, d10 x) = 3 * p by simpa [d10] using hTenDefSum,
      show (∑ x ∈ S, d9 x) = q by simpa [d9] using hNineDefSum]
  have hPointEqSum :
      (∑ x ∈ S, (d10 x + d9 x)) = ∑ x ∈ S, (7 - spokes G H x) := by
    calc
      _ = 3 * p + q := hPointSum
      _ = δ := by omega
      _ = ∑ x ∈ S, (7 - spokes G H x) := by rfl
  have hPointEquality := (sum_eq_sum_iff_of_le hDeltaPoint).mp hPointEqSum
  have hV3 : (J ∩ U).card = 3 := by simpa [k] using hK3
  have hX3 : (S \ U).card = 3 := by
    have hVsub : J ∩ U ⊆ S := inter_subset_inter Subset.rfl isolates_subset
    have hPart := card_sdiff_add_card_eq_card hVsub
    have hEq : S \ (J ∩ U) = S \ U := by ext x; simp [S,U]; tauto
    rw [hEq,hT6,hV3] at hPart
    omega
  have hGrade10Spokes (x : Fin 67) (hx : x ∈ S) (hxU : x ∉ U)
      (hb10 : bareDegree G x = 10) : spokes G H x = 4 := by
    have he := hPointEquality x hx
    simp [hb10] at he
    omega
  have hGrade9Spokes (x : Fin 67) (hx : x ∈ S) (hxU : x ∉ U)
      (hb9 : bareDegree G x = 9) : spokes G H x = 6 := by
    have h7 : spokes G H x ≠ 7 := by
      intro hh
      have hb8 := rank_eleven_four_eights_seven_spoke_grade_le_eight c hH hAlpha hMany
        (mem_inter.mp hx).2 hh
      omega
    have he := hPointEquality x hx
    simp [hb9] at he
    omega
  have hTerminalBudget := rank_eleven_marked_budget_with_shortages c hH hAlpha hJ
    huH huJ hFloor
  change 74 + (H.filter fun y => spokes G H y = 8).card + bareContacts G (J \ H) u +
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
      (∑ y ∈ (H \ J).erase u,
        (2 - bareContacts G (J ∩ H) y -
          (if y ∈ H.filter fun z => spokes G H z = 8 then 1 else 0))) ≤
    (5 * J.card + 26 + (if spokes G H u = 8 then 1 else 0)) +
      2 * (J ∩ (H.filter fun y => spokes G H y = 8)).card at hTerminalBudget
  have hUcard : (H.filter fun y => spokes G H y = 8).card = 4 := by
    simpa [isolates] using hMany
  have hu8 : spokes G H u = 8 := (mem_filter.mp huU).2
  have hVUcard : (J ∩ H.filter fun y => spokes G H y = 8).card = 3 := by
    change (J ∩ U).card = 3
    exact hV3
  have hDeltaSumExact :
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) = 5 := by
    change (∑ x ∈ J ∩ H, (7 - spokes G H x)) = 5 at hDeltaEq
    exact hDeltaEq
  rw [hUcard,hSize,hRetExact,hDeltaSumExact,hu8,hVUcard] at hTerminalBudget
  have hNoShortage : ∀ x, x ≠ u → x ∈ H → x ∉ J →
      (2 - bareContacts G (J ∩ H) x -
        (if x ∈ H ∧ spokes G H x = 8 then 1 else 0)) = 0 := by
    norm_num [Nat.add_assoc] at hTerminalBudget
    exact hTerminalBudget.2
  have hOmittedContact (x : Fin 67) (hx : x ∈ (H \ J).erase u) (hxU : x ∉ U) :
      2 ≤ bareContacts G S x := by
    have hxParts := mem_erase.mp hx
    have hxH : x ∈ H := (mem_sdiff.mp hxParts.2).1
    have hxNotJ : x ∉ J := (mem_sdiff.mp hxParts.2).2
    have he := hNoShortage x hxParts.1 hxH hxNotJ
    have hxNotIso : ¬(x ∈ H ∧ spokes G H x = 8) := by
      rintro ⟨_, hsp⟩
      exact hxU (mem_filter.mpr ⟨hxH, hsp⟩)
    rw [if_neg hxNotIso] at he
    change 2 ≤ bareContacts G (J ∩ H) x
    omega
  have hRows :
      (∀ x ∈ S, x ∈ U → bareDegree G x = 8) ∧
      (∀ x ∈ S, x ∉ U →
        (bareDegree G x = 10 → spokes G H x = 4) ∧
        (bareDegree G x = 9 → spokes G H x = 6)) := by
    constructor
    · intro x hx hxU
      exact rank_eleven_four_eights_grade_eight c hH hAlpha hMany hxU
    · intro x hx hxU
      exact ⟨hGrade10Spokes x hx hxU, hGrade9Spokes x hx hxU⟩
  have hSU : S ∩ U = J ∩ U := by
    ext x
    simp only [S, mem_inter]
    constructor
    · rintro ⟨⟨hxJ,hxH⟩,hxU⟩
      exact ⟨hxJ,hxU⟩
    · rintro ⟨hxJ,hxU⟩
      exact ⟨⟨hxJ,isolates_subset hxU⟩,hxU⟩
  have hSV3 : (S ∩ U).card = 3 := by rw [hSU]; exact hV3
  have hp' : (S.filter fun x => bareDegree G x = 10).card = 1 := by simpa [p] using hp
  have hq' : (S.filter fun x => bareDegree G x = 9).card = 2 := by simpa [q] using hq
  have hPsub : S.filter (fun x => bareDegree G x = 10) ⊆ S \ U := by
    intro x hx
    have hxS := (mem_filter.mp hx).1
    have hxNotU : x ∉ U := by
      intro hxU
      have hx8 := hRows.1 x hxS hxU
      have hx10 := (mem_filter.mp hx).2
      omega
    exact mem_sdiff.mpr ⟨hxS,hxNotU⟩
  have hQsub : S.filter (fun x => bareDegree G x = 9) ⊆ S \ U := by
    intro x hx
    have hxS := (mem_filter.mp hx).1
    have hxNotU : x ∉ U := by
      intro hxU
      have hx8 := hRows.1 x hxS hxU
      have hx9 := (mem_filter.mp hx).2
      omega
    exact mem_sdiff.mpr ⟨hxS,hxNotU⟩
  have hPQdisj : Disjoint (S.filter (fun x => bareDegree G x = 10))
      (S.filter (fun x => bareDegree G x = 9)) := by
    refine disjoint_left.mpr ?_
    intro x hxP hxQ
    have h10 := (mem_filter.mp hxP).2
    have h9 := (mem_filter.mp hxQ).2
    omega
  have hClassUnion :
      (S.filter (fun x => bareDegree G x = 10)) ∪
        (S.filter (fun x => bareDegree G x = 9)) = S \ U := by
    apply eq_of_subset_of_card_le (Finset.union_subset hPsub hQsub)
    rw [card_union_of_disjoint hPQdisj, hp', hq', hX3]
  have hClass (x : Fin 67) (hx : x ∈ S) (hxU : x ∉ U) :
      bareDegree G x = 10 ∨ bareDegree G x = 9 := by
    have hxUnion : x ∈ S \ U := mem_sdiff.mpr ⟨hx,hxU⟩
    rw [← hClassUnion] at hxUnion
    rcases mem_union.mp hxUnion with hxP | hxQ
    · exact Or.inl (mem_filter.mp hxP).2
    · exact Or.inr (mem_filter.mp hxQ).2
  exact ⟨hSV3,hX3,hp',hq',hRows.1,hRows.2,hClass,hOmittedContact⟩

#print axioms rank_eleven_four_near_spoke_profile

end Erdos151.Order67
