import Order67ThirteenHighNineGradeSevenSelectedBounds
import Order67ThirteenHighNineGradeEightSaturate
import Order67ThirteenHighNineGradeEightPairSwap

/-! Selected types in the tight pair-swap configuration at thirteen highs. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- In the `c ≤ 4` private-pair configuration the swapped nine-set has six
high anchors, one low retained anchor, and all six high anchors have bare
degree seven. -/
theorem grade_eight_pair_types_thirteen
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 9)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) (hu8 : bareDegree G u = 8)
    (hc4 : spokes G H u ≤ 4)
    {a x y : Fin 67}
    (ha : a ∈ (univ.filter (Bare G u)))
    (hx : OrdinaryPrivateAt G (univ.filter (Bare G u)) a x)
    (hy : OrdinaryPrivateAt G (univ.filter (Bare G u)) a y)
    (hxy : x ≠ y) (hMiss : ¬ G.Adj x y) :
    ((insert x (insert y (((univ : Finset (Fin 67)).filter (Bare G u)).erase a))) ∩ H).card = 6 ∧
      (∀ v ∈ (insert x (insert y (((univ : Finset (Fin 67)).filter (Bare G u)).erase a))) ∩ H,
        bareDegree G v = 7) ∧
      bareContacts G ((insert x (insert y (((univ : Finset (Fin 67)).filter (Bare G u)).erase a))) \ H) u = 1 := by
  classical
  let A := (univ : Finset (Fin 67)).filter (Bare G u)
  change a ∈ A at ha
  change OrdinaryPrivateAt G A a x at hx
  change OrdinaryPrivateAt G A a y at hy
  have hA8 : A.card = 8 := hu8
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ u
  have hOld (z : Fin 67) (hz : z ∈ A) : Bare G u z := (mem_filter.mp hz).2
  have huA : u ∉ A := fun h => G.irrefl (hOld u h).1
  let J := insert x (insert y (A.erase a))
  obtain ⟨hJ, hSize⟩ := swap_two hA ha hx hy hxy hMiss
  change J.card = A.card + 1 at hSize
  have hJ9 : J.card = 9 := by omega
  have hxOther : ∃ b ∈ A, b ≠ a := by
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (A.erase a).card by
      rw [card_erase_of_mem ha, hA8]; omega)
    exact ⟨b, mem_of_mem_erase hb, ne_of_mem_erase hb⟩
  have hxu : u ≠ x := by
    intro hux
    obtain ⟨b, hbA, hba⟩ := hxOther
    exact hx.2.2 b hbA hba (hux ▸ (hOld b hbA).1)
  have hyu : u ≠ y := by
    intro huy
    obtain ⟨b, hbA, hba⟩ := hxOther
    exact hy.2.2 b hbA hba (huy ▸ (hOld b hbA).1)
  have huJ : u ∉ J := by
    intro h
    rcases mem_insert.mp h with hux | h
    · exact hxu hux
    rcases mem_insert.mp h with huy | h
    · exact hyu huy
    · exact huA (mem_of_mem_erase h)
  have hOrdLow : ∀ v ∈ H,
      ordinaryContacts G (lows H) v ≤ 5 + 3 * (8 - bareDegree G v) :=
    fun v hv => grade_eight_ordinary_low_cap_thirteen hG hNo14 hH hAlpha
      hHigh hLow hSpokes hGrade hv
  have hDom := grade_eight_dominates_thirteen hG hNo14 hH hAlpha
    hHigh hLow hSpokes hGrade hu hu8
  have hPriv := nine_private_count_after_pair_swap_le_sixteen hG hAlpha
    hA hA8 hDom ha hx hy hxy hMiss
  have hPriv16 : (oneContact G J (univ \ J)).card ≤ 16 := by
    simpa [oneContact, ordinaryContacts, J, A] using hPriv
  have hKeep : 7 ≤ bareContacts G J u := by
    have hSub : A.erase a ⊆ J.filter (Bare G u) := fun z hz =>
      mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hz),
        (mem_filter.mp (mem_of_mem_erase hz)).2⟩
    have hCard := card_le_card hSub
    rw [card_erase_of_mem ha, hA8] at hCard
    change 7 ≤ (J.filter (Bare G u)).card
    omega
  have hBud := nine_retained_thirteen_budget_private hG hNo14 hH hAlpha
    hLow hGrade hOrdLow hJ hJ9 hPriv16 hu huJ
  let S := J ∩ H
  let q := bareContacts G (J \ H) u
  change S.card + q + 3 * bareContacts G J u ≤ 28 at hBud
  have hr7 : bareContacts G J u = 7 := by
    have hLe : bareContacts G J u ≤ 7 := by
      change (J.filter (Bare G u)).card ≤ 7
      have hSub : J.filter (Bare G u) ⊆ A.erase a := by
        intro z hz
        obtain ⟨hzJ, hzB⟩ := mem_filter.mp hz
        have hzA : z ∈ A := mem_filter.mpr ⟨mem_univ _, hzB⟩
        have hzne : z ≠ a := by
          intro hza
          subst z
          rcases mem_insert.mp hzJ with hax | hzJ
          · exact hx.1 (hax ▸ ha)
          rcases mem_insert.mp hzJ with hay | hzJ
          · exact hy.1 (hay ▸ ha)
          · exact (mem_erase.mp hzJ).1 rfl
        exact mem_erase.mpr ⟨hzne, hzA⟩
      have hcard := card_le_card hSub
      rw [card_erase_of_mem ha, hA8] at hcard
      exact hcard
    omega
  have hPart := bareContacts_partition (I := J) (H := H) (G := G) u
  change q + bareContacts G S u = bareContacts G J u at hPart
  have hLeS : bareContacts G S u ≤ S.card := by
    change (S.filter (Bare G u)).card ≤ S.card
    exact card_filter_le _ _
  have hEq : bareContacts G S u = S.card := by omega
  have hSq : S.card + q ≤ 7 := by omega
  have hTight : S.card + q = 7 := by omega
  obtain ⟨hSat, hFeq⟩ := nine_saturates_thirteen_of_tight_budget
    hG hNo14 hH hAlpha hLow hGrade hOrdLow hJ hJ9 hPriv16 hu huJ hr7 hTight
  have hFilterEq : S.filter (Bare G u) = S := by
    refine eq_of_subset_of_card_le (filter_subset _ _) ?_
    change S.card ≤ bareContacts G S u
    rw [hEq]
  have hBareSpoke (v : Fin 67) (hv : v ∈ S) : Bare G u v := by
    have hv' : v ∈ S.filter (Bare G u) := by rw [hFilterEq]; exact hv
    exact (mem_filter.mp hv').2
  have hball (v : Fin 67) (hv : v ∈ S) : bareDegree G v = 7 := by
    have hvH : v ∈ H := (mem_inter.mp hv).2
    have hcap := hSat v hv
    have hsplit := bare_grade_spoke_split (G := G) (H := H) v
    change bareDegree G v = spokes G H v + bareContacts G H v at hsplit
    have hbHigh := hHigh v hvH
    have hbGrade := hGrade v hvH
    have hb6 : bareDegree G v ≠ 6 := by
      intro h6
      have hHighBare : 1 ≤ bareContacts G H v := by
        change 1 ≤ (H.filter (Bare G v)).card
        exact card_pos.mpr ⟨u, mem_filter.mpr ⟨hu,
          ⟨(hBareSpoke v hv).1.symm,
            fun ⟨z, hzu, hzv⟩ => (hBareSpoke v hv).2 ⟨z, hzv, hzu⟩⟩⟩⟩
      have hc5 : spokes G H v ≤ 5 := by omega
      have hle10 := grade_six_low_contacts_le_ten hG hNo14 hAlpha hLow
        hGrade hSpokes h6 hc5
      omega
    have hb8 : bareDegree G v ≠ 8 := by
      intro h8
      have hle4 := grade_eight_low_contacts_le_four hG hNo14 hH hAlpha
        hHigh hLow hSpokes hGrade hvH h8
      omega
    omega
  have hFcard : (∑ v ∈ S, (8 - bareDegree G v)) = S.card := by
    rw [show (∑ v ∈ S, (8 - bareDegree G v)) = ∑ _v ∈ S, (1 : Nat) from
      sum_congr rfl (fun v hv => by rw [hball v hv])]
    simp
  have hF6 : (∑ v ∈ S, (8 - bareDegree G v)) = 3 * S.card - 12 := by
    simpa [S] using hFeq
  have hFloorJ : 52 ≤ effective G J :=
    effective_floor_at_local_nine hG hNo14 hJ
      (ordinary_local_of_maximum_independent hJ (hJ9.trans hAlpha.symm)) hJ9
  have hEx := single_le_sum (s := univ \ J) (f := fun v => bareContacts G J v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huJ⟩)
  have hexEq : (∑ y_1 ∈ univ \ insert x (insert y (A.erase a)),
      (bareContacts G (insert x (insert y (A.erase a))) y_1 - 2)) =
      ∑ v ∈ univ \ J, (bareContacts G J v - 2) := rfl
  have hRawJ := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ v ∈ J, bareDegree G v) = effective G J + _ at hRawJ
  have hB57 : 57 ≤ ∑ v ∈ J, bareDegree G v := by omega
  have hSumLowJ := sum_le_sum (s := J \ H) (g := fun _ => 5)
    (fun v hv => hLow v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hSumLowJ
  have hSumHighJ : (∑ v ∈ J ∩ H, bareDegree G v) ≤ 8 * (J ∩ H).card := by
    calc
      _ ≤ ∑ _v ∈ J ∩ H, (8 : Nat) := sum_le_sum (s := J ∩ H)
        (fun v hv => hGrade v (mem_inter.mp hv).2)
      _ = 8 * (J ∩ H).card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  have hSplitJ := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplitJ
  have hPartJ := card_sdiff_add_card_inter J H
  have hB45 : (∑ v ∈ J, bareDegree G v) ≤ 45 + 3 * (J ∩ H).card := by
    have hCard : (J \ H).card + (J ∩ H).card = 9 := by omega
    omega
  have hSge : 4 ≤ S.card := by
    have hSdef : S.card = (J ∩ H).card := rfl
    omega
  have hS6 : S.card = 6 := by omega
  have hLit : (insert x (insert y (A.erase a)) ∩ H).card = 6 := by
    simpa [S, J, A] using hS6
  have hq1 : q = 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · exact hLit
  · intro v hv
    exact hball v (by simpa [S, J, A] using hv)
  · simpa [q, J, A] using hq1

#print axioms grade_eight_pair_types_thirteen

end Erdos151.Order67.ElevenHighThirteen
