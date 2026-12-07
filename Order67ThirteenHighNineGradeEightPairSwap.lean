import Order67ThirteenHighNineGradeEightPrivate
import Order67ThirteenHighNineGradeEightDominates
import Order67ManyHighNineEightSixSwap

/-! No non-adjacent private pair at a grade-eight bare set with five low spokes. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- At thirteen highs, a grade-eight high with at least five low bare spokes has
clique ordinary private fibres at its bare neighbourhood. -/
theorem grade_eight_no_private_pair_of_five_low_spokes
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 9)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) (hu8 : bareDegree G u = 8)
    (hc : 5 ≤ spokes G H u)
    {a x y : Fin 67}
    (ha : a ∈ (univ.filter (Bare G u)))
    (hx : OrdinaryPrivateAt G (univ.filter (Bare G u)) a x)
    (hy : OrdinaryPrivateAt G (univ.filter (Bare G u)) a y)
    (hxy : x ≠ y) (hMiss : ¬ G.Adj x y) : False := by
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
  have hu_ne_a : u ≠ a := fun h => huA (h ▸ ha)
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
  have hxLow : x ∉ H := by
    intro hxH
    have hxS : x ∈ S := mem_inter.mpr ⟨mem_insert_self _ _, hxH⟩
    have hxnotB : ¬ Bare G u x := fun hb => hx.1 (mem_filter.mpr ⟨mem_univ _, hb⟩)
    have hlt : (S.filter (Bare G u)).card < S.card := by
      have hSub : S.filter (Bare G u) ⊆ S.erase x := by
        intro z hz
        exact mem_erase.mpr ⟨fun hzx => hxnotB (hzx ▸ (mem_filter.mp hz).2),
          (mem_filter.mp hz).1⟩
      calc (S.filter (Bare G u)).card ≤ (S.erase x).card := card_le_card hSub
        _ < S.card := by
            rw [card_erase_of_mem hxS]
            have := card_pos.mpr ⟨x, hxS⟩
            omega
    change bareContacts G S u < S.card at hlt
    omega
  have hyLow : y ∉ H := by
    intro hyH
    have hyS : y ∈ S := mem_inter.mpr
      ⟨mem_insert_of_mem (mem_insert_self _ _), hyH⟩
    have hynotB : ¬ Bare G u y := fun hb => hy.1 (mem_filter.mpr ⟨mem_univ _, hb⟩)
    have hlt : (S.filter (Bare G u)).card < S.card := by
      have hSub : S.filter (Bare G u) ⊆ S.erase y := by
        intro z hz
        exact mem_erase.mpr ⟨fun hzy => hynotB (hzy ▸ (mem_filter.mp hz).2),
          (mem_filter.mp hz).1⟩
      calc (S.filter (Bare G u)).card ≤ (S.erase y).card := card_le_card hSub
        _ < S.card := by
            rw [card_erase_of_mem hyS]
            have := card_pos.mpr ⟨y, hyS⟩
            omega
    change bareContacts G S u < S.card at hlt
    omega
  have hSSub : S ⊆ A ∩ H := by
    intro z hz
    obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
    rcases mem_insert.mp hzJ with hzx | hzJ
    · exact absurd (hzx ▸ hzH) hxLow
    rcases mem_insert.mp hzJ with hzy | hzJ
    · exact absurd (hzy ▸ hzH) hyLow
    · exact mem_inter.mpr ⟨mem_of_mem_erase hzJ, hzH⟩
  have hSLe : S.card ≤ 3 := by
    have hSleA : S.card ≤ (A ∩ H).card := card_le_card hSSub
    have hAH : bareContacts G H u = (A ∩ H).card := by
      change (H.filter (Bare G u)).card = (A ∩ H).card
      congr 1
      ext z
      simp [A, and_comm]
    have hSplit := bare_grade_spoke_split (G := G) (H := H) u
    change bareDegree G u = spokes G H u + bareContacts G H u at hSplit
    omega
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
  have hSdef : S.card = (J ∩ H).card := rfl
  omega

#print axioms grade_eight_no_private_pair_of_five_low_spokes

end Erdos151.Order67.ElevenHighThirteen
