import Order67ThirteenHighTenLowDegreeFinalEight

/-! Replace one or two anchors to retain a fifth spoke of the actual high root. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts four_clique_absurd)
open ElevenHighThirteen (spokes lows)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {x : Fin 67}

private theorem replacement_with_retained_lows (ctx : ManyHigh.Context G H)
    (hJ : G.IsIndepSet J) (hEight : J.card = 8) (hJLow : J ⊆ lows H)
    (hLoc : OrdinaryLocal G J)
    (hPair : ∀ a ∈ J, ∃ y z, y ≠ z ∧ G.Adj y z ∧ OrdinaryPrivateAt G J a y ∧ OrdinaryPrivateAt G J a z)
    {C : Finset (Fin 67)} (hCJ : C ⊆ J) {y : Fin 67} (hyJ : y ∉ J) (hyLow : y ∈ lows H)
    (hM2 : ordinaryContacts G J y ≤ 2) (hyC : ∀ v ∈ C, ¬ G.Adj y v) :
    ∃ K : Finset (Fin 67), G.IsIndepSet K ∧ K.card = 8 ∧ (K ∩ H).card ≤ 1 ∧ y ∈ K ∧ C ⊆ K := by
  let M := J.filter (G.Adj y)
  let R := J \ M
  change M.card ≤ 2 at hM2
  obtain ⟨a,haJ,hya⟩ := hLoc.1 y hyJ
  have haM : a ∈ M := mem_filter.mpr ⟨haJ,hya⟩
  have hMpos : 0 < M.card := card_pos.mpr ⟨a,haM⟩
  have hRsub : R ⊆ J := sdiff_subset
  have hRLow : R ⊆ lows H := hRsub.trans hJLow
  have hRSize : R.card = 8 - M.card := by
    rw [show R = J \ M from rfl,card_sdiff_of_subset (show M ⊆ J from filter_subset _ _),hEight]
  have hRInd := hJ.mono (coe_subset.mpr hRsub)
  have hyR : y ∉ R := fun h => hyJ (hRsub h)
  have hyMiss (z : Fin 67) (hz : z ∈ R) : ¬ G.Adj y z := fun h =>
    (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hRsub hz,h⟩)
  have hCsub : C ⊆ R := fun z hz => mem_sdiff.mpr ⟨hCJ hz,fun h => hyC z hz (mem_filter.mp h).2⟩
  by_cases hOne : M.card = 1
  · let K := insert y R
    have hLow : K ⊆ lows H := insert_subset hyLow hRLow
    have hK8 : K.card = 8 := by rw [show K = insert y R from rfl,card_insert_of_notMem hyR,hRSize,hOne]
    have hKW : (K ∩ H).card ≤ 1 := by rw [AtMostFiveHigh.low_inter_empty hLow,card_empty]; decide
    exact ⟨K,indep_insert_of_misses hRInd hyMiss,hK8,hKW,mem_insert_self _ _,hCsub.trans (subset_insert _ _)⟩
  · have hTwo : M.card = 2 := by omega
    obtain ⟨v,w,hvw,hvwAdj,hv,hw⟩ := hPair a haJ
    have hPick : ∃ z, OrdinaryPrivateAt G J a z ∧ ¬ G.Adj y z := by
      by_cases hyv : G.Adj y v
      · exact ⟨w,hw,fun hyw => four_clique_absurd ctx.fourFree hv.2.1.symm hw.2.1.symm hvwAdj hya hyv hyw⟩
      · exact ⟨v,hv,hyv⟩
    obtain ⟨z,hz,hyz⟩ := hPick
    have hzY : z ≠ y := by
      intro h
      subst z
      have hSub : M ⊆ {a} := fun v hvM => mem_singleton.mpr (by
        by_contra hne
        exact hz.2.2 v (mem_filter.mp hvM).1 hne (mem_filter.mp hvM).2)
      have hC := card_le_card hSub
      rw [card_singleton] at hC
      omega
    have hzR : z ∉ R := fun h => hz.1 (hRsub h)
    have hzMiss (v : Fin 67) (hvR : v ∈ R) : ¬ G.Adj z v :=
      hz.2.2 v (hRsub hvR) (fun h => (mem_sdiff.mp hvR).2 (h.symm ▸ haM))
    let K := insert y (insert z R)
    have hyRest : y ∉ insert z R := fun h => (mem_insert.mp h).elim (fun h' => hzY h'.symm) hyR
    have hK8 : K.card = 8 := by
      rw [show K = insert y (insert z R) from rfl,card_insert_of_notMem hyRest,card_insert_of_notMem hzR,hRSize,hTwo]
    have hKInd := indep_insert_of_misses (indep_insert_of_misses hRInd hzMiss) (fun v hv =>
      (mem_insert.mp hv).elim (fun h => h.symm ▸ hyz) (fun h => hyMiss v h))
    have hWsub : K ∩ H ⊆ {z} := by
      intro v hv
      obtain ⟨hvK,hvH⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvK with rfl | h
      · exact False.elim ((mem_sdiff.mp hyLow).2 hvH)
      · rcases mem_insert.mp h with rfl | hvR
        · exact mem_singleton_self _
        · exact False.elim ((mem_sdiff.mp (hRLow hvR)).2 hvH)
    have hKW : (K ∩ H).card ≤ 1 := (card_le_card hWsub).trans_eq (card_singleton z)
    exact ⟨K,hKInd,hK8,hKW,mem_insert_self _ _,hCsub.trans ((subset_insert _ _).trans (subset_insert _ _))⟩

theorem low_eight_four_spokes_of_six_impossible (ctx : ManyHigh.Context G H)
    (hAlpha : G.indepNum = 10) (hGrade : ∀ z ∈ H, bareDegree G z ≤ 7)
    (hJ : G.IsIndepSet J) (hEight : J.card = 8) (hJLow : J ⊆ lows H)
    (hxH : x ∈ H) (hx6 : spokes G H x = 6) (hRetained : 4 ≤ bareContacts G J x) : False := by
  let C := J.filter (Bare G x)
  let V := (lows H).filter (Bare G x)
  have hxJ : x ∉ J := fun h => (mem_sdiff.mp (hJLow h)).2 hxH
  have hWidth : (J ∩ H).card ≤ 1 := by
    rw [AtMostFiveHigh.low_inter_empty hJLow,card_empty]
    decide
  have hC4 : C.card = 4 := by
    have hAtLeast : 4 ≤ C.card := hRetained
    by_contra! hne
    have hFive : 5 ≤ bareContacts G J x := by change 5 ≤ C.card; omega
    exact narrow_eight_no_five_retained_of_grade_seven ctx hAlpha hGrade hJ hEight hWidth hxJ hFive
  have hV6 : V.card = 6 := hx6
  obtain ⟨y,hyV,hyJ⟩ : ∃ y ∈ V, y ∉ J := by
    by_contra! h
    have hSub : V ⊆ C := fun z hz => mem_filter.mpr ⟨h z hz,(mem_filter.mp hz).2⟩
    have := card_le_card hSub
    omega
  obtain ⟨hyLow,hxy⟩ := mem_filter.mp hyV
  have hyX : y ≠ x := hxy.1.ne.symm
  have hLoc := eight_width_le_one_local_of_grade_seven ctx hAlpha hGrade hJ hEight hWidth
  obtain ⟨hOther,hPair⟩ := local_eight_four_contact_private_pairs ctx hJ hEight hLoc hxJ hRetained
  have hyMiss (v : Fin 67) (hv : v ∈ C) : ¬ G.Adj y v :=
    fun h => (mem_filter.mp hv).2.2 ⟨y,hxy.1.symm,h⟩
  obtain ⟨K,hK,hK8,hKW,hyK,hCK⟩ := replacement_with_retained_lows ctx hJ hEight hJLow
    hLoc hPair (filter_subset _ _) hyJ hyLow (hOther y hyJ hyX) hyMiss
  have hxK : x ∉ K := fun h => hK h hyK hxy.1.ne hxy.1
  have hSub : insert y C ⊆ K.filter (Bare G x) := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hvC
    · exact mem_filter.mpr ⟨hyK,hxy⟩
    · exact mem_filter.mpr ⟨hCK hvC,(mem_filter.mp hvC).2⟩
  have hFive := card_le_card hSub
  have hyC : y ∉ C := fun h => hyJ (mem_filter.mp h).1
  rw [card_insert_of_notMem hyC,hC4] at hFive
  exact narrow_eight_no_five_retained_of_grade_seven ctx hAlpha hGrade hK hK8 hKW hxK hFive

#print axioms low_eight_four_spokes_of_six_impossible
end Erdos151.Order67.RankTenJoint
