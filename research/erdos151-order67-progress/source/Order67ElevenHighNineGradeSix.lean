import Order67AtMostFiveHighCommon
import Order67ElevenHighThirteenInitial
import Order67TenAnchorLinkCaps

/-! At independence nine, at most fourteen highs of bare degree at most six are impossible. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem outside_of_positive_bare_contacts {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hPos : 0 < bareContacts G I u) : u ∉ I := by
  intro hu
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (I.filter (Bare G u)).card from hPos)
  obtain ⟨hvI, huv⟩ := mem_filter.mp hv
  exact hI hu hvI huv.1.ne huv.1

open Classical in
private theorem nine_no_eight_retaining_five_with_two_lows
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hDegree : ∀ v, G.degree v ≤ 13) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hAlpha : G.indepNum = 9) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 6)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hI8 : I.card = 8)
    (hRetain : 5 ≤ bareContacts G I u) (hLow : 2 ≤ (I \ H).card) : False := by
  have huI := outside_of_positive_bare_contacts hI (by omega : 0 < bareContacts G I u)
  have hNonlocal : ¬ OrdinaryLocal G I := by
    intro hLocal
    have hOrd := ordinary_local_deficit_private_excess_bound (P := ∅) hG
      hI hLocal (empty_subset _) (by simp) (fun v _ => hDegree v)
    have hCharge := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    omega
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNonlocal
  have hJ9 : J.card = 9 := by rw [hStep.size, hI8]
  have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
  have hRetained (S : Finset (Fin 67)) (hS : S ⊆ I) : S.card - 1 ≤ (S ∩ J).card := by
    simpa using enlargement_chain_retains_lows hChain (empty_subset I) hS (by simp)
  have hBare := hRetained (I.filter (Bare G u)) (filter_subset _ _)
  have hBareSub : I.filter (Bare G u) ∩ J ⊆ J.filter (Bare G u) := fun v hv =>
    mem_filter.mpr ⟨(mem_inter.mp hv).2, (mem_filter.mp (mem_inter.mp hv).1).2⟩
  have hContact : 4 ≤ bareContacts G J u := by
    have hCard := card_le_card hBareSub
    change _ ≤ bareContacts G J u at hCard
    change bareContacts G I u - 1 ≤ _ at hBare
    omega
  have hJLow := hRetained (I \ H) sdiff_subset
  have hLowSub : (I \ H) ∩ J ⊆ J \ H := fun v hv =>
    mem_sdiff.mpr ⟨(mem_inter.mp hv).2, (mem_sdiff.mp (mem_inter.mp hv).1).2⟩
  have hLowCard := card_le_card hLowSub
  have huJ := outside_of_positive_bare_contacts hJ (by omega : 0 < bareContacts G J u)
  have hFloor := effective_floor_at_local_nine hG hNo14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ9.trans hAlpha.symm)) hJ9
  change 52 ≤ effective G J at hFloor
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ v ∈ J, bareDegree G v) = effective G J + _ at hRaw
  have hCap := independent_bare_sum_high_low_cap hLowGrade (I := J)
    (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter J H
  have hCharge := single_le_sum (s := univ \ J) (f := fun v => bareContacts G J v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huJ⟩)
  omega

open Classical in
private theorem nine_spokes_le_two_of_grade_six
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hDegree : ∀ v, G.degree v ≤ 13) (hAlpha : G.indepNum = 9)
    (hHighGrade : ∀ v ∈ H, 6 ≤ bareDegree G v)
    (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 6)
    {u : Fin 67} (hu : u ∈ H) : spokes G H u ≤ 2 := by
  by_contra! hLarge
  let A := (univ : Finset (Fin 67)).filter (Bare G u)
  let U := (univ \ insert u A).filter fun x => ordinaryContacts G A x = 0
  let K := univ \ insert u U
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ u
  have hA6 : A.card = 6 := le_antisymm (hGrade u hu) (hHighGrade u hu)
  have hOld (v : Fin 67) (hv : v ∈ A) : Bare G u v := (mem_filter.mp hv).2
  have hALeq : (A \ H).card = spokes G H u := by
    change (A \ H).card = ((lows H).filter (Bare G u)).card
    apply congrArg Finset.card
    ext x
    simp [A, lows, and_comm]
  have hReject {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ8 : J.card = 8)
      (hLost : (A \ J).card ≤ 1) (hLow : 2 ≤ (J \ H).card) : False := by
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ J.filter (Bare G u) := fun v hv =>
      mem_filter.mpr ⟨(mem_inter.mp hv).2, hOld v (mem_inter.mp hv).1⟩
    have hKeep := card_le_card hSub
    change _ ≤ bareContacts G J u at hKeep
    exact nine_no_eight_retaining_five_with_two_lows hG hNo14 hDegree hLowGrade
      hAlpha hGrade (u := u) hJ hJ8 (by omega) hLow
  have hUMiss (x : Fin 67) (hx : x ∈ U) (a : Fin 67) (ha : a ∈ A) : ¬ G.Adj x a := by
    intro hxa
    have hZero := (mem_filter.mp hx).2
    have hPos : 0 < ordinaryContacts G A x := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hxa⟩⟩
    omega
  have hUOutside (x : Fin 67) (hx : x ∈ U) : x ∉ A :=
    fun h => (mem_sdiff.mp (mem_filter.mp hx).1).2 (mem_insert_of_mem h)
  have hUClique : G.IsClique (U : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hNot
    let J := insert x (insert y A)
    have hJ : G.IsIndepSet J := indep_insert_of_misses
      (indep_insert_of_misses hA (hUMiss y hy)) (fun z hz => by
        rcases mem_insert.mp hz with rfl | hz
        · exact hNot
        · exact hUMiss x hx z hz)
    have hxJ : x ∉ insert y A := fun h =>
      (mem_insert.mp h).elim hxy (hUOutside x hx)
    have hJ8 : J.card = 8 := by
      dsimp [J]
      rw [card_insert_of_notMem hxJ, card_insert_of_notMem (hUOutside y hy), hA6]
    have hAJ : A ⊆ J := fun v hv => mem_insert_of_mem (mem_insert_of_mem hv)
    have hLow := card_le_card (sdiff_subset_sdiff_left H hAJ)
    have hLost : A \ J = ∅ := sdiff_eq_empty_iff_subset.mpr hAJ
    exact hReject hJ hJ8 (by simp [hLost]) (by omega)
  have hU3 : U.card ≤ 3 := by
    by_contra! hBig
    obtain ⟨Q, hQU, hQ4⟩ := exists_subset_card_eq (show 4 ≤ U.card by omega)
    exact hG Q ⟨hUClique.subset (coe_subset.mpr hQU), hQ4⟩
  have hAK : A ⊆ K := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro hDel
    rcases mem_insert.mp hDel with rfl | hU
    · exact G.irrefl (hOld _ hx).1
    · exact hUOutside x hU hx
  have hK63 : 63 ≤ K.card := by
    have hDel := card_insert_le u U
    have hSum := card_sdiff_add_card_inter (univ : Finset (Fin 67)) (insert u U)
    rw [univ_inter, card_univ, Fintype.card_fin] at hSum
    change K.card + (insert u U).card = 67 at hSum
    omega
  have hDom (x : Fin 67) (hx : x ∈ K \ A) : 0 < ordinaryContacts G A x := by
    by_contra! hZero
    obtain ⟨hxK, hxA⟩ := mem_sdiff.mp hx
    have hxDel := (mem_sdiff.mp hxK).2
    have hxu : x ≠ u := fun e => hxDel (mem_insert.mpr (Or.inl e))
    exact hxDel (mem_insert_of_mem (mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_insert.mp h).elim hxu hxA⟩, by omega⟩))
  have hFiber (a : Fin 67) (ha : a ∈ A) : (fiber G A (K \ A) a).card ≤ 5 := by
    let F := fiber G A (K \ A) a
    have hTri : G.CliqueFreeOn (F : Set (Fin 67)) 3 := by
      intro T hTF hTC
      exact hG _ (hTC.insert (a := a) fun v hv => (fiber_contact (hTF hv)).2.symm)
    apply triangleFree_independentTwo_card_le_five hTri
    intro T hTF hT
    by_contra! hBig
    obtain ⟨R, hRT, hR3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
    have hRF := hRT.trans hTF
    have hR := hT.mono (coe_subset.mpr hRT)
    have hPrivate (v : Fin 67) (hv : v ∈ R) : OrdinaryPrivateAt G A a v :=
      fiber_private (hRF hv) (mem_sdiff.mp (mem_filter.mp (hRF hv)).1).2
    let J := A.erase a ∪ R
    have hJ : G.IsIndepSet J := by
      intro x hx y hy hxy hAdj
      rcases mem_union.mp hx with hxA | hxR <;> rcases mem_union.mp hy with hyA | hyR
      · exact hA (mem_of_mem_erase hxA) (mem_of_mem_erase hyA) hxy hAdj
      · exact (hPrivate y hyR).2.2 x (mem_of_mem_erase hxA) (ne_of_mem_erase hxA) hAdj.symm
      · exact (hPrivate x hxR).2.2 y (mem_of_mem_erase hyA) (ne_of_mem_erase hyA) hAdj
      · exact hR hxR hyR hxy hAdj
    have hDisj : Disjoint (A.erase a) R := disjoint_left.mpr fun x hxA hxR =>
      (hPrivate x hxR).1 (mem_of_mem_erase hxA)
    have hJ8 : J.card = 8 := by
      dsimp [J]
      rw [card_union_of_disjoint hDisj, card_erase_of_mem ha, hA6, hR3]
    have hLost : A \ J ⊆ {a} := fun x hx => mem_singleton.mpr (by
      by_contra hne
      exact (mem_sdiff.mp hx).2 (mem_union_left _ (mem_erase.mpr ⟨hne, (mem_sdiff.mp hx).1⟩)))
    have hLowSub : A \ H ⊆ insert a (J \ H) := by
      intro x hx
      obtain ⟨hxA, hxH⟩ := mem_sdiff.mp hx
      by_cases e : x = a
      · exact mem_insert.mpr (Or.inl e)
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_union_left _ (mem_erase.mpr ⟨e, hxA⟩), hxH⟩)
    have hLowCard := (card_le_card hLowSub).trans (card_insert_le a (J \ H))
    have hLossCard := card_le_card hLost
    rw [card_singleton] at hLossCard
    exact hReject hJ hJ8 hLossCard (by omega)
  have hPriv : (oneContact G A (K \ A)).card ≤ 30 := by
    rw [← sum_fiber_sizes]
    simpa [hA6] using sum_le_sum (s := A) hFiber
  have hEach (a : Fin 67) (ha : a ∈ A) : ordinaryContacts G K a ≤ 12 := by
    have hOut : 0 < ordinaryContacts G (insert u U) a :=
      card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_insert_self _ _, (hOld a ha).1.symm⟩⟩
    have hSplit := ordinary_degree_high_low_partition G (insert u U) a
    change ordinaryContacts G K a + ordinaryContacts G (insert u U) a = G.degree a at hSplit
    have := hDegree a
    omega
  have hTotal : (∑ a ∈ A, ordinaryContacts G K a) ≤ 72 := by
    simpa [hA6] using sum_le_sum (s := A) hEach
  have hInc := induced_incidence_bound hA hAK hDom
  omega

open Classical in
theorem nine_impossible_of_bare_grade_le_six_of_at_most_fourteen_highs
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hHMax : H.card ≤ 14) (hAlpha : G.indepNum = 9)
    (hHighGrade : ∀ v ∈ H, 6 ≤ bareDegree G v)
    (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 6) :
    False := by
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hI9 := hI.card_eq.trans hAlpha
  have hInd := hI.isIndepSet
  have hFloor := effective_floor_at_local_nine hG hNo14 hInd
    (ordinary_local_of_maximum_independent hInd hI.card_eq) hI9
  change 52 ≤ effective G I at hFloor
  have hPack := effective_sum_add_low_contacts_to_highs_le (H := H) hInd
    (fun v hv => hLowGrade v (mem_sdiff.mp hv).2)
  change effective G I + _ ≤ 5 * (I \ H).card +
    (∑ v ∈ I ∩ H, spokes G H v) + 2 * (H \ I).card at hPack
  have hSpokeSum : (∑ v ∈ I ∩ H, spokes G H v) ≤ 2 * (I ∩ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := I ∩ H) fun v hv =>
      nine_spokes_le_two_of_grade_six hG hNo14 hDegree hAlpha hHighGrade hLowGrade hGrade
        (mem_inter.mp hv).2)
  have hRaw := bareDegree_sum_eq_effective_add_excess hInd
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCap := independent_bare_sum_high_low_cap hLowGrade (I := I)
    (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  have hHigh : (H \ I).card + (I ∩ H).card = H.card := by
    rw [inter_comm I H, card_sdiff_add_card_inter]
  omega

open Classical in
theorem Context.nine_impossible_of_bare_grade_le_six (c : Context G H)
    (hAlpha : G.indepNum = 9) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 6) : False :=
  nine_impossible_of_bare_grade_le_six_of_at_most_fourteen_highs c.fourFree c.no14
    (c.eleven.le.trans (by decide)) hAlpha c.highGrade c.lowGrade hGrade

#print axioms nine_impossible_of_bare_grade_le_six_of_at_most_fourteen_highs
#print axioms Context.nine_impossible_of_bare_grade_le_six

end Erdos151.Order67.ElevenHighThirteen
