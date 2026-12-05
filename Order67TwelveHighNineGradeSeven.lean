import Order67TwelveHighNineGradeSevenSmall
import Order67ElevenHighNineGradeSix
import Order67TenHighGradeSeven

/-! At ordinary independence nine, twelve highs cannot all have bare degree at most seven. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem selected_bare_high_neighbors_omitted {I : Finset (Fin 67)} {v : Fin 67}
    (hI : G.IsIndepSet I) (hv : v ∈ I) : H.filter (Bare G v) ⊆ H \ I := by
  intro w hw
  obtain ⟨hwH, hvw⟩ := mem_filter.mp hw
  exact mem_sdiff.mpr ⟨hwH, fun h => hI hv h hvw.1.ne hvw.1⟩

open Classical in
private theorem twelve_nine_grade_seven_budgets
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hH : H.card = 12)
    (hAlpha : G.indepNum = 9) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    {d : Nat} (hSeven : ∀ v ∈ H, bareDegree G v = 7 → spokes G H v + d ≤ 6)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI9 : I.card = 9) :
    let S := I ∩ H
    let T := S.filter fun v => bareDegree G v = 7
    52 + (∑ v ∈ univ \ I, (bareContacts G I v - 2)) ≤ 45 + S.card + T.card ∧
      52 + S.card + d * T.card ≤ 69 := by
  let S := I ∩ H
  let T := S.filter fun v => bareDegree G v = 7
  change 52 + (∑ v ∈ univ \ I, (bareContacts G I v - 2)) ≤ 45 + S.card + T.card ∧
    52 + S.card + d * T.card ≤ 69
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  have hHigh : (H \ I).card + S.card = 12 := by
    rw [show S = H ∩ I from inter_comm I H, card_sdiff_add_card_inter, hH]
  have hFloor := effective_floor_at_local_nine hG hNo14 hI
    (ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)) hI9
  change 52 ≤ effective G I at hFloor
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hSplit := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  change (∑ v ∈ I \ H, bareDegree G v) + (∑ v ∈ S, bareDegree G v) = _ at hSplit
  have hLow : (∑ v ∈ I \ H, bareDegree G v) ≤ 5 * (I \ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := I \ H) (fun v hv => hLowGrade v (mem_sdiff.mp hv).2)
  have hRawGrade : (∑ v ∈ S, bareDegree G v) ≤ 6 * S.card + T.card := by
    have hAt (v : Fin 67) (hv : v ∈ S) :
        bareDegree G v ≤ 6 + if bareDegree G v = 7 then 1 else 0 := by
      have := hGrade v (mem_inter.mp hv).2
      split <;> omega
    have hCap := sum_le_sum hAt
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hCap
    simpa [T, Nat.mul_comm] using hCap
  have hSpokeGrade : (∑ v ∈ S, spokes G H v) + d * T.card ≤ 6 * S.card := by
    have hAt (v : Fin 67) (hv : v ∈ S) :
        spokes G H v + (if bareDegree G v = 7 then d else 0) ≤ 6 := by
      split
      · exact hSeven v (mem_inter.mp hv).2 (by assumption)
      · simpa using hSpokes v (mem_inter.mp hv).2
    have hCap := sum_le_sum hAt
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul] at hCap
    simpa [T, Nat.mul_comm] using hCap
  have hPack := effective_sum_add_low_contacts_to_highs_le (H := H) hI
    (fun v hv => hLowGrade v (mem_sdiff.mp hv).2)
  change effective G I + _ ≤ 5 * (I \ H).card + (∑ v ∈ S, spokes G H v) +
    2 * (H \ I).card at hPack
  constructor <;> omega

open Classical in
private theorem twelve_nine_retained_five_profile
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hH : H.card = 12)
    (hAlpha : G.indepNum = 9) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    (hSeven : ∀ v ∈ H, bareDegree G v = 7 → spokes G H v ≤ 3)
    {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (huI : u ∉ I)
    (hKeep : 5 ≤ bareContacts G I u) :
    7 ≤ (I ∩ H).card ∧ bareContacts G I u ≤ 5 := by
  let S := I ∩ H
  let T := S.filter fun v => bareDegree G v = 7
  let W := H \ I
  have hWidth : S.card ≤ 9 := (card_le_card inter_subset_left).trans_eq hI9
  have hHigh : W.card + S.card = 12 := by
    change (H \ I).card + (I ∩ H).card = 12
    rw [inter_comm I H, card_sdiff_add_card_inter, hH]
  obtain ⟨hRaw, hMark⟩ := twelve_nine_grade_seven_budgets hG hNo14 hH hAlpha hLowGrade
    hSpokes hGrade (d := 3) (fun v hv hv7 => by have := hSeven v hv hv7; omega) hI hI9
  change 52 + (∑ v ∈ univ \ I, (bareContacts G I v - 2)) ≤ 45 + S.card + T.card at hRaw
  change 52 + S.card + 3 * T.card ≤ 69 at hMark
  have hRoot := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < T.card by omega)
  have hSend (x : Fin 67) (hx : x ∈ T) : 4 ≤ bareContacts G H x := by
    obtain ⟨hxS, hx7⟩ := mem_filter.mp hx
    have hSpoke := hSeven x (mem_inter.mp hxS).2 hx7
    have hSplit := bare_grade_spoke_split (G := G) (H := H) x
    omega
  have hOmitted (x : Fin 67) (hx : x ∈ T) : H.filter (Bare G x) ⊆ W :=
    selected_bare_high_neighbors_omitted hI (mem_inter.mp (mem_filter.mp hx).1).1
  have hWMin : 4 ≤ W.card := (hSend v hv).trans (card_le_card (hOmitted v hv))
  have hWidthMin : 7 ≤ S.card := by omega
  refine ⟨hWidthMin, ?_⟩
  by_contra! hSix
  have hS8 : S.card = 8 := by omega
  have hT3 : T.card = 3 := by omega
  have hW4 : W.card = 4 := by omega
  have hEvery (w : Fin 67) (hw : w ∈ W) : 3 ≤ bareContacts G I w := by
    rw [← hT3]
    apply card_le_card
    intro x hx
    have hEq : H.filter (Bare G x) = W := eq_of_subset_of_card_le (hOmitted x hx) (by
      change W.card ≤ bareContacts G H x
      rw [hW4]
      exact hSend x hx)
    have hxw := (mem_filter.mp (hEq.symm ▸ hw)).2
    exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).1,
      ⟨hxw.1.symm, fun ⟨z, hzw, hzx⟩ => hxw.2 ⟨z, hzx, hzw⟩⟩⟩
  obtain ⟨w, hw, hwu⟩ : ∃ w ∈ W, w ≠ u := by
    by_contra! hAll
    have hSub : W ⊆ {u} := fun w hw => mem_singleton.mpr (hAll w hw)
    have hCard := card_le_card hSub
    rw [hW4, card_singleton] at hCard
    omega
  have hPair : insert u ({w} : Finset (Fin 67)) ⊆ univ \ I := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_sdiff.mpr ⟨mem_univ _, huI⟩
    · rw [mem_singleton.mp hx]
      exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hw).2⟩
  have hExcess := sum_le_sum_of_subset_of_nonneg (f := fun v => bareContacts G I v - 2)
    hPair (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (show u ∉ ({w} : Finset (Fin 67)) by simpa using hwu.symm), sum_singleton] at hExcess
  have := hEvery w hw
  omega

open Classical in
private theorem twelve_nine_grade_seven_spokes_le_two
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hH : H.card = 12)
    (hAlpha : G.indepNum = 9) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    (hSeven : ∀ v ∈ H, bareDegree G v = 7 → spokes G H v ≤ 3)
    (hDegree : ∀ v, G.degree v ≤ 13)
    {u : Fin 67} (hu7 : bareDegree G u = 7) : spokes G H u ≤ 2 := by
  by_contra! hBig
  let A := (univ : Finset (Fin 67)).filter (Bare G u)
  let K := (univ : Finset (Fin 67)) \ {u}
  have hA7 : A.card = 7 := hu7
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ u
  have hOld (v : Fin 67) (hv : v ∈ A) : Bare G u v := (mem_filter.mp hv).2
  have huA : u ∉ A := fun h => G.irrefl (hOld u h).1
  have hAK : A ⊆ K := fun v hv => mem_sdiff.mpr ⟨mem_univ _,
    fun h => huA ((mem_singleton.mp h) ▸ hv)⟩
  have hAWidth : (A ∩ H).card ≤ 4 := by
    have hWidth := TenHighThirteen.nine_bare_neighborhood_width (G := G) (H := H) u
    change (A ∩ H).card + spokes G H u = bareDegree G u at hWidth
    omega
  have hKeep (J : Finset (Fin 67)) :
      7 - (A \ J).card ≤ bareContacts G J u := by
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ J.filter (Bare G u) := fun v hv =>
      mem_filter.mpr ⟨(mem_inter.mp hv).2, hOld v (mem_inter.mp hv).1⟩
    have hCnt : (A ∩ J).card ≤ bareContacts G J u := card_le_card hSub
    omega
  have hReject {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ8 : J.card = 8)
      (hJK : J ⊆ K) (hLost : (A \ J).card ≤ 1)
      (hNear : A ⊆ J ∨ (J ∩ H).card ≤ 4) : False := by
    have huJ : u ∉ J := fun h => (mem_sdiff.mp (hJK h)).2 (mem_singleton_self _)
    have hRetain : 5 ≤ bareContacts G J u := by have := hKeep J; omega
    obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hJ
      (eight_not_ordinary_local_of_five_bare_contacts hG hDegree hJ hJ8 huJ hRetain)
    have hI9 : I.card = 9 := by rw [hStep.size, hJ8]
    have hChain : EnlargementChain A I 2 :=
      .step (by omega) hLost (.step hStep.size hStep.lost (.refl I))
    obtain ⟨huI, hIRetain⟩ := retained_center_contact hOld hI hChain (by omega)
    have hProfile := twelve_nine_retained_five_profile hG hNo14 hH hAlpha hLowGrade hSpokes
      hGrade hSeven hI hI9 huI (by omega)
    rcases hNear with hFull | hSmall
    · have hLostA := (card_le_card (sdiff_subset_sdiff_left I hFull)).trans hStep.lost
      have := hKeep I
      omega
    · have := step_high_bound (H := H) hStep
      omega
  have hDom (v : Fin 67) (hv : v ∈ K \ A) : 0 < ordinaryContacts G A v := by
    by_contra! hZero
    obtain ⟨hvK, hvA⟩ := mem_sdiff.mp hv
    let J := insert v A
    have hJ : G.IsIndepSet J := indep_insert_of_misses hA (fun x hx hvx => by
      have hPos : 0 < ordinaryContacts G A v := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hvx⟩⟩
      omega)
    have hJ8 : J.card = 8 := by simp [J, hvA, hA7]
    have hAJ : A ⊆ J := subset_insert _ _
    have hLost : A \ J = ∅ := sdiff_eq_empty_iff_subset.mpr hAJ
    exact hReject hJ hJ8 (insert_subset hvK hAK) (by simp [hLost]) (Or.inl hAJ)
  let P := oneContact G A (K \ A)
  let L := (K \ A) \ H
  have hLFib (a : Fin 67) (ha : a ∈ A) : G.IsClique (fiber G A L a : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hMiss
    obtain ⟨hxO, hxH⟩ := mem_sdiff.mp (mem_filter.mp hx).1
    obtain ⟨hyO, hyH⟩ := mem_sdiff.mp (mem_filter.mp hy).1
    obtain ⟨hxK, hxA⟩ := mem_sdiff.mp hxO
    obtain ⟨hyK, hyA⟩ := mem_sdiff.mp hyO
    let J := insert x (insert y (A.erase a))
    obtain ⟨hJ, hCard⟩ := swap_two hA ha (fiber_private hx hxA) (fiber_private hy hyA) hxy hMiss
    have hJ8 : J.card = 8 := hCard.trans (by omega)
    have hJK : J ⊆ K := insert_subset hxK (insert_subset hyK ((erase_subset _ _).trans hAK))
    have hLost : A \ J ⊆ {a} := by
      intro v hv
      apply mem_singleton.mpr
      by_contra hNe
      exact (mem_sdiff.mp hv).2 (mem_insert_of_mem (mem_insert_of_mem
        (mem_erase.mpr ⟨hNe, (mem_sdiff.mp hv).1⟩)))
    have hLow : J ∩ H ⊆ A ∩ H := by
      intro v hv
      obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvJ with rfl | hvJ
      · exact (hxH hvH).elim
      · rcases mem_insert.mp hvJ with rfl | hvJ
        · exact (hyH hvH).elim
        · exact mem_inter.mpr ⟨mem_of_mem_erase hvJ, hvH⟩
    exact hReject (J := J) hJ hJ8 hJK (by simpa using card_le_card hLost)
      (Or.inr ((card_le_card hLow).trans hAWidth))
  have hPrivLow : (oneContact G A L).card ≤ 14 := by
    rw [← sum_fiber_sizes]
    simpa [hA7] using sum_le_sum (s := A) (fun a ha => fiber_card_le_two hG (hLFib a ha))
  have hPEq : P \ H = oneContact G A L := by ext v; simp [P, L, oneContact]; tauto
  have hPrivHigh : (P ∩ H).card ≤ 12 := (card_le_card inter_subset_right).trans_eq hH
  have hCut := card_sdiff_add_card_inter P H
  rw [hPEq] at hCut
  have hEach (v : Fin 67) (hv : v ∈ A) : ordinaryContacts G K v ≤ 12 := by
    have hOut : 0 < ordinaryContacts G ({u} : Finset (Fin 67)) v :=
      card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_singleton_self _, (hOld v hv).1.symm⟩⟩
    have hSplit := ordinary_degree_high_low_partition G ({u} : Finset (Fin 67)) v
    change ordinaryContacts G K v + ordinaryContacts G ({u} : Finset (Fin 67)) v = G.degree v at hSplit
    have := hDegree v
    omega
  have hTotal : (∑ v ∈ A, ordinaryContacts G K v) ≤ 84 := by
    simpa [hA7] using sum_le_sum (s := A) hEach
  have hInc := induced_incidence_bound hA hAK hDom
  change 2 * (K.card - A.card) ≤ (∑ v ∈ A, ordinaryContacts G K v) + P.card at hInc
  have hK66 : K.card = 66 := by simp [K, card_sdiff]
  omega

open Classical in
theorem nine_impossible_of_twelve_highs_of_bare_grade_le_seven
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hH : H.card = 12)
    (hAlpha : G.indepNum = 9) (hHighGrade : ∀ v ∈ H, 6 ≤ bareDegree G v)
    (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7) : False := by
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  have hThree (v : Fin 67) (hv : v ∈ H) (hv7 : bareDegree G v = 7) :
      spokes G H v ≤ 3 :=
    twelve_nine_grade_seven_spokes_le_three hG hNo14 hH hAlpha hLowGrade hSpokes hGrade hv hv7
  have hTwo (v : Fin 67) (_ : v ∈ H) (hv7 : bareDegree G v = 7) : spokes G H v ≤ 2 :=
    twelve_nine_grade_seven_spokes_le_two hG hNo14 hH hAlpha hLowGrade hSpokes hGrade hThree hDegree hv7
  have hExcess (I : Finset (Fin 67)) (hI : G.IsIndepSet I) (hI9 : I.card = 9) :
      (∑ v ∈ univ \ I, (bareContacts G I v - 2)) ≤ 2 := by
    by_contra! hLarge
    let S := I ∩ H
    let T := S.filter fun v => bareDegree G v = 7
    have hWidth : S.card ≤ 9 := (card_le_card inter_subset_left).trans_eq hI9
    obtain ⟨hRaw, hMark⟩ := twelve_nine_grade_seven_budgets hG hNo14 hH hAlpha hLowGrade
      hSpokes hGrade (d := 4) (fun v hv hv7 => by have := hTwo v hv hv7; omega) hI hI9
    change 52 + (∑ v ∈ univ \ I, (bareContacts G I v - 2)) ≤ 45 + S.card + T.card at hRaw
    change 52 + S.card + 4 * T.card ≤ 69 at hMark
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨hxS, hx7⟩ := mem_filter.mp hx
    have hSpoke := hTwo x (mem_inter.mp hxS).2 hx7
    have hSplit := bare_grade_spoke_split (G := G) (H := H) x
    have hSend : 5 ≤ bareContacts G H x := by omega
    have hOmit : 5 ≤ (H \ I).card := hSend.trans
      (card_le_card (selected_bare_high_neighbors_omitted (H := H) hI (mem_inter.mp hxS).1))
    have hHigh : (H \ I).card + S.card = 12 := by
      change (H \ I).card + (I ∩ H).card = 12
      rw [inter_comm I H, card_sdiff_add_card_inter, hH]
    omega
  have hSix (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 6 := by
    by_contra! hLarge
    have hv7 : bareDegree G v = 7 := by have := hGrade v hv; omega
    exact TenHighThirteen.grade_seven_impossible_of_nine_excess_le_two hG hDegree hAlpha hExcess hv7
  exact nine_impossible_of_bare_grade_le_six_of_at_most_fourteen_highs
    hG hNo14 (hH.le.trans (by decide)) hAlpha hHighGrade hLowGrade hSix

#print axioms nine_impossible_of_twelve_highs_of_bare_grade_le_seven

end Erdos151.Order67.ElevenHighThirteen
