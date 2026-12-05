import Order67ManyHighNineEightSixSwap
import Order67ManyHighNineOrdinary
import Order67ElevenHighThirteenAfterNine

/-! The grade-eight six-spoke exclusion at independence nine for at most fourteen highs. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem centered_nine_bare_sum_lower (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 9)
    {I : Finset (Fin 67)} {u : Fin 67} {r : Nat}
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hu : u ∉ I) (hKeep : r ≤ bareContacts G I u) :
    52 + (r - 2) ≤ ∑ v ∈ I, bareDegree G v := by
  have hLocal := ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)
  have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine hG hNo14 hI hLocal hI9
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCharge := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, hu⟩)
  omega

open Classical in
private theorem grade_eight_extra_neighbor_nine {u x : Fin 67}
    (hu8 : bareDegree G u = 8) (hx : G.Adj u x) (hNonbare : ¬ Bare G u x) :
    let I := insert x (univ.filter (Bare G u))
    G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I ∧ 8 ≤ bareContacts G I u := by
  dsimp only
  let A := univ.filter (Bare G u)
  let I := insert x A
  have hA8 : A.card = 8 := hu8
  have hI : G.IsIndepSet I := indep_insert_of_misses (bareNeighbors_independent G univ u)
    (fun v hv hEdge => (mem_filter.mp hv).2.2 ⟨x, hx.symm, hEdge⟩)
  have hxA : x ∉ A := fun h => hNonbare (mem_filter.mp h).2
  have huA : u ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hI9 : I.card = 9 := by
    change (insert x A).card = 9
    rw [card_insert_of_notMem hxA, hA8]
  have huI : u ∉ I := by simp [I, huA, hx.ne]
  have hKeep : 8 ≤ bareContacts G I u := by
    rw [← hA8]
    exact card_le_card (show A ⊆ I.filter (Bare G u) from
      fun v hv => mem_filter.mpr ⟨mem_insert_of_mem hv, (mem_filter.mp hv).2⟩)
  exact ⟨hI, hI9, huI, hKeep⟩

open Classical in
private theorem grade_eight_extra_neighbor_high_contacts (hG : G.CliqueFree 4)
    (hNo14 : ∀ T, Safe G T → T.card ≤ 13) (hAlpha : G.indepNum = 9)
    (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) {u x : Fin 67}
    (hu8 : bareDegree G u = 8) (hx : G.Adj u x) (hNonbare : ¬ Bare G u x) :
    let I := insert x (univ.filter (Bare G u))
    5 ≤ (I ∩ H).card ∧ 5 ≤ ordinaryContacts G H u := by
  dsimp only
  let I := insert x (univ.filter (Bare G u))
  obtain ⟨hI, hI9, huI, hKeep⟩ := grade_eight_extra_neighbor_nine hu8 hx hNonbare
  have hWidth := nine_retained_bare_contacts_le_high_width_add_three hG hNo14 hAlpha hLowGrade
    (I := I) hI hI9 huI
  change 8 ≤ bareContacts G I u at hKeep
  have hFive : 5 ≤ (I ∩ H).card := by omega
  refine ⟨hFive, hFive.trans (card_le_card ?_)⟩
  intro v hv
  obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
  refine mem_filter.mpr ⟨hvH, ?_⟩
  rcases mem_insert.mp hvI with rfl | hvA
  · exact hx
  · exact (mem_filter.mp hvA).2.1

open Classical in
theorem nine_grade_eight_low_extras_forbidden (hG : G.CliqueFree 4)
    (hNo14 : ∀ T, Safe G T → T.card ≤ 13) (hAlpha : G.indepNum = 9)
    (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) {u x : Fin 67}
    (hu8 : bareDegree G u = 8) (hSpoke4 : 4 ≤ spokes G H u)
    (hEither : 5 ≤ spokes G H u ∨ x ∉ H) (hx : G.Adj u x) : Bare G u x := by
  by_contra hNonbare
  let A := univ.filter (Bare G u)
  let I := insert x A
  have hFive := (grade_eight_extra_neighbor_high_contacts hG hNo14 hAlpha hLowGrade
    hu8 hx hNonbare).1
  change 5 ≤ (I ∩ H).card at hFive
  have hWidth := TenHighThirteen.nine_bare_neighborhood_width (G := G) (H := H) u
  change (A ∩ H).card + spokes G H u = bareDegree G u at hWidth
  rcases hEither with hFiveSpokes | hxLow
  · have hSub : I ∩ H ⊆ insert x (A ∩ H) := by
      intro v hv
      obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvI with rfl | hvA
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hvA, hvH⟩)
    have hCap := (card_le_card hSub).trans (card_insert_le x (A ∩ H))
    omega
  · have hSub : I ∩ H ⊆ A ∩ H := by
      intro v hv
      obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvI with rfl | hvA
      · exact (hxLow hvH).elim
      · exact mem_inter.mpr ⟨hvA, hvH⟩
    have hCap := card_le_card hSub
    omega

open Classical in
private theorem grade_eight_four_high_row (hG : G.CliqueFree 4)
    (hNo14 : ∀ T, Safe G T → T.card ≤ 13) (hAlpha : G.indepNum = 9)
    (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (hu : u ∉ I) (hKeep : 7 ≤ bareContacts G I u) (hWidth : (I ∩ H).card ≤ 4) :
    let S := I ∩ H
    S.card = 4 ∧ (∀ v ∈ S, bareDegree G v = 8) ∧
      ∀ v ∈ S, ¬ (∀ x, G.Adj v x → Bare G v x) := by
  dsimp only
  let S := I ∩ H
  have hFloor := centered_nine_bare_sum_lower hG hNo14 hAlpha hI hI9 hu hKeep
  have hLowSum : (∑ v ∈ I \ H, bareDegree G v) ≤ 5 * (I \ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := I \ H) (fun v hv => hLowGrade v (mem_sdiff.mp hv).2)
  have hBareSum : (∑ v ∈ S, bareDegree G v) + (∑ v ∈ S, (8 - bareDegree G v)) = 8 * S.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ S, (8 : Nat) := sum_congr rfl (fun v hv =>
        Nat.add_sub_of_le (hGrade v (mem_inter.mp hv).2))
      _ = _ := by simp [Nat.mul_comm]
  have hCut := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  change (∑ v ∈ I \ (I ∩ H), bareDegree G v) + (∑ v ∈ S, bareDegree G v) = _ at hCut
  rw [sdiff_inter_self_left] at hCut
  have hPart : (I \ H).card + S.card = I.card := card_sdiff_add_card_inter I H
  change S.card ≤ 4 at hWidth
  have hS4 : S.card = 4 := by omega
  have hB8 (v : Fin 67) (hv : v ∈ S) : bareDegree G v = 8 := by
    have h := single_le_sum (s := S) (f := fun w => 8 - bareDegree G w)
      (fun _ _ => Nat.zero_le _) hv
    have hCap := hGrade v (mem_inter.mp hv).2
    omega
  refine ⟨hS4, hB8, ?_⟩
  intro v hv hPure
  have hDegree (z : Fin 67) : G.degree z ≤ 13 := by
    simpa using hNo14 (G.neighborFinset z)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG z)
  have hLocal := ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)
  have hOrd := ordinary_local_deficit_private_excess_bound (P := {v}) hG hI hLocal
    (singleton_subset_iff.mpr (mem_inter.mp hv).1)
    (fun w hw => (mem_singleton.mp hw).symm ▸ hPure) (fun w _ => hDegree w)
  rw [hI9, card_singleton] at hOrd
  have hBareCharge := single_le_sum (s := univ \ I) (f := fun w => bareContacts G I w - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hu⟩)
  have hV8 := (pure_vertex_degree_eq_bare_degree hPure).trans (hB8 v hv)
  have hRest (w : Fin 67) (hw : w ∈ S.erase v) : 3 ≤ 13 - G.degree w := by
    have hOrd := independence_nine_grade_eight_degree_le_ten hG hAlpha (hB8 w (mem_of_mem_erase hw))
    omega
  have hRestSum := sum_le_sum (s := S.erase v) hRest
  simp only [sum_const, smul_eq_mul] at hRestSum
  change (S.erase v).card * 3 ≤ (∑ w ∈ S.erase v, (13 - G.degree w)) at hRestSum
  have hRestCard : (S.erase v).card = 3 := by rw [card_erase_of_mem hv, hS4]
  rw [hRestCard] at hRestSum
  have hSplit := sum_erase_add S (fun w => 13 - G.degree w) hv
  have hSub := sum_le_sum_of_subset_of_nonneg (f := fun w => 13 - G.degree w)
    (show S ⊆ I from inter_subset_left) (fun _ _ _ => Nat.zero_le _)
  omega

open Classical in
private theorem grade_eight_four_high_low_contact_eq_five (hG : G.CliqueFree 4)
    (hNo14 : ∀ T, Safe G T → T.card ≤ 13) (hAlpha : G.indepNum = 9)
    (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH14 : H.card ≤ 14)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (hu : u ∈ H \ I) (hS4 : (I ∩ H).card = 4)
    (hB8 : ∀ v ∈ I ∩ H, bareDegree G v = 8)
    (hNotPure : ∀ v ∈ I ∩ H, ¬ (∀ x, G.Adj v x → Bare G v x))
    (hKeep : 5 ≤ ordinaryContacts G (I \ H) u)
    (hPrivate : ((univ \ I).filter (fun v => (I.filter (G.Adj v)).card = 1)).card ≤ 16) :
    ∀ v ∈ I ∩ H, ordinaryContacts G (lows H) v = 5 := by
  let S := I ∩ H
  let ell := fun v => ordinaryContacts G (lows H) v
  have hLocal := ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)
  have hPenalty : ((univ \ I).filter (fun v => (I.filter (G.Adj v)).card = 1)).card + 2 ≤
      2 * I.card := by omega
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  have hLower := ordinary_low_contacts_lower_bound hI hLocal.1 (fun v _ => hDegree v)
    (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2 hKeep hPenalty
  change 2 * 67 + 15 * S.card + 2 + 5 ≤
    (∑ v ∈ S, ell v) + 17 * I.card + 2 * H.card at hLower
  change S.card = 4 at hS4
  have hCap (v : Fin 67) (hv : v ∈ S) : ell v ≤ 5 := by
    have hExists := hNotPure v hv
    push Not at hExists
    obtain ⟨x, hx, hNonbare⟩ := hExists
    have hHigh := (grade_eight_extra_neighbor_high_contacts hG hNo14 hAlpha hLowGrade
      (hB8 v hv) hx hNonbare).2
    have hOrd := independence_nine_grade_eight_degree_le_ten hG hAlpha (hB8 v hv)
    have hSplit := ordinary_degree_high_low_partition G H v
    change ell v + ordinaryContacts G H v = G.degree v at hSplit
    omega
  intro v hv
  change ell v = 5
  have hV := hCap v hv
  by_contra! hNotFive
  have hStrict := sum_lt_sum (s := S) hCap ⟨v, hv, by omega⟩
  simp only [sum_const, smul_eq_mul, hS4] at hStrict
  omega

open Classical in
private theorem grade_eight_with_five_ordinary_lows_has_three_spokes
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 9) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    {v : Fin 67} (hv8 : bareDegree G v = 8)
    (hNotPure : ¬ (∀ x, G.Adj v x → Bare G v x))
    (hOrdLow : ordinaryContacts G (lows H) v = 5) : spokes G H v = 3 := by
  have hOrd := independence_nine_grade_eight_degree_le_ten hG hAlpha hv8
  have hLowCap := TenHighThirteen.ordinary_low_contacts_add_bare_degree_le (G := G) (H := H) v
  change ordinaryContacts G (lows H) v + bareDegree G v ≤ spokes G H v + G.degree v at hLowCap
  by_contra! hNe
  have hFour : 4 ≤ spokes G H v := by omega
  have hNotFive : ¬ 5 ≤ spokes G H v := by
    intro hFive
    exact hNotPure (fun x hx => nine_grade_eight_low_extras_forbidden
      hG hNo14 hAlpha hLowGrade hv8 hFour (Or.inl hFive) hx)
  have hCap : ordinaryContacts G (lows H) v ≤ spokes G H v := by
    apply card_le_card
    intro x hx
    obtain ⟨hxL, hEdge⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxL, nine_grade_eight_low_extras_forbidden hG hNo14 hAlpha hLowGrade
      hv8 hFour (Or.inr (mem_sdiff.mp hxL).2) hEdge⟩
  omega

open Classical in
private theorem pure_grade_eight_anchor_rules_out_retained_eight
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 9) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {I : Finset (Fin 67)} {u v : Fin 67} (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (hu : u ∈ I ∩ H) (hu8 : bareDegree G u = 8) (hPure : ∀ x, G.Adj u x → Bare G u x)
    (hv : v ∉ I) (hKeep : 8 ≤ bareContacts G I v) (hWidth : (I ∩ H).card ≤ 5) : False := by
  let S := I ∩ H
  let D := fun x => 13 - G.degree x
  have hDegree (w : Fin 67) : G.degree w ≤ 13 := by
    simpa using hNo14 (G.neighborFinset w)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG w)
  have hLocal := ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)
  have hOrd := ordinary_local_deficit_private_excess_bound (P := {u}) hG hI hLocal
    (singleton_subset_iff.mpr (mem_inter.mp hu).1)
    (fun w hw => (mem_singleton.mp hw).symm ▸ hPure) (fun w _ => hDegree w)
  change 2 * 67 + (∑ w ∈ I, D w) + ({u} : Finset (Fin 67)).card + _ ≤ 17 * I.card at hOrd
  rw [hI9, card_singleton] at hOrd
  have hBareCharge := single_le_sum (s := univ \ I) (f := fun w => bareContacts G I w - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hv⟩)
  have hUOrd := (pure_vertex_degree_eq_bare_degree hPure).trans hu8
  have hCost (w : Fin 67) (hw : w ∈ S) :
      2 * bareDegree G w + (if w = u then 2 else 0) ≤ 13 + D w := by
    by_cases hEq : w = u
    · subst w
      simp [D, hu8, hUOrd]
    · have hCost := nine_bare_degree_le_ordinary_cost hG hAlpha w
      have hCap := hGrade w (mem_inter.mp hw).2
      have hNotNine : bareDegree G w ≠ 9 := by omega
      simpa [D, hEq, hNotNine] using hCost
  have hCostSum := sum_le_sum (s := S) hCost
  have hU : u ∈ S := hu
  have hIndicator : (∑ w ∈ S, if w = u then (2 : Nat) else 0) = 2 := by simp [hU]
  simp only [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, hIndicator] at hCostSum
  have hDeficit := sum_le_sum_of_subset_of_nonneg (f := D)
    (show S ⊆ I from inter_subset_left) (fun _ _ _ => Nat.zero_le _)
  have hFloor := centered_nine_bare_sum_lower hG hNo14 hAlpha hI hI9 hv hKeep
  have hLowSum : (∑ w ∈ I \ H, bareDegree G w) ≤ 5 * (I \ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := I \ H) (fun w hw => hLowGrade w (mem_sdiff.mp hw).2)
  have hCut := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  change (∑ w ∈ I \ (I ∩ H), bareDegree G w) + (∑ w ∈ S, bareDegree G w) = _ at hCut
  rw [sdiff_inter_self_left] at hCut
  have hPart : (I \ H).card + S.card = I.card := card_sdiff_add_card_inter I H
  change S.card ≤ 5 at hWidth
  omega

open Classical in
/-- A high of bare grade eight cannot have six bare low spokes when there are at most
fourteen highs at ordinary independence nine. -/
theorem nine_grade_eight_six_spokes_impossible (hG : G.CliqueFree 4)
    (hNo14 : ∀ T, Safe G T → T.card ≤ 13) (hAlpha : G.indepNum = 9)
    (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH14 : H.card ≤ 14)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) (hu8 : bareDegree G u = 8)
    (hu6 : spokes G H u = 6) : False := by
  let A := univ.filter (Bare G u)
  let B := A ∩ H
  let C := A \ H
  have hA8 : A.card = 8 := hu8
  have hWidth := TenHighThirteen.nine_bare_neighborhood_width (G := G) (H := H) u
  change B.card + spokes G H u = bareDegree G u at hWidth
  have hB2 : B.card = 2 := by omega
  have hPart : C.card + B.card = A.card := card_sdiff_add_card_inter A H
  have hC6 : C.card = 6 := by omega
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ u
  have hOld (v : Fin 67) (hv : v ∈ A) : Bare G u v := (mem_filter.mp hv).2
  have huA : u ∉ A := fun hv => (hOld u hv).1.ne rfl
  have hPure (v : Fin 67) (hv : G.Adj u v) : Bare G u v :=
    nine_grade_eight_low_extras_forbidden hG hNo14 hAlpha hLowGrade hu8 (by omega)
      (Or.inl (by omega)) hv
  have hDom : ∀ v ∉ A, ∃ w ∈ A, G.Adj v w := by
    by_contra! hMiss
    obtain ⟨x, hx, hNo⟩ := hMiss
    let I := insert x A
    have hI : G.IsIndepSet I := indep_insert_of_misses hA hNo
    have hI9 : I.card = 9 := by
      change (insert x A).card = 9
      rw [card_insert_of_notMem hx, hA8]
    have hLost : A \ I = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_insert x A)
    have hChain : EnlargementChain A I 1 := .step (by omega) (by simp [hLost]) (.refl I)
    obtain ⟨huI, hKeep⟩ := retained_center_contact hOld hI hChain (by omega)
    have hCap := nine_retained_bare_contacts_le_high_width_add_three hG hNo14 hAlpha hLowGrade
      (I := I) hI hI9 huI
    have hSub : I ∩ H ⊆ insert x B := by
      intro v hv
      obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvI with rfl | hvA
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hvA, hvH⟩)
    have hIWidth := (card_le_card hSub).trans (card_insert_le x B)
    omega
  have hLocal : OrdinaryLocal G A := by
    refine ⟨hDom, ?_⟩
    intro a ha x y hx hy hxy
    by_contra hMiss
    let I := insert x (insert y (A.erase a))
    obtain ⟨hI, hSize⟩ := swap_two hA ha hx hy hxy hMiss
    change I.card = A.card + 1 at hSize
    have hI9 : I.card = 9 := by omega
    have hLost : (A \ I).card ≤ 1 := by
      have hSub : A \ I ⊆ {a} := by
        intro z hz
        obtain ⟨hzA, hzI⟩ := mem_sdiff.mp hz
        apply mem_singleton.mpr
        by_contra hNe
        exact hzI (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hNe, hzA⟩)))
      simpa using card_le_card hSub
    have hChain : EnlargementChain A I 1 := .step hSize hLost (.refl I)
    obtain ⟨huI, hKeep⟩ := retained_center_contact hOld hI hChain (by omega)
    change A.card - 1 ≤ bareContacts G I u at hKeep
    have hSub : I ∩ H ⊆ insert x (insert y (B.erase a)) := by
      intro z hz
      obtain ⟨hzI, hzH⟩ := mem_inter.mp hz
      rcases mem_insert.mp hzI with rfl | hzI
      · exact mem_insert_self _ _
      rcases mem_insert.mp hzI with rfl | hzI
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr
          ⟨ne_of_mem_erase hzI, mem_inter.mpr ⟨mem_of_mem_erase hzI, hzH⟩⟩))
    have hCard := card_le_card hSub
    have hxCard := card_insert_le x (insert y (B.erase a))
    have hyCard := card_insert_le y (B.erase a)
    have hErase := card_le_card (erase_subset a B)
    have hIWidth : (I ∩ H).card ≤ 4 := by omega
    obtain ⟨hI4, hB8, hNotPure⟩ := grade_eight_four_high_row hG hNo14 hAlpha hLowGrade hGrade
      (I := I) hI hI9 huI (by omega) hIWidth
    change (I ∩ H).card = 4 at hI4
    have haLow : a ∉ H := by
      intro haH
      have haB : a ∈ B := mem_inter.mpr ⟨ha, haH⟩
      rw [card_erase_of_mem haB, hB2] at hyCard
      omega
    have hCSub : C.erase a ⊆ (I \ H).filter (G.Adj u) := by
      intro z hz
      obtain ⟨hzNe, hzC⟩ := mem_erase.mp hz
      obtain ⟨hzA, hzLow⟩ := mem_sdiff.mp hzC
      exact mem_filter.mpr ⟨mem_sdiff.mpr
        ⟨mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hzNe, hzA⟩)), hzLow⟩,
        (hOld z hzA).1⟩
    have hOL : 5 ≤ ordinaryContacts G (I \ H) u := by
      have hCard : (C.erase a).card ≤ ordinaryContacts G (I \ H) u := card_le_card hCSub
      have hErase := pred_card_le_card_erase (s := C) (a := a)
      omega
    have hPrivate := nine_private_count_after_pair_swap_le_sixteen hG hAlpha hA hA8 hDom
      ha hx hy hxy hMiss
    have hOrdLow := grade_eight_four_high_low_contact_eq_five hG hNo14 hAlpha hLowGrade hH14
      (I := I) hI hI9 (mem_sdiff.mpr ⟨hu, huI⟩) hI4 hB8 hNotPure hOL hPrivate
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < B.card by omega)
    have hvA := (mem_inter.mp hv).1
    have hvH := (mem_inter.mp hv).2
    have hvNe : v ≠ a := fun h => haLow (h ▸ hvH)
    have hvI : v ∈ I ∩ H := mem_inter.mpr ⟨
      mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hvNe, hvA⟩)), hvH⟩
    have hv8 := hB8 v hvI
    have hv5 := hOrdLow v hvI
    have hv3 := grade_eight_with_five_ordinary_lows_has_three_spokes hG hNo14
      hAlpha hLowGrade hv8 (hNotPure v hvI) hv5
    obtain ⟨w, hwLow, hwEdge, hwNonbare⟩ :
        ∃ w ∉ H, G.Adj v w ∧ ¬ Bare G v w := by
      by_contra! hAll
      have hCap : ordinaryContacts G (lows H) v ≤ spokes G H v := by
        apply card_le_card
        intro w hw
        obtain ⟨hwL, hwAdj⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨hwL, hAll w (mem_sdiff.mp hwL).2 hwAdj⟩
      omega
    let Q := univ.filter (Bare G v)
    let R := insert w Q
    obtain ⟨hR, hR9, hvR, hRetain⟩ := grade_eight_extra_neighbor_nine hv8 hwEdge hwNonbare
    have hvu : Bare G v u := by
      obtain ⟨hEdge, hFree⟩ := hOld v hvA
      exact ⟨hEdge.symm, fun ⟨z, hzv, hzu⟩ => hFree ⟨z, hzu, hzv⟩⟩
    have hUR : u ∈ R ∩ H := mem_inter.mpr ⟨
      mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hvu⟩), hu⟩
    have hQWidth := TenHighThirteen.nine_bare_neighborhood_width (G := G) (H := H) v
    change (Q ∩ H).card + spokes G H v = bareDegree G v at hQWidth
    have hRSub : R ∩ H ⊆ Q ∩ H := by
      intro z hz
      obtain ⟨hzR, hzH⟩ := mem_inter.mp hz
      rcases mem_insert.mp hzR with rfl | hzQ
      · exact (hwLow hzH).elim
      · exact mem_inter.mpr ⟨hzQ, hzH⟩
    have hBound := card_le_card hRSub
    exact pure_grade_eight_anchor_rules_out_retained_eight hG hNo14 hAlpha hLowGrade hGrade
      (I := R) hR hR9 hUR hu8 hPure hvR hRetain (by omega)
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  have hOrd := ordinary_local_deficit_private_excess_bound (P := ∅) hG hA hLocal
    (empty_subset _) (by simp) (fun v _ => hDegree v)
  have hBare : bareContacts G A u = A.card := by
    change (A.filter (Bare G u)).card = A.card
    rw [filter_eq_self.mpr hOld]
  have hCharge := single_le_sum (s := univ \ A) (f := fun v => bareContacts G A v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huA⟩)
  rw [hA8] at hOrd
  omega

#print axioms nine_grade_eight_low_extras_forbidden
#print axioms nine_grade_eight_six_spokes_impossible

end
end Erdos151.Order67.ElevenHighThirteen
