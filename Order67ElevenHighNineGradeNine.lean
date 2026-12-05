import Order67ElevenHighTenRetainedDegree
import Order67TenHighNineNeighbor
import Order67OrdinaryTerminalBudget

/-! Excluding a bare-degree-nine high at independence nine and eleven highs. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem Context.nine_grade_nine_floor (c : Context G H)
    (hAlpha : G.indepNum = 9) (I : Finset (Fin 67)) (hI : G.IsIndepSet I)
    (hI9 : I.card = 9) : 52 ≤ effective G I :=
  effective_floor_at_local_nine c.fourFree c.no14 hI
    (ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)) hI9

open Classical in
private theorem Context.nine_grade_nine_retained_width (c : Context G H)
    (hAlpha : G.indepNum = 9) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (huI : u ∉ I) :
    52 + (bareContacts G I u - 2) ≤ 45 + 4 * (I ∩ H).card := by
  have hFloor := c.nine_grade_nine_floor hAlpha I hI hI9
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := I) (r := 9)
    (fun v _ => (bare_degree_le_independence_number G v).trans_eq hAlpha)
  have hPart := card_sdiff_add_card_inter I H
  have hCharge := single_le_sum (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  omega

open Classical in
private theorem Context.nine_grade_nine_has_five_high_neighbors (c : Context G H)
    (hAlpha : G.indepNum = 9) {u : Fin 67} (hu9 : bareDegree G u = 9) :
    5 ≤ bareContacts G H u := by
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  let S := B ∩ H
  let P := S.filter fun v => bareDegree G v = 9
  have hB9 : B.card = 9 := hu9
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hWidth : S.card = bareContacts G H u := by
    apply congrArg card
    ext v
    simp [S, B, and_comm]
  have hContact : bareContacts G B u = 9 := by
    change (B.filter (Bare G u)).card = 9
    rw [filter_eq_self.mpr (fun v hv => (mem_filter.mp hv).2), hB9]
  have hAtLeastFour := c.nine_grade_nine_retained_width hAlpha hB hB9 huB
  change 52 + _ ≤ 45 + 4 * S.card at hAtLeastFour
  by_contra! hSmall
  have hS4 : S.card = 4 := by omega
  have hL5 : (B \ H).card = 5 := by
    have hPart := card_sdiff_add_card_inter B H
    change (B \ H).card + S.card = B.card at hPart
    omega
  have hFloor := c.nine_grade_nine_floor hAlpha B hB hB9
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  change (∑ v ∈ B, bareDegree G v) = effective G B + _ at hRaw
  have hCharge := single_le_sum (f := fun v => bareContacts G B v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huB⟩)
  have hLowSum : (∑ v ∈ B \ H, bareDegree G v) ≤ 25 := by
    have h := sum_le_sum (s := B \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
    simpa [hL5] using h
  have hSum := sum_sdiff (f := bareDegree G) (show S ⊆ B from inter_subset_left)
  change (∑ v ∈ B \ (B ∩ H), bareDegree G v) + (∑ v ∈ S, bareDegree G v) = _ at hSum
  rw [sdiff_inter_self_left] at hSum
  have hHighSum : 34 ≤ ∑ v ∈ S, bareDegree G v := by omega
  have hLocal := ordinary_local_of_maximum_independent hB (hB9.trans hAlpha.symm)
  have hPure (v : Fin 67) (hv : v ∈ P) : ∀ z, G.Adj v z → Bare G v z :=
    TenHighThirteen.nine_grade_nine_pure hAlpha (mem_filter.mp hv).2
  have hOrd := ordinary_local_deficit_private_excess_bound c.fourFree hB hLocal
    ((filter_subset _ _).trans (show S ⊆ B from inter_subset_left)) hPure
    (fun v _ => c.degree v)
  change 2 * 67 + (∑ v ∈ B, (13 - G.degree v)) + P.card + _ ≤ 17 * B.card at hOrd
  have hDef := sum_le_sum_of_subset_of_nonneg (show S ⊆ B from inter_subset_left)
    (f := fun v => 13 - G.degree v) (fun _ _ _ => Nat.zero_le _)
  have hCount : (∑ v ∈ S, if bareDegree G v = 9 then 1 else 0) = P.card := by
    rw [← sum_filter]
    simp [P]
  have hStrict (v : Fin 67) (hLarge : 8 ≤ bareDegree G v) :
      2 * bareDegree G v < 14 + (13 - G.degree v) + (if bareDegree G v = 9 then 1 else 0) := by
    have hCap := (bare_degree_le_independence_number G v).trans_eq hAlpha
    by_cases hNine : bareDegree G v = 9
    · rw [if_pos hNine, pure_vertex_degree_eq_bare_degree
        (TenHighThirteen.nine_grade_nine_pure hAlpha hNine)]
      omega
    · have hEight : bareDegree G v = 8 := by omega
      have := independence_nine_grade_eight_degree_le_ten c.fourFree hAlpha hEight
      rw [if_neg hNine]
      omega
  have hAt (v : Fin 67) (_ : v ∈ S) :
      2 * bareDegree G v ≤ 14 + (13 - G.degree v) + (if bareDegree G v = 9 then 1 else 0) := by
    by_cases hLarge : 8 ≤ bareDegree G v
    · exact (hStrict v hLarge).le
    · omega
  obtain ⟨v, hv, hvLarge⟩ : ∃ v ∈ S, 8 ≤ bareDegree G v := by
    by_contra! hNone
    have h := sum_le_sum (s := S) (f := bareDegree G) (g := fun _ => (7 : Nat))
      (fun v hv => by have := hNone v hv; omega)
    have hCap : (∑ v ∈ S, bareDegree G v) ≤ 28 := by simpa [hS4] using h
    omega
  have hStrictSum := sum_lt_sum (s := S) hAt ⟨v, hv, hStrict v hvLarge⟩
  simp only [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, hS4] at hStrictSum
  rw [hCount] at hStrictSum
  omega

open Classical in
private theorem retained_neighbor_row {K A : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hK57 : K.card = 57) (hA : G.IsIndepSet A)
    (hAK : A ⊆ K) (hA7 : A.card = 7) (huA : u ∈ A)
    (hCenter : ordinaryContacts G K u ≤ 6)
    (hOther : ∀ x ∈ A.erase u, ordinaryContacts G K x ≤ 12) :
    ∃ J : Finset (Fin 67), J ⊆ K ∧ G.IsIndepSet J ∧ J.card = 8 ∧
      u ∈ J ∧ (A \ J).card ≤ 1 := by
  by_contra hNo
  have hDom (x : Fin 67) (hx : x ∈ K \ A) : 0 < ordinaryContacts G A x := by
    by_contra! hZero
    have hMiss (y : Fin 67) (hy : y ∈ A) : ¬ G.Adj x y := by
      intro hxy
      have hPos : 0 < ordinaryContacts G A x := card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hxy⟩⟩
      omega
    have hSub : A \ insert x A = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_insert x A)
    exact hNo ⟨insert x A, insert_subset (mem_sdiff.mp hx).1 hAK,
      indep_insert_of_misses hA hMiss, by rw [card_insert_of_notMem (mem_sdiff.mp hx).2, hA7],
      mem_insert_of_mem huA, by simp [hSub]⟩
  have hFiber (a : Fin 67) (ha : a ∈ A.erase u) :
      G.IsClique (fiber G A (K \ A) a : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hMiss
    have hxKA := mem_sdiff.mp (mem_filter.mp hx).1
    have hyKA := mem_sdiff.mp (mem_filter.mp hy).1
    let J := insert x (insert y (A.erase a))
    obtain ⟨hJ, hSize⟩ := swap_two hA (mem_of_mem_erase ha) (fiber_private hx hxKA.2)
      (fiber_private hy hyKA.2) hxy hMiss
    have hJK : J ⊆ K := insert_subset hxKA.1
      (insert_subset hyKA.1 ((erase_subset _ _).trans hAK))
    have huJ : u ∈ J := mem_insert_of_mem (mem_insert_of_mem
      (mem_erase.mpr ⟨(ne_of_mem_erase ha).symm, huA⟩))
    have hLost : A \ J ⊆ {a} := by
      intro z hz
      obtain ⟨hzA, hzJ⟩ := mem_sdiff.mp hz
      apply mem_singleton.mpr
      by_contra hne
      exact hzJ (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hne, hzA⟩)))
    exact hNo ⟨J, hJK, hJ, hSize.trans (by omega), huJ, by simpa using card_le_card hLost⟩
  have hInc := induced_incidence_bound hA hAK hDom
  have hCenterFiber : (fiber G A (K \ A) u).card ≤ ordinaryContacts G K u := by
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hx).1).1, (fiber_contact hx).2.symm⟩
  have hOtherFiber (a : Fin 67) (ha : a ∈ A.erase u) : (fiber G A (K \ A) a).card ≤ 2 :=
    fiber_card_le_two hG (hFiber a ha)
  have hPrivate : (oneContact G A (K \ A)).card ≤ 18 := by
    rw [← sum_fiber_sizes]
    have hErase := sum_le_sum (s := A.erase u) hOtherFiber
    simp only [sum_const, smul_eq_mul] at hErase
    rw [card_erase_of_mem huA, hA7] at hErase
    have hSplit := sum_erase_add A (fun x => (fiber G A (K \ A) x).card) huA
    omega
  have hTotal : (∑ x ∈ A, ordinaryContacts G K x) ≤ 78 := by
    have hErase := sum_le_sum (s := A.erase u) hOther
    simp only [sum_const, smul_eq_mul] at hErase
    rw [card_erase_of_mem huA, hA7] at hErase
    have hSplit := sum_erase_add A (ordinaryContacts G K) huA
    omega
  omega

open Classical in
private theorem Context.nine_grade_nine_no_six_neighbor (c : Context G H)
    (hAlpha : G.indepNum = 9) {u p : Fin 67} (hu : u ∈ H) (hp : p ∈ H)
    (hu9 : bareDegree G u = 9) (hp6 : spokes G H p = 6) (hup : Bare G u p) : False := by
  let L := lows H
  let D := H.erase u
  let K := L ∪ {u}
  let C := L.filter (Bare G p)
  let A := insert u C
  let S := H.filter (Bare G u)
  let O := D.erase p
  let F := S.erase p
  have hSP : p ∈ S := mem_filter.mpr ⟨hp, hup⟩
  have hSFive : 5 ≤ S.card := c.nine_grade_nine_has_five_high_neighbors hAlpha hu9
  have hC6 : C.card = 6 := hp6
  have hCL : C ⊆ L := filter_subset _ _
  have huC : u ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 hu
  have hpD : p ∈ D := mem_erase.mpr ⟨hup.1.ne.symm, hp⟩
  have hD10 : D.card = 10 := by simp [D, card_erase_of_mem hu, c.eleven]
  have hO9 : O.card = 9 := by simp [O, card_erase_of_mem hpD, hD10]
  have hFSub : F ⊆ O := by
    intro v hv
    obtain ⟨hvp, hvS⟩ := mem_erase.mp hv
    obtain ⟨hvH, huv⟩ := mem_filter.mp hvS
    exact mem_erase.mpr ⟨hvp, mem_erase.mpr ⟨huv.1.ne.symm, hvH⟩⟩
  have hKComp : K = univ \ D := by ext v; simp [K, L, D, lows]; tauto
  have hK57 : K.card = 57 := by rw [hKComp]; simp [card_sdiff, hD10]
  have hpK : p ∉ K := fun h => (mem_sdiff.mp (hKComp ▸ h)).2 hpD
  have hC : G.IsIndepSet C := bareNeighbors_independent G L p
  have hA : G.IsIndepSet A := indep_insert_of_misses hC (fun x hx hux =>
    hup.2 ⟨x, hux.symm, (mem_filter.mp hx).2.1.symm⟩)
  have hAK : A ⊆ K := insert_subset (mem_union_right _ (mem_singleton_self _)) (hCL.trans subset_union_left)
  have hA7 : A.card = 7 := by simp [A, huC, hC6]
  have huA : u ∈ A := mem_insert_self _ _
  have hPure := TenHighThirteen.nine_grade_nine_pure hAlpha hu9
  have huDeg : G.degree u = 9 := (pure_vertex_degree_eq_bare_degree hPure).trans hu9
  have hCenter : ordinaryContacts G K u ≤ 6 := by
    have hBareSub : S ⊆ D.filter (G.Adj u) := by
      intro x hx
      obtain ⟨hxH, hux⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hux.1.ne.symm, hxH⟩, hux.1⟩
    have hLe := card_le_card hBareSub
    change S.card ≤ ordinaryContacts G D u at hLe
    have hPart : ordinaryContacts G K u + ordinaryContacts G D u = G.degree u := by
      rw [hKComp]
      exact ordinary_degree_high_low_partition G D u
    omega
  have hOther (x : Fin 67) (hx : x ∈ A.erase u) : ordinaryContacts G K x ≤ 12 := by
    have hxC : x ∈ C := (mem_insert.mp (mem_of_mem_erase hx)).resolve_left (ne_of_mem_erase hx)
    have hLoss : 1 ≤ ordinaryContacts G D x :=
      card_pos.mpr ⟨p, mem_filter.mpr ⟨hpD, (mem_filter.mp hxC).2.1.symm⟩⟩
    have hPart : ordinaryContacts G K x + ordinaryContacts G D x = G.degree x := by
      rw [hKComp]
      exact ordinary_degree_high_low_partition G D x
    have := c.degree x
    omega
  obtain ⟨J, hJK, hJ, hJ8, huJ, hLost⟩ :=
    retained_neighbor_row c.fourFree hK57 hA hAK hA7 huA hCenter hOther
  have hCLost : (C \ J).card ≤ 1 := by
    have hSub : C \ J ⊆ A \ J := fun x hx =>
      mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    exact (card_le_card hSub).trans hLost
  have hRetain : 5 ≤ (C ∩ J).card := by have := card_sdiff_add_card_inter C J; omega
  have hpJ : p ∉ J := fun h => hpK (hJK h)
  have hpu : Bare G p u := ⟨hup.1.symm, fun ⟨z, hzp, hzu⟩ => hup.2 ⟨z, hzu, hzp⟩⟩
  have hP : 6 ≤ bareContacts G J p := by
    have hSub : insert u (C ∩ J) ⊆ J.filter (Bare G p) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨huJ, hpu⟩
      · exact mem_filter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp hx).1).2⟩
    have h := card_le_card hSub
    rw [card_insert_of_notMem (fun hx => huC (mem_inter.mp hx).1)] at h
    change _ ≤ bareContacts G J p at h
    omega
  have hMeet (v : Fin 67) (hv : v ∈ D) : 0 < ordinaryContacts G J v :=
    induced_eight_meets_omitted_highs_of_five_contacts hAlpha c.lowGrade
      (c.nine_grade_nine_floor hAlpha) hu huJ hJ hJ8 hJK hpJ (by omega) v
      (mem_sdiff.mpr ⟨mem_of_mem_erase hv, fun hvJ => (mem_sdiff.mp (hKComp ▸ hJK hvJ)).2 hv⟩)
  let Q := F.filter fun x => ordinaryContacts G J x = 1
  have hQ : Q.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra hxy
    have hxS := mem_of_mem_erase (mem_filter.mp hx).1
    have hyS := mem_of_mem_erase (mem_filter.mp hy).1
    have hxU := (mem_filter.mp hxS).2
    have hyU := (mem_filter.mp hyS).2
    have hxP : x ≠ p := ne_of_mem_erase (mem_filter.mp hx).1
    have hyP : y ≠ p := ne_of_mem_erase (mem_filter.mp hy).1
    have hxJ : x ∉ J := fun h => (mem_sdiff.mp (hKComp ▸ hJK h)).2
      (mem_of_mem_erase (hFSub (mem_filter.mp hx).1))
    have hyJ : y ∉ J := fun h => (mem_sdiff.mp (hKComp ▸ hJK h)).2
      (mem_of_mem_erase (hFSub (mem_filter.mp hy).1))
    have hPrivate (v : Fin 67) (hvJ : v ∉ J) (huv : Bare G u v)
        (hOne : ordinaryContacts G J v = 1) : OrdinaryPrivateAt G J u v := by
      refine ⟨hvJ, huv.1.symm, ?_⟩
      intro z hz hzu hvz
      have hSub : ({z, u} : Finset (Fin 67)) ⊆ J.filter (G.Adj v) := by
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact mem_filter.mpr ⟨hz, hvz⟩
        · exact mem_filter.mpr ⟨mem_singleton.mp hw ▸ huJ, mem_singleton.mp hw ▸ huv.1.symm⟩
      have hCard := (card_pair hzu).symm.le.trans (card_le_card hSub)
      change 2 ≤ ordinaryContacts G J v at hCard
      omega
    have hMiss : ¬ G.Adj x y := fun hadj => hxU.2 ⟨y, hyU.1.symm, hadj.symm⟩
    let I := insert x (insert y (J.erase u))
    obtain ⟨hI, hI9⟩ := swap_two hJ huJ
      (hPrivate x hxJ hxU (mem_filter.mp hx).2) (hPrivate y hyJ hyU (mem_filter.mp hy).2)
      hxy hMiss
    have hpI : p ∉ I := by simp [I, hxP.symm, hyP.symm, hpJ]
    have hWidth : (I ∩ H).card ≤ 2 := by
      have hSub : I ∩ H ⊆ {x, y} := by
        intro z hz
        obtain ⟨hzI, hzH⟩ := mem_inter.mp hz
        rcases mem_insert.mp hzI with rfl | hzI
        · exact mem_insert_self _ _
        rcases mem_insert.mp hzI with rfl | hzJ
        · exact mem_insert_of_mem (mem_singleton_self _)
        exact ((mem_sdiff.mp ((mem_union.mp (hJK (mem_of_mem_erase hzJ))).resolve_right
          (fun hzU => ne_of_mem_erase hzJ (mem_singleton.mp hzU)))).2 hzH).elim
      exact (card_le_card hSub).trans card_le_two
    have hKept : 5 ≤ bareContacts G I p := hRetain.trans (card_le_card (fun v hv =>
      mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr
        ⟨fun h => huC (h ▸ (mem_inter.mp hv).1), (mem_inter.mp hv).2⟩)),
        (mem_filter.mp (mem_inter.mp hv).1).2⟩))
    have hBound := c.nine_grade_nine_retained_width hAlpha (I := I) hI
      (hI9.trans (by omega)) hpI
    omega
  let M := F \ Q
  have hM : 3 ≤ M.card := by
    have hF := card_erase_of_mem hSP
    change F.card = S.card - 1 at hF
    have h := card_sdiff_of_subset (show Q ⊆ F from filter_subset _ _)
    change M.card = F.card - Q.card at h
    omega
  have hOEach (v : Fin 67) (hv : v ∈ O) :
      1 + (if v ∈ M then 1 else 0) ≤ ordinaryContacts G J v := by
    have hPos := hMeet v (mem_of_mem_erase hv)
    split
    · rename_i hvM
      have hvQ := (mem_sdiff.mp hvM).2
      have hne : ordinaryContacts G J v ≠ 1 := fun h =>
        hvQ (mem_filter.mpr ⟨(mem_sdiff.mp hvM).1, h⟩)
      omega
    · omega
  have hOSum := sum_le_sum (s := O) hOEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hOSum
  have hMO : O.filter (fun x => x ∈ M) = M := by
    ext v
    simp only [mem_filter]
    exact ⟨And.right, fun h => ⟨hFSub (mem_sdiff.mp h).1, h⟩⟩
  rw [hMO, sum_const, smul_eq_mul, hO9] at hOSum
  have hpBareOrd : bareContacts G J p ≤ ordinaryContacts G J p :=
    card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩
  have hOutside := sum_erase_add D (ordinaryContacts G J) hpD
  change (∑ v ∈ O, ordinaryContacts G J v) + ordinaryContacts G J p = _ at hOutside
  have hDegSum : (∑ x ∈ J, G.degree x) ≤ 100 := by
    have h := sum_le_sum (s := J.erase u) (fun x _ => c.degree x)
    simp only [sum_const, smul_eq_mul] at h
    rw [card_erase_of_mem huJ, hJ8] at h
    have hAdd := sum_erase_add J (fun x => G.degree x) huJ
    omega
  have hPart : (∑ x ∈ J, ordinaryContacts G K x) +
      (∑ v ∈ D, ordinaryContacts G J v) = ∑ x ∈ J, G.degree x := by
    rw [← sum_ordinary_contacts_comm J D, ← sum_add_distrib, hKComp]
    exact sum_congr rfl (fun x _ => ordinary_degree_high_low_partition G D x)
  have hNo : ¬ enlargesIn G J K := by
    rintro ⟨T, hTK, hT, hTSize, _⟩
    have hMax := low_plus_one_high_independence_le_eight hAlpha c.lowGrade
      (c.nine_grade_nine_floor hAlpha) hT hTK
    omega
  obtain ⟨hDom, hFib⟩ := induced_local_of_no_enlargement hJ hJK hNo
  have huFiber : (fiber G J (K \ J) u).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra hxy
    have hxU := hPure x (fiber_contact hx).2.symm
    have hyU := (fiber_contact hy).2
    exact hxU.2 ⟨y, hyU, (hFib u huJ hx hy hxy).symm⟩
  have hPriv : (oneContact G J (K \ J)).card ≤ 15 := by
    rw [← sum_fiber_sizes]
    have hOthers := sum_le_sum (s := J.erase u) fun v hv =>
      fiber_card_le_two c.fourFree (hFib v (mem_of_mem_erase hv))
    simp only [sum_const, smul_eq_mul] at hOthers
    rw [card_erase_of_mem huJ, hJ8] at hOthers
    have hAdd := sum_erase_add J (fun x => (fiber G J (K \ J) x).card) huJ
    omega
  have hInc := induced_incidence_bound hJ hJK hDom
  omega

open Classical in
private theorem Context.nine_grade_nine_five_spoke_cap (c : Context G H)
    (hAlpha : G.indepNum = 9) {u : Fin 67} (hu5 : spokes G H u = 5) {k : Nat}
    (hHigh : bareContacts G H u = k + 1) :
    ordinaryContacts G (lows H) u + 2 * k ≤ 10 := by
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  have hGrade : bareDegree G u = 6 + k := by omega
  have hK : k ≤ 2 := by
    have hMax := (bare_degree_le_independence_number G u).trans_eq hAlpha
    by_contra! hBig
    have hFive := c.nine_grade_nine_has_five_high_neighbors hAlpha (u := u) (by omega)
    omega
  let E := tenExtraNeighbors G u ∩ lows H
  have hLow : spokes G H u + E.card = ordinaryContacts G (lows H) u :=
    ten_extra_low_neighbor_partition u
  have hSmall (T : Finset (Fin 67)) (hT : T ⊆ E) (hTInd : G.IsIndepSet T) :
      T.card ≤ 2 - k := by
    by_contra! hLarge
    obtain ⟨X, hXT, hXSize⟩ := exists_subset_card_eq (show 3 - k ≤ T.card by omega)
    have hXE := hXT.trans hT
    let B := univ.filter (Bare G u)
    let I := B ∪ X
    obtain ⟨hI, hSize, huI, _, hContact, _⟩ := ten_bare_row_with_extras (H := H) u
      (hXE.trans inter_subset_left) (hTInd.mono (coe_subset.mpr hXT))
    change G.IsIndepSet I at hI
    change I.card = bareDegree G u + X.card at hSize
    change bareContacts G I u = bareDegree G u at hContact
    have hI9 : I.card = 9 := by omega
    have hWidth : (I ∩ H).card = bareContacts G H u :=
      ten_bare_union_low_extras_width u (hXE.trans inter_subset_right)
    have hBound := c.nine_grade_nine_retained_width hAlpha hI hI9 huI
    omega
  have hCases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hCases with hZero | hOne | hTwo
  · have hE := triangleFree_independentTwo_card_le_five (G := G)
      (c.ten_extra_neighbors_triangle_free (u := u) (X := E) inter_subset_left)
      (fun T hT hInd => (hSmall T hT hInd).trans (by omega))
    omega
  · have hClique : G.IsClique (E : Set (Fin 67)) := by
      intro x hx y hy hne
      by_contra hMiss
      have hSub : ({x, y} : Finset (Fin 67)) ⊆ E :=
        insert_subset hx (singleton_subset_iff.mpr hy)
      have hSize : ({x, y} : Finset (Fin 67)).card = 2 := by simp [hne]
      have := hSmall _ hSub (ten_extra_pair_independent hMiss)
      omega
    have hE := c.ten_extra_clique_card_le_two (u := u) (X := E) inter_subset_left hClique
    omega
  · have hE : E.card = 0 := by
      by_contra hNonempty
      obtain ⟨v, hv⟩ := card_pos.mp (show 0 < E.card by omega)
      have hS : ({v} : Finset (Fin 67)) ⊆ E := singleton_subset_iff.mpr hv
      have hInd : G.IsIndepSet ({v} : Finset (Fin 67)) := by simp
      have hBound := hSmall _ hS hInd
      simp at hBound
      omega
    omega

open Classical in
theorem Context.nine_bare_grade_le_eight (c : Context G H) (hAlpha : G.indepNum = 9)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {u : Fin 67} (hu : u ∈ H) :
    bareDegree G u ≤ 8 := by
  by_contra! hBig
  have hu9 : bareDegree G u = 9 := by
    have := (bare_degree_le_independence_number G u).trans_eq hAlpha
    omega
  let I := (univ : Finset (Fin 67)).filter (Bare G u)
  let S := I ∩ H
  let L := I \ H
  let W := (H \ I).erase u
  let D := ∑ v ∈ S, (5 - spokes G H v)
  let F := ∑ w ∈ W, (2 - bareContacts G S w)
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ u
  have hI9 : I.card = 9 := hu9
  have hOld (v : Fin 67) (hv : v ∈ I) : Bare G u v := (mem_filter.mp hv).2
  have huI : u ∉ I := fun h => G.irrefl (hOld u h).1
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  have hWidth : S.card = bareContacts G H u := by
    apply congrArg card
    ext v
    simp [S, I, and_comm]
  have hFive := c.nine_grade_nine_has_five_high_neighbors hAlpha hu9
  have hLocal := ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)
  have hFloor := c.nine_grade_nine_floor hAlpha I hI hI9
  have hQ : bareContacts G L u = L.card := by
    change (L.filter (Bare G u)).card = _
    rw [filter_eq_self.mpr (fun v hv => hOld v (mem_sdiff.mp hv).1)]
  have hPart : L.card + S.card = I.card := card_sdiff_add_card_inter I H
  have hHigh : (H \ I).card + S.card = 11 := c.high_partition I
  have hW : W.card = (H \ I).card - 1 := card_erase_of_mem huOut
  have hS5 (v : Fin 67) (hv : v ∈ S) : spokes G H v ≤ 5 := by
    obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
    have hCap := hSpokes v hvH
    by_contra! hSix
    exact c.nine_grade_nine_no_six_neighbor hAlpha hu hvH hu9 (by omega) (hOld v hvI)
  have hMark := c.marked_spoke_budget hI huOut
  change effective G I + bareContacts G L u + F ≤
    5 * L.card + (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card at hMark
  have hSpokeSum : D + ∑ v ∈ S, spokes G H v = 5 * S.card := by
    dsimp only [D]
    rw [← sum_add_distrib]
    have hEach (v : Fin 67) (hv : v ∈ S) : (5 - spokes G H v) + spokes G H v = 5 :=
      Nat.sub_add_cancel (hS5 v hv)
    rw [sum_congr rfl hEach, sum_const, smul_eq_mul, Nat.mul_comm]
  have hPrivate := ordinary_private_budget_of_local (P := ∅) c.fourFree hLocal
    (empty_subset _) (by simp)
  have hRetain : L.card ≤ (L.filter (G.Adj u)).card := by
    rw [filter_eq_self.mpr (fun v hv => (hOld v (mem_sdiff.mp hv).1).1)]
  have hOrdLow := ordinary_low_contacts_lower_bound hI hLocal.1
    (fun v _ => c.degree v) hu huI hRetain hPrivate
  change 2 * 67 + 15 * S.card + 0 + L.card ≤
    (∑ v ∈ S, ordinaryContacts G (lows H) v) + 17 * I.card + 2 * H.card at hOrdLow
  have hEleven := c.eleven
  have hEach (v : Fin 67) (hv : v ∈ S) :
      ordinaryContacts G (lows H) v + 2 * bareContacts G W v ≤
        10 + 6 * (5 - spokes G H v) := by
    have huv := hOld v (mem_inter.mp hv).1
    have hvu : Bare G v u :=
      ⟨huv.1.symm, fun ⟨z, hzv, hzu⟩ => huv.2 ⟨z, hzu, hzv⟩⟩
    have hEq : H.filter (Bare G v) = insert u (W.filter (Bare G v)) := by
      ext w
      constructor
      · intro hw
        obtain ⟨hwH, hvw⟩ := mem_filter.mp hw
        by_cases hwu : w = u
        · exact mem_insert.mpr (Or.inl hwu)
        · have hwI : w ∉ I := fun hwI => hI (mem_inter.mp hv).1 hwI hvw.1.ne hvw.1
          exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨hwu,
            mem_sdiff.mpr ⟨hwH, hwI⟩⟩, hvw⟩))
      · intro hw
        rcases mem_insert.mp hw with rfl | hw
        · exact mem_filter.mpr ⟨hu, hvu⟩
        · obtain ⟨hwW, hvw⟩ := mem_filter.mp hw
          exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_of_mem_erase hwW)).1, hvw⟩
    have hPair : bareContacts G H v = bareContacts G W v + 1 := by
      change (H.filter (Bare G v)).card = (W.filter (Bare G v)).card + 1
      rw [hEq, card_insert_of_notMem (fun h => (ne_of_mem_erase (mem_filter.mp h).1) rfl)]
    by_cases hv5 : spokes G H v = 5
    · simpa [hv5] using c.nine_grade_nine_five_spoke_cap hAlpha hv5 hPair
    · have hc := hS5 v hv
      have hb := (bare_degree_le_independence_number G v).trans_eq hAlpha
      have hOrd := ordinary_degree_high_low_partition G H v
      change ordinaryContacts G (lows H) v + ordinaryContacts G H v = G.degree v at hOrd
      have hLE : bareContacts G H v ≤ ordinaryContacts G H v :=
        card_le_card (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩)
      have hSplit := bare_grade_spoke_split (G := G) (H := H) v
      have := c.degree v
      omega
  have hSum := sum_le_sum (s := S) hEach
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hSum
  change (∑ v ∈ S, ordinaryContacts G (lows H) v) + 2 * ∑ v ∈ S, bareContacts G W v ≤
    S.card * 10 + 6 * D at hSum
  have hDemand := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) S W
  rw [sum_bareContacts_comm W S] at hDemand
  change (∑ v ∈ S, bareContacts G W v) + F = 2 * W.card + _ at hDemand
  omega

#print axioms Context.nine_bare_grade_le_eight

end Erdos151.Order67.ElevenHighThirteen
