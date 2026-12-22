import Order67TwelveHighElevenSixInitial

/-! A grade-ten high has at most four low spokes when all high spokes are at most six. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective low_bare_contacts_after_enlargement
  center_omitted_of_positive_low_bare_contacts bare_grade_spoke_split)
open ManyHigh (bareRow bare_row_cut markedShortage spokeDeficit)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.six_marked_budget_with_shortages (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hu : u ∈ H \ I) :
    effective G I + bareContacts G (I \ H) u + (I ∩ H).card + sixDeficit G H I +
      markedShortage G H I u ≤ 5 * I.card + 24 := by
  let many : ManyHigh.Context G H :=
    ⟨c.fourFree, c.no14, c.twelve.le.trans (by decide), c.lowGrade,
      fun v hv => (hSpokes v hv).trans (by decide)⟩
  have hBudget := many.marked_budget hI hu
  rw [c.twelve] at hBudget
  have hDef : spokeDeficit G H I = 2 * (I ∩ H).card + sixDeficit G H I := by
    unfold spokeDeficit sixDeficit
    calc
      _ = ∑ v ∈ I ∩ H, (2 + (6 - spokes G H v)) := sum_congr rfl fun v hv => by
        have := hSpokes v (mem_inter.mp hv).2
        omega
      _ = _ := by simp [sum_add_distrib, Nat.mul_comm]
  omega

private theorem bare_symm {u v : Fin 67} (h : Bare G u v) : Bare G v u :=
  ⟨h.1.symm, fun ⟨z, hzv, hzu⟩ => h.2 ⟨z, hzu, hzv⟩⟩

open Classical in
private noncomputable def highBare (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (u : Fin 67) :=
  H.filter (Bare G u)

open Classical in
private theorem Context.six_grade_ten_five_spoke_row (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    {p : Fin 67} (hp : p ∈ H) (hp10 : bareDegree G p = 10) (hp5 : spokes G H p = 5) :
    let S := highBare G H p
    ∃ q ∈ S, bareDegree G q = 10 ∧ spokes G H q = 5 ∧
      (∀ v ∈ S.erase q, bareDegree G v = 9 ∧ spokes G H v = 6) ∧
      ∀ w ∈ H \ insert p S, bareContacts G S w = 2 := by
  let B := bareRow G p
  let S := highBare G H p
  have hS : B ∩ H = S := by ext v; simp [B, S, highBare, bareRow, and_comm]
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ p
  have hB10 : B.card = 10 := hp10
  have hpB : p ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hpOut : p ∈ H \ B := mem_sdiff.mpr ⟨hp, hpB⟩
  have hCut := (bare_row_cut (G := G) (H := H) p).1
  change (B ∩ H).card + spokes G H p = bareDegree G p at hCut
  have hWidth : (B ∩ H).card = 5 := by omega
  have hS5 : S.card = 5 := hS ▸ hWidth
  have hKeep : bareContacts G (B \ H) p = 5 := by
    have hPart := card_sdiff_add_card_inter B H
    have hAll (v : Fin 67) (hv : v ∈ B \ H) : Bare G p v :=
      (mem_filter.mp (mem_sdiff.mp hv).1).2
    change ((B \ H).filter (Bare G p)).card = 5
    rw [filter_eq_self.mpr hAll]
    omega
  have hLocal : OrdinaryLocal G B := by
    by_contra hNot
    obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hB hNot
    have hI11 : I.card = 11 := by rw [hStep.size, hB10]
    have hRetain := low_bare_contacts_after_enlargement (H := H) p hStep
    have hpI := center_omitted_of_positive_low_bare_contacts hI
      (by omega : 0 < bareContacts G (I \ H) p)
    exact c.six_no_eleven_retaining_two hSpokes hI hI11 (mem_sdiff.mpr ⟨hp, hpI⟩) (by omega)
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hB hLocal hB10
  change 63 ≤ effective G B at hFloor
  have hMark := c.six_marked_budget_with_shortages hSpokes hB hpOut
  have hFull : bareContacts G B p = 10 := by
    have hAll (v : Fin 67) (hv : v ∈ B) : Bare G p v := (mem_filter.mp hv).2
    change (B.filter (Bare G p)).card = 10
    rw [filter_eq_self.mpr hAll, hB10]
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  change (∑ v ∈ B, bareDegree G v) = effective G B + _ at hRaw
  have hCenter := single_le_sum (s := univ \ B) (f := fun v => bareContacts G B v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ p, hpB⟩)
  have hCap := c.six_raw_grade_deficit hSpokes B
  have hEta : sixDeficit G H B = 1 := by omega
  have hShort : markedShortage G H B p = 0 := by omega
  have hLow : (∑ v ∈ B \ H, bareDegree G v) ≤ 25 := by
    have hPart := card_sdiff_add_card_inter B H
    have hCard : (B \ H).card = 5 := by omega
    simpa [hCard] using sum_le_sum (s := B \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  have hRawSplit := sum_sdiff (f := bareDegree G) (show B ∩ H ⊆ B from inter_subset_left)
  rw [sdiff_inter_self_left, hS] at hRawSplit
  obtain ⟨q, hq, hq10⟩ : ∃ q ∈ S, bareDegree G q = 10 := by
    by_contra! hNo
    have hEach (v : Fin 67) (hv : v ∈ S) : bareDegree G v ≤ 9 := by
      have := c.six_grade_le_ten hSpokes (mem_filter.mp hv).1
      have := hNo v hv
      omega
    have hSum : (∑ v ∈ S, bareDegree G v) ≤ 45 := by simpa [hS5] using sum_le_sum hEach
    omega
  have hq5 : spokes G H q = 5 := by
    have hqLe := c.six_grade_ten_spokes_le_five hSpokes (mem_filter.mp hq).1 hq10
    have hqDef := single_le_sum (s := S) (f := fun v => 6 - spokes G H v)
      (fun _ _ => Nat.zero_le _) hq
    unfold sixDeficit at hEta
    rw [hS] at hEta
    omega
  let P := S.erase q
  have hP4 : P.card = 4 := by rw [card_erase_of_mem hq, hS5]
  have hDef : (∑ v ∈ P, (6 - spokes G H v)) + (6 - spokes G H q) = sixDeficit G H B := by
    unfold sixDeficit
    rw [hS]
    exact sum_erase_add S (fun v => 6 - spokes G H v) hq
  have hSpokeP (v : Fin 67) (hv : v ∈ P) : spokes G H v = 6 := by
    have hvH := (mem_filter.mp (mem_of_mem_erase hv)).1
    have hAbove := single_le_sum (s := P) (f := fun w => 6 - spokes G H w)
      (fun _ _ => Nat.zero_le _) hv
    have := hSpokes v hvH
    omega
  have hGradeP (v : Fin 67) (hv : v ∈ P) : bareDegree G v ≤ 9 := by
    have hvH := (mem_filter.mp (mem_of_mem_erase hv)).1
    have hBound := c.six_grade_le_ten hSpokes hvH
    by_contra! hLarge
    have hFive := c.six_grade_ten_spokes_le_five hSpokes hvH (by omega)
    have := hSpokeP v hv
    omega
  have hGradeExact (v : Fin 67) (hv : v ∈ P) : bareDegree G v = 9 := by
    by_contra hNe
    have hLess : bareDegree G v < 9 := lt_of_le_of_ne (hGradeP v hv) hNe
    have hStrict : (∑ v ∈ P, bareDegree G v) < 36 := by
      simpa [hP4] using sum_lt_sum (s := P) hGradeP ⟨v, hv, hLess⟩
    have hSum := sum_erase_add S (bareDegree G) hq
    change (∑ v ∈ P, bareDegree G v) + bareDegree G q = _ at hSum
    omega
  refine ⟨q, hq, hq10, hq5, (fun v hv => ⟨hGradeExact v hv, hSpokeP v hv⟩), ?_⟩
  intro w hw
  obtain ⟨hwH, hwO⟩ := mem_sdiff.mp hw
  have hwp : w ≠ p := fun e => hwO (mem_insert.mpr (Or.inl e))
  have hwB : w ∉ B := by
    intro h
    apply hwO
    apply mem_insert_of_mem
    change w ∈ S
    rw [← hS]
    exact mem_inter.mpr ⟨h, hwH⟩
  have hwErase : w ∈ (H \ B).erase p := mem_erase.mpr ⟨hwp, mem_sdiff.mpr ⟨hwH, hwB⟩⟩
  have hLower := single_le_sum (s := (H \ B).erase p)
    (f := fun v => 2 - bareContacts G (B ∩ H) v) (fun _ _ => Nat.zero_le _) hwErase
  change 2 - bareContacts G (B ∩ H) w ≤ markedShortage G H B p at hLower
  rw [hS] at hLower
  have hPair : insert p ({w} : Finset (Fin 67)) ⊆ univ \ B := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_sdiff.mpr ⟨mem_univ _, hpB⟩
    · rw [mem_singleton.mp hv]
      exact mem_sdiff.mpr ⟨mem_univ _, hwB⟩
  have hExcess := sum_le_sum_of_subset_of_nonneg (f := fun v => bareContacts G B v - 2)
    hPair (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using hwp.symm : p ∉ ({w} : Finset (Fin 67))), sum_singleton] at hExcess
  change (bareContacts G B p - 2) + (bareContacts G B w - 2) ≤
    ∑ v ∈ univ \ B, (bareContacts G B v - 2) at hExcess
  have hSB : S ⊆ B := by
    rw [← hS]
    exact inter_subset_left
  have hUpper : bareContacts G S w ≤ bareContacts G B w :=
    card_le_card (filter_subset_filter _ hSB)
  change bareContacts G S w = 2
  omega

open Classical in
private theorem bareContacts_insert {A : Finset (Fin 67)} {v w : Fin 67} (hv : v ∉ A) :
    bareContacts G (insert v A) w = bareContacts G A w + if Bare G w v then 1 else 0 := by
  have hNot : v ∉ A.filter (Bare G w) := fun h => hv (mem_filter.mp h).1
  by_cases h : Bare G w v <;> simp [bareContacts, filter_insert, h, hNot]

open Classical in
theorem Context.six_grade_ten_spokes_le_four (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {p : Fin 67} (hp : p ∈ H)
    (hp10 : bareDegree G p = 10) : spokes G H p ≤ 4 := by
  by_contra! hLarge
  have hp5 : spokes G H p = 5 := by
    have := c.six_grade_ten_spokes_le_five hSpokes hp hp10
    omega
  obtain ⟨q, hq, hq10, hq5, hP, hSatP⟩ := c.six_grade_ten_five_spoke_row hSpokes hp hp10 hp5
  have hpq := (mem_filter.mp hq).2
  have hqH := (mem_filter.mp hq).1
  obtain ⟨z, hz, hz10, hz5, hQ₀, hSatQ⟩ :=
    c.six_grade_ten_five_spoke_row hSpokes hqH hq10 hq5
  have hpQ : p ∈ highBare G H q := mem_filter.mpr ⟨hp, bare_symm hpq⟩
  have hzEq : z = p := by
    by_contra hn
    have hNine := (hQ₀ p (mem_erase.mpr ⟨Ne.symm hn, hpQ⟩)).1
    omega
  subst z
  let P := (highBare G H p).erase q
  let Q := (highBare G H q).erase p
  have hpNotP : p ∉ P := fun h => G.irrefl (mem_filter.mp (mem_of_mem_erase h)).2.1
  have hqNotQ : q ∉ Q := fun h => G.irrefl (mem_filter.mp (mem_of_mem_erase h)).2.1
  have hpNotQ : p ∉ Q := notMem_erase _ _
  have hqNotP : q ∉ P := notMem_erase _ _
  have hPH : P ⊆ H := fun _ hv => (mem_filter.mp (mem_of_mem_erase hv)).1
  have hQH : Q ⊆ H := fun _ hv => (mem_filter.mp (mem_of_mem_erase hv)).1
  have hPDis : Disjoint P Q := disjoint_left.mpr fun v hvP hvQ =>
    hpq.2 ⟨v, (mem_filter.mp (mem_of_mem_erase hvP)).2.1.symm,
      (mem_filter.mp (mem_of_mem_erase hvQ)).2.1.symm⟩
  have hPFull : highBare G H p = insert q P := (insert_erase hq).symm
  have hQFull : highBare G H q = insert p Q := (insert_erase hpQ).symm
  have hRowP (v : Fin 67) (hv : v ∈ Q) : bareContacts G P v = 1 := by
    have hvNot : v ∉ highBare G H p := by
      rw [hPFull]
      exact fun h => (mem_insert.mp h).elim (fun e => hqNotQ (e ▸ hv))
        (fun hP => disjoint_left.mp hPDis hP hv)
    have hSat := hSatP v (mem_sdiff.mpr ⟨hQH hv, fun h =>
      (mem_insert.mp h).elim (fun e => hpNotQ (e ▸ hv)) hvNot⟩)
    have hEdge := bare_symm (mem_filter.mp (mem_of_mem_erase hv)).2
    rw [hPFull, bareContacts_insert hqNotP, if_pos hEdge] at hSat
    omega
  have hRowQ (v : Fin 67) (hv : v ∈ P) : bareContacts G Q v = 1 := by
    have hvNot : v ∉ highBare G H q := by
      rw [hQFull]
      exact fun h => (mem_insert.mp h).elim (fun e => hpNotP (e ▸ hv))
        (fun hQ => disjoint_left.mp hPDis hv hQ)
    have hSat := hSatQ v (mem_sdiff.mpr ⟨hPH hv, fun h =>
      (mem_insert.mp h).elim (fun e => hqNotP (e ▸ hv)) hvNot⟩)
    have hEdge := bare_symm (mem_filter.mp (mem_of_mem_erase hv)).2
    rw [hQFull, bareContacts_insert hpNotQ, if_pos hEdge] at hSat
    omega
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hI11 := hI.card_eq.trans c.eleven
  obtain ⟨hX5, hSpokeX, _, _⟩ := c.six_maximum_support hSpokes hI.isIndepSet hI11
  let X := I ∩ H
  change X.card = 5 at hX5
  have hXSub : X ⊆ P ∪ Q := by
    intro v hv
    have hvH := (mem_inter.mp hv).2
    have hv6 := hSpokeX v hv
    by_contra hOut
    have hNotP : v ∉ P := fun h => hOut (mem_union_left _ h)
    have hNotQ : v ∉ Q := fun h => hOut (mem_union_right _ h)
    have hvp : v ≠ p := fun e => by rw [e, hp5] at hv6; omega
    have hvq : v ≠ q := fun e => by rw [e, hq5] at hv6; omega
    have hMissP : v ∉ highBare G H p := by
      rw [hPFull]
      exact fun h => (mem_insert.mp h).elim hvq hNotP
    have hMissQ : v ∉ highBare G H q := by
      rw [hQFull]
      exact fun h => (mem_insert.mp h).elim hvp hNotQ
    have hNoP : ¬ Bare G v p := fun h => hMissP (mem_filter.mpr ⟨hvH, bare_symm h⟩)
    have hNoQ : ¬ Bare G v q := fun h => hMissQ (mem_filter.mpr ⟨hvH, bare_symm h⟩)
    have hCountP := hSatP v (mem_sdiff.mpr ⟨hvH, fun h => (mem_insert.mp h).elim hvp hMissP⟩)
    have hCountQ := hSatQ v (mem_sdiff.mpr ⟨hvH, fun h => (mem_insert.mp h).elim hvq hMissQ⟩)
    rw [hPFull, bareContacts_insert hqNotP, if_neg hNoQ, add_zero] at hCountP
    rw [hQFull, bareContacts_insert hpNotQ, if_neg hNoP, add_zero] at hCountQ
    have hBound : 4 ≤ bareContacts G H v := by
      have hSubset : P.filter (Bare G v) ∪ Q.filter (Bare G v) ⊆ H.filter (Bare G v) := by
        intro x hx
        rcases mem_union.mp hx with hx | hx
        · exact mem_filter.mpr ⟨hPH (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
        · exact mem_filter.mpr ⟨hQH (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
      have hCard := card_le_card hSubset
      rw [card_union_of_disjoint (hPDis.mono (filter_subset _ _) (filter_subset _ _))] at hCard
      change bareContacts G P v + bareContacts G Q v ≤ bareContacts G H v at hCard
      omega
    have hSplit := bare_grade_spoke_split (G := G) (H := H) v
    have hMax := c.six_grade_le_ten hSpokes hvH
    have hTen : bareDegree G v = 10 := by omega
    have hFive := c.six_grade_ten_spokes_le_five hSpokes hvH hTen
    omega
  have hQ4 : Q.card = 4 := by
    have hRow := (bare_row_cut (G := G) (H := H) q).1
    have hEq : bareRow G q ∩ H = highBare G H q := by ext x; simp [bareRow, highBare, and_comm]
    rw [hEq, hq5, hq10] at hRow
    change ((highBare G H q).erase p).card = 4
    rw [card_erase_of_mem hpQ]
    omega
  let A := X ∩ P
  let D := Q \ X
  have hEach (v : Fin 67) (hv : v ∈ A) : bareContacts G D v = 1 := by
    have hFilter : D.filter (Bare G v) = Q.filter (Bare G v) := by
      ext w
      simp only [D, mem_filter, mem_sdiff]
      constructor
      · exact fun ⟨⟨hw, _⟩, he⟩ => ⟨hw, he⟩
      · rintro ⟨hw, he⟩
        exact ⟨⟨hw, fun hwX => hI.isIndepSet (mem_inter.mp (mem_inter.mp hv).1).1
          (mem_inter.mp hwX).1 he.1.ne he.1⟩, he⟩
    change (D.filter (Bare G v)).card = 1
    rw [hFilter]
    exact hRowQ v (mem_inter.mp hv).2
  have hAtMost (v : Fin 67) (hv : v ∈ D) : bareContacts G A v ≤ 1 :=
    (card_le_card (filter_subset_filter _ (inter_subset_right : A ⊆ P))).trans_eq
      (hRowP v (mem_sdiff.mp hv).1)
  have hSum : A.card ≤ D.card := by
    have hLeft : (∑ v ∈ A, bareContacts G D v) = A.card := by
      exact (sum_congr rfl hEach).trans (by simp)
    have hRight : (∑ v ∈ D, bareContacts G A v) ≤ D.card := by
      simpa using sum_le_sum (s := D) hAtMost
    rw [sum_bareContacts_comm A D] at hLeft
    omega
  have hXPart : X = A ∪ (X ∩ Q) := by
    ext v
    simp only [A, mem_union, mem_inter]
    exact ⟨fun hv => (mem_union.mp (hXSub hv)).elim
      (fun h => Or.inl ⟨hv, h⟩) (fun h => Or.inr ⟨hv, h⟩),
      fun h => h.elim And.left And.left⟩
  have hCard : X.card = A.card + (X ∩ Q).card := by
    calc
      _ = (A ∪ (X ∩ Q)).card := congrArg card hXPart
      _ = _ := card_union_of_disjoint (hPDis.mono inter_subset_right inter_subset_right)
  have hPart := card_sdiff_add_card_inter Q X
  rw [inter_comm Q X] at hPart
  change D.card + (X ∩ Q).card = Q.card at hPart
  omega

#print axioms Context.six_grade_ten_spokes_le_four

end Erdos151.Order67.TwelveHighEleven
