import Order67TenHighNineLowDegree

/-! A grade-eight center cannot have exactly three bare high neighbors. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem bare_contact_card_of_subset {u : Fin 67} {A I : Finset (Fin 67)}
    (hAI : A ⊆ I) (hBare : ∀ v ∈ A, Bare G u v) : A.card ≤ bareContacts G I u :=
  card_le_card fun v hv => mem_filter.mpr ⟨hAI hv, hBare v hv⟩

open Classical in
theorem nine_bare_eight_private_count {u : Fin 67} {B K : Finset (Fin 67)}
    (hDegree : ∀ v, G.degree v ≤ 13) (hB : G.IsIndepSet B) (hB8 : B.card = 8)
    (hBK : B ⊆ K) (hK : K = univ \ {u}) (hEdges : ∀ v ∈ B, G.Adj v u)
    (hDom : ∀ v ∈ K \ B, 0 < ordinaryContacts G B v) :
    20 + (∑ v ∈ B, (13 - G.degree v)) ≤ (oneContact G B (K \ B)).card := by
  have hK66 : K.card = 66 := by rw [hK]; simp [card_sdiff]
  have hInc := induced_incidence_bound hB hBK hDom
  have hPoint (v : Fin 67) (hv : v ∈ B) : ordinaryContacts G K v + (13 - G.degree v) = 12 := by
    have hPart := ordinary_degree_high_low_partition G {u} v
    change ordinaryContacts G (univ \ {u}) v + ordinaryContacts G {u} v = G.degree v at hPart
    have hOne : ordinaryContacts G {u} v = 1 := by
      change (({u} : Finset (Fin 67)).filter (G.Adj v)).card = 1
      rw [filter_singleton, if_pos (hEdges v hv), card_singleton]
    rw [← hK, hOne] at hPart
    have := hDegree v
    omega
  have hSum : (∑ v ∈ B, (ordinaryContacts G K v + (13 - G.degree v))) = 96 := by
    calc
      _ = ∑ _v ∈ B, (12 : Nat) := sum_congr rfl hPoint
      _ = _ := by simp [hB8]
  rw [sum_add_distrib] at hSum
  omega

open Classical in
/-- A bare-eight row has a private count obstruction at high width three. -/
theorem Context.nine_grade_eight_bare_width_ne_three (c : Context G H)
    (hAlpha : G.indepNum = 9) {u : Fin 67} (hu8 : bareDegree G u = 8) :
    ((univ.filter (Bare G u)) ∩ H).card ≠ 3 := by
  intro hWidth3
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  let K := (univ : Finset (Fin 67)) \ {u}
  let P := oneContact G B (K \ B)
  let U := (H \ B).erase u
  have huH : u ∈ H := by
    by_contra hOut
    have := c.lowGrade u hOut
    omega
  have hB8 : B.card = 8 := hu8
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hBK : B ⊆ K := fun v hv => mem_sdiff.mpr ⟨mem_univ _, fun hvu => huB ((mem_singleton.mp hvu) ▸ hv)⟩
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  change (B ∩ H).card = 3 at hWidth3
  have hDom (v : Fin 67) (hv : v ∈ K \ B) : 0 < ordinaryContacts G B v := by
    by_contra! hZero
    have hvB := (mem_sdiff.mp hv).2
    have hvu : v ≠ u := fun h => (mem_sdiff.mp (mem_sdiff.mp hv).1).2 (mem_singleton.mpr h)
    have hMiss (x : Fin 67) (hx : x ∈ B) : ¬ G.Adj v x := by
      intro hEdge
      have hPos : 0 < ordinaryContacts G B v := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hEdge⟩⟩
      omega
    let I := insert v B
    have hI : G.IsIndepSet I := indep_insert_of_misses hB hMiss
    have hI9 : I.card = 9 := by rw [card_insert_of_notMem hvB, hB8]
    have huI : u ∉ I := by simp [I, huB, hvu.symm]
    have hR : 8 ≤ bareContacts G I u := by
      rw [← hB8]
      exact bare_contact_card_of_subset (subset_insert v B) hOld
    have hSub : I ∩ H ⊆ insert v (B ∩ H) := by
      intro x hx
      obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxI with rfl | hxB
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hxB, hxH⟩)
    have hWidth := (card_le_card hSub).trans (card_insert_le _ _)
    have hBound := c.nine_centered_width_cap hAlpha hI hI9 huI hR
    omega
  have hPrivate := nine_bare_eight_private_count c.degree hB hB8 hBK rfl
    (fun v hv => (hOld v hv).1.symm) hDom
  change 20 + (∑ v ∈ B, (13 - G.degree v)) ≤ P.card at hPrivate
  have hSwap (a : Fin 67) (ha : a ∈ B) (x y : Fin 67)
      (hx : x ∈ fiber G B (K \ B) a) (hy : y ∈ fiber G B (K \ B) a)
      (hxy : x ≠ y) (hMiss : ¬ G.Adj x y) :
      let I := insert x (insert y (B.erase a))
      G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I ∧ 7 ≤ bareContacts G I u := by
    obtain ⟨hI, hSize⟩ := swap_two hB ha (fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2)
      (fiber_private hy (mem_sdiff.mp (mem_filter.mp hy).1).2) hxy hMiss
    dsimp only
    refine ⟨hI, hSize.trans (by omega), ?_, ?_⟩
    · have hSub : insert x (insert y (B.erase a)) ⊆ K :=
        insert_subset (mem_sdiff.mp (mem_filter.mp hx).1).1
          (insert_subset (mem_sdiff.mp (mem_filter.mp hy).1).1 ((erase_subset _ _).trans hBK))
      exact fun h => (mem_sdiff.mp (hSub h)).2 (mem_singleton_self _)
    · have hE7 : (B.erase a).card = 7 := by rw [card_erase_of_mem ha, hB8]
      rw [← hE7]
      exact bare_contact_card_of_subset ((subset_insert y _).trans (subset_insert x _))
        (fun v hv => hOld v (mem_of_mem_erase hv))
  let L := (K \ B) \ H
  have hLowFiber (a : Fin 67) (ha : a ∈ B) : G.IsClique (fiber G B L a : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hMiss
    have hLift (v : Fin 67) (hv : v ∈ fiber G B L a) : v ∈ fiber G B (K \ B) a := by
      obtain ⟨hvL, hvA⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨(mem_sdiff.mp hvL).1, hvA⟩
    obtain ⟨hI, hI9, huI, hR⟩ := hSwap a ha x y (hLift x hx) (hLift y hy) hxy hMiss
    let I := insert x (insert y (B.erase a))
    have hxH := (mem_sdiff.mp (mem_filter.mp hx).1).2
    have hyH := (mem_sdiff.mp (mem_filter.mp hy).1).2
    have hSub : I ∩ H ⊆ B ∩ H := by
      intro v hv
      obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvI with rfl | hvI
      · exact (hxH hvH).elim
      · rcases mem_insert.mp hvI with rfl | hvE
        · exact (hyH hvH).elim
        · exact mem_inter.mpr ⟨mem_of_mem_erase hvE, hvH⟩
    have hWidth := card_le_card hSub
    have hBound := c.nine_centered_width_cap hAlpha hI hI9 huI hR
    change 52 + (7 - 2) ≤ 45 + 3 * (I ∩ H).card at hBound
    omega
  have hCountLow : (P \ H).card ≤ 16 := by
    have hEq : P \ H = oneContact G B L := by ext v; simp [P, L, oneContact] <;> tauto
    have hCap (a : Fin 67) (ha : a ∈ B) : (fiber G B L a).card ≤ 2 :=
      fiber_card_le_two c.fourFree (hLowFiber a ha)
    have hSum := sum_le_sum (s := B) hCap
    rw [sum_fiber_sizes] at hSum
    simpa [hEq, hB8] using hSum
  have hU6 : U.card = 6 := by
    have hOutside := c.high_partition B
    have huOut : u ∈ H \ B := mem_sdiff.mpr ⟨huH, huB⟩
    have h : U.card = (H \ B).card - 1 := card_erase_of_mem huOut
    omega
  have hCountHigh : (P ∩ H).card ≤ 6 := by
    rw [← hU6]
    apply card_le_card
    intro v hv
    obtain ⟨hvP, hvH⟩ := mem_inter.mp hv
    obtain ⟨hvK, hvB⟩ := mem_sdiff.mp (mem_filter.mp hvP).1
    exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hvK).2 (mem_singleton.mpr h), mem_sdiff.mpr ⟨hvH, hvB⟩⟩
  have hPCount := card_sdiff_add_card_inter P H
  have hOldGrade (v : Fin 67) (hv : v ∈ B ∩ H) : bareDegree G v ≤ 7 := by
    by_contra! hLarge
    have hUDegree := c.nine_large_grade_ordinary_degree_le_ten hAlpha hLarge
    have hCharge := single_le_sum (f := fun v => 13 - G.degree v)
      (fun _ _ => Nat.zero_le _) (mem_inter.mp hv).1
    omega
  have hClique (a : Fin 67) (ha : a ∈ B) : G.IsClique (fiber G B (K \ B) a : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hMiss
    let I := insert x (insert y (B.erase a))
    let S := I ∩ H
    let T := (B.erase a) ∩ H
    obtain ⟨hI, hI9, huI, hR⟩ := hSwap a ha x y hx hy hxy hMiss
    change G.IsIndepSet I at hI
    change u ∉ I at huI
    change I.card = 9 at hI9
    change 7 ≤ bareContacts G I u at hR
    have hTSub : T ⊆ B ∩ H := inter_subset_inter_right (erase_subset _ _)
    have hTChosen : T ⊆ S := inter_subset_inter_right ((subset_insert y _).trans (subset_insert x _))
    have hTLow : 2 ≤ T.card := by
      have hEq : T = (B ∩ H).erase a := by ext v; simp only [T, mem_erase, mem_inter]; tauto
      rw [hEq]
      by_cases h : a ∈ B ∩ H
      · rw [card_erase_of_mem h, hWidth3]
      · rw [erase_eq_of_notMem h, hWidth3] <;> decide
    have hTUp := card_le_card hTSub
    have hSSub : S ⊆ insert x (insert y T) := by
      intro v hv
      obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvI with rfl | hvI
      · exact mem_insert_self _ _
      · rcases mem_insert.mp hvI with rfl | hvE
        · exact mem_insert_of_mem (mem_insert_self _ _)
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hvE, hvH⟩))
    have hSU := (card_le_card hSSub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1))
    have hGradeSum (v : Fin 67) : bareDegree G v ≤ 8 := c.nine_bare_grade_le_eight hAlpha v
    have hOldSum : (∑ v ∈ T, bareDegree G v) ≤ 7 * T.card := by
      have h := sum_le_sum (s := T) (fun v hv => hOldGrade v (hTSub hv))
      simpa [Nat.mul_comm] using h
    have hNewSum : (∑ v ∈ S \ T, bareDegree G v) ≤ 8 * (S \ T).card := by
      simpa [Nat.mul_comm] using (sum_le_sum (s := S \ T) (fun v _ => hGradeSum v))
    have hCut := sum_sdiff (f := bareDegree G) hTChosen
    have hTS := card_sdiff_add_card_inter S T
    rw [inter_eq_right.mpr hTChosen] at hTS
    have hPart := card_sdiff_add_card_inter I H
    change (I \ H).card + S.card = I.card at hPart
    have hLowSum : (∑ v ∈ I \ H, bareDegree G v) ≤ 5 * (I \ H).card := by
      simpa [Nat.mul_comm] using sum_le_sum (s := I \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
    have hISplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
    change (∑ v ∈ I \ (I ∩ H), bareDegree G v) + (∑ v ∈ S, bareDegree G v) = _ at hISplit
    rw [sdiff_inter_self_left] at hISplit
    have hRaw := bareDegree_sum_eq_effective_add_excess (I := I) hI
    change (∑ v ∈ I, bareDegree G v) = effective G I +
      ∑ v ∈ univ \ I, (bareContacts G I v - 2) at hRaw
    have hFloor := c.nine_floor hAlpha I hI hI9
    have hCharge := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
    have hShape : S.card = 5 ∧ T.card = 3 ∧ (S \ T).card = 2 := by omega
    have hNewGrade (v : Fin 67) (hv : v ∈ S \ T) : bareDegree G v = 8 := by
      by_contra hNe
      have hOne := lt_of_le_of_ne (hGradeSum v) hNe
      have hSum := sum_lt_sum (s := S \ T) (fun w _ => hGradeSum w) ⟨v, hv, hOne⟩
      have hLess : (∑ w ∈ S \ T, bareDegree G w) < 16 := by simpa [hShape.2.2] using hSum
      omega
    have hEach (v : Fin 67) (hv : v ∈ S) : spokes G H v ≤ 5 := by
      by_cases hvT : v ∈ T
      · have hvB := (mem_inter.mp (hTSub hvT)).1
        have hvH := (mem_inter.mp hv).2
        have hCap := c.nine_spokes_le_six hAlpha v hvH
        by_contra! hBig
        exact c.nine_grade_at_least_eight_no_six_spoke_neighbor hAlpha huH hvH (by omega)
          (by omega) (hOld v hvB)
      · exact c.nine_grade_eight_spokes_le_five hAlpha (mem_inter.mp hv).2
          (hNewGrade v (mem_sdiff.mpr ⟨hv, hvT⟩))
    have hSpokeSum : (∑ v ∈ S, spokes G H v) ≤ 5 * S.card := by
      simpa [Nat.mul_comm] using sum_le_sum (s := S) hEach
    have hCenter := bareContacts_partition (I := I) (H := H) (G := G) u
    have hHighCenter : bareContacts G (I ∩ H) u ≤ (B ∩ H).card := by
      apply card_le_card
      intro v hv
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩,
        (mem_inter.mp (mem_filter.mp hv).1).2⟩
    have hHighPart := c.high_partition I
    change (H \ I).card + S.card = 10 at hHighPart
    have hMark := c.marked_spoke_budget (I := I) hI (mem_sdiff.mpr ⟨huH, huI⟩)
    change effective G I + bareContacts G (I \ H) u +
      (∑ v ∈ (H \ I).erase u, (2 - bareContacts G S v)) ≤
      5 * (I \ H).card + (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card at hMark
    omega
  have hCap (a : Fin 67) (ha : a ∈ B) : (fiber G B (K \ B) a).card ≤ 2 :=
    fiber_card_le_two c.fourFree (hClique a ha)
  have hSum := sum_le_sum (s := B) hCap
  rw [sum_fiber_sizes] at hSum
  have hBound : P.card ≤ 16 := by simpa [P, hB8] using hSum
  omega

#print axioms Context.nine_grade_eight_bare_width_ne_three

end
end Erdos151.Order67.TenHighThirteen
