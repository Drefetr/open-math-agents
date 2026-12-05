import Order67ElevenHighNineInitial
import Order67TenHighNineLowDegree

/-! Centered bare-grade and ordinary low-degree inequalities at independence nine. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh
open TenHighThirteen (nine_bare_neighborhood_width bare_neighborhood_union_extra_independent
  ordinary_low_contacts_add_bare_degree_le)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- A retained center pays its excess from the bare sum of a maximum nine. -/
theorem nine_grade_eight_centered_width_cap_of_low_grade
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 9) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hGradeAll : ∀ v ∈ H, bareDegree G v ≤ 8) {I : Finset (Fin 67)} {u : Fin 67} {r : Nat}
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (huI : u ∉ I)
    (hContact : r ≤ bareContacts G I u) : 52 + (r - 2) ≤ 45 + 3 * (I ∩ H).card := by
  have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine hG hNo14 hI
    (ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)) hI9
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hCap := independent_bare_sum_high_low_cap hLow (I := I) (r := 8)
    (fun v hv => hGradeAll v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  have hCharge := single_le_sum (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  omega

open Classical in
theorem Context.nine_grade_eight_centered_width_cap (c : Context G H)
    (hAlpha : G.indepNum = 9) (hGradeAll : ∀ v ∈ H, bareDegree G v ≤ 8)
    {I : Finset (Fin 67)} {u : Fin 67} {r : Nat}
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (huI : u ∉ I)
    (hContact : r ≤ bareContacts G I u) : 52 + (r - 2) ≤ 45 + 3 * (I ∩ H).card :=
  nine_grade_eight_centered_width_cap_of_low_grade c.fourFree c.no14 hAlpha c.lowGrade
    hGradeAll hI hI9 huI hContact

open Classical in
private theorem nine_extra_low_extension_cap
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 9) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hGradeAll : ∀ v ∈ H, bareDegree G v ≤ 8)
    {u : Fin 67} {T : Finset (Fin 67)}
    (hExtra : ∀ v ∈ T, G.Adj u v ∧ ¬ Bare G u v) (hTL : T ⊆ lows H)
    (hT : G.IsIndepSet T) (hSize : bareDegree G u + T.card = 9) :
    52 + (bareDegree G u - 2) ≤ 45 + 3 * (bareDegree G u - spokes G H u) := by
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  let I := B ∪ T
  have hBSize : B.card = bareDegree G u := rfl
  have hI : G.IsIndepSet I := bare_neighborhood_union_extra_independent hExtra hT
  have hDis : Disjoint B T := disjoint_left.mpr fun v hv hvT => (hExtra v hvT).2 (mem_filter.mp hv).2
  have hI9 : I.card = 9 := (card_union_of_disjoint hDis).trans (by omega)
  have huI : u ∉ I := by
    intro hu
    rcases mem_union.mp hu with huB | huT
    · exact G.irrefl (mem_filter.mp huB).2.1
    · exact G.irrefl (hExtra u huT).1
  have hContact : bareDegree G u ≤ bareContacts G I u := by
    change B.card ≤ (I.filter (Bare G u)).card
    exact card_le_card fun v hv => mem_filter.mpr ⟨mem_union_left _ hv, (mem_filter.mp hv).2⟩
  have hHigh : I ∩ H = B ∩ H := by
    ext x
    change x ∈ (B ∪ T) ∩ H ↔ x ∈ B ∩ H
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hxB | hxT, hxH⟩
      · exact ⟨hxB, hxH⟩
      · exact ((mem_sdiff.mp (hTL hxT)).2 hxH).elim
    · exact fun ⟨hxB, hxH⟩ => ⟨Or.inl hxB, hxH⟩
  have hWidth := nine_bare_neighborhood_width (G := G) (H := H) u
  change (B ∩ H).card + spokes G H u = bareDegree G u at hWidth
  have hBound := nine_grade_eight_centered_width_cap_of_low_grade hG hNo14 hAlpha hLow
    hGradeAll hI hI9 huI hContact
  rw [hHigh] at hBound
  omega

open Classical in
/-- A grade-six or grade-seven high has ordinary low degree at most eleven
or eight, respectively. -/
theorem nine_ordinary_low_degree_of_grade_six_or_seven_of_grade_le_eight
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 9) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hGradeAll : ∀ v ∈ H, bareDegree G v ≤ 8)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {u : Fin 67} (hGrade : 6 ≤ bareDegree G u ∧ bareDegree G u ≤ 7) :
    ordinaryContacts G (lows H) u ≤ 5 + 3 * (8 - bareDegree G u) := by
  let E := (lows H).filter fun v => G.Adj u v ∧ ¬ Bare G u v
  have hPart : ordinaryContacts G (lows H) u = spokes G H u + E.card := by
    let A := (lows H).filter (G.Adj u)
    have hBare : A.filter (Bare G u) = (lows H).filter (Bare G u) := by
      ext v
      simp only [A, mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2⟩⟩
    have hExtra : A.filter (fun v => ¬ Bare G u v) = E := by ext v; simp [A, E, and_assoc]
    have h := card_filter_add_card_filter_not (s := A) (Bare G u)
    rw [hBare, hExtra] at h
    exact h.symm
  have hE (v : Fin 67) (hv : v ∈ E) : G.Adj u v ∧ ¬ Bare G u v := (mem_filter.mp hv).2
  have hEL : E ⊆ lows H := filter_subset _ _
  have hTri : G.CliqueFreeOn (E : Set (Fin 67)) 3 := by
    intro T hTE hTC
    exact hG _ (hTC.insert (a := u) fun v hv => (hE v (hTE hv)).1)
  have hGradeCases : bareDegree G u = 6 ∨ bareDegree G u = 7 := by omega
  rcases hGradeCases with h6 | h7
  · by_cases hSmall : spokes G H u ≤ 2
    · have hSum := ordinary_low_contacts_add_bare_degree_le (G := G) (H := H) u
      change ordinaryContacts G (lows H) u + bareDegree G u ≤
        spokes G H u + G.degree u at hSum
      have hDegree : G.degree u ≤ 13 := by
        simpa using hNo14 (G.neighborFinset u)
          (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG u)
      omega
    · have hNoTriple (T : Finset (Fin 67)) (hTE : T ⊆ E) (hT : G.IsIndepSet T) : T.card ≤ 2 := by
        by_contra! hBig
        obtain ⟨R, hRT, hR3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
        have hRE := hRT.trans hTE
        have hBound := nine_extra_low_extension_cap hG hNo14 hAlpha hLow hGradeAll
          (fun v hv => hE v (hRE hv))
          (hRE.trans hEL) (hT.mono (coe_subset.mpr hRT)) (by omega)
        omega
      have hE5 := triangleFree_independentTwo_card_le_five hTri hNoTriple
      have hSpokeCap : spokes G H u ≤ bareDegree G u := by
        have := eight_high_total_bare_degree_eq_low_add_high (G := G) H u
        exact show bareContacts G (univ \ H) u ≤ _ by omega
      omega
  · by_cases hSmall : spokes G H u ≤ 3
    · have hNoTriple (T : Finset (Fin 67)) (hTE : T ⊆ E) (hT : G.IsIndepSet T) : T.card ≤ 2 := by
        by_contra! hBig
        obtain ⟨R, hRT, hR3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
        have hRE := hRT.trans hTE
        let B := (univ : Finset (Fin 67)).filter (Bare G u)
        have hB7 : B.card = 7 := h7
        have hDis : Disjoint B R := disjoint_left.mpr fun v hv hvR => (hE v (hRE hvR)).2 (mem_filter.mp hv).2
        have hI := bare_neighborhood_union_extra_independent (fun v hv => hE v (hRE hv))
          (hT.mono (coe_subset.mpr hRT))
        have hSize := card_union_of_disjoint hDis
        have hCap := hI.card_le_indepNum
        change (B ∪ R).card ≤ G.indepNum at hCap
        omega
      have hE5 := triangleFree_independentTwo_card_le_five hTri hNoTriple
      omega
    · have hClique : G.IsClique (E : Set (Fin 67)) := by
        intro x hx y hy hxy
        by_contra hMiss
        let T : Finset (Fin 67) := {x, y}
        have hT2 : T.card = 2 := by simp [T, hxy]
        have hTE : T ⊆ E := insert_subset hx (singleton_subset_iff.mpr hy)
        have hY : G.IsIndepSet ({y} : Finset (Fin 67)) := by
          intro a ha b hb hne
          exact (hne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
        have hT : G.IsIndepSet T := indep_insert_of_misses hY (by
          intro z hz
          rw [mem_singleton.mp hz]
          exact hMiss)
        have hBound := nine_extra_low_extension_cap hG hNo14 hAlpha hLow hGradeAll
          (fun v hv => hE v (hTE hv))
          (hTE.trans hEL) hT (by omega)
        omega
      have hE2 : E.card ≤ 2 := by
        by_contra! hBig
        obtain ⟨T, hTE, hT3⟩ := exists_subset_card_eq (show 3 ≤ E.card by omega)
        have hTC : G.IsNClique 3 T := ⟨hClique.subset (coe_subset.mpr hTE), hT3⟩
        exact hTri (coe_subset.mpr hTE) hTC
      have hSpokeCap : spokes G H u ≤ 6 := by
        by_cases hu : u ∈ H
        · exact hSpokes u hu
        · have := hLow u hu
          omega
      omega

open Classical in
theorem Context.nine_ordinary_low_degree_of_grade_six_or_seven (c : Context G H)
    (hAlpha : G.indepNum = 9) (hGradeAll : ∀ v ∈ H, bareDegree G v ≤ 8)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {u : Fin 67}
    (hGrade : 6 ≤ bareDegree G u ∧ bareDegree G u ≤ 7) :
    ordinaryContacts G (lows H) u ≤ 5 + 3 * (8 - bareDegree G u) :=
  nine_ordinary_low_degree_of_grade_six_or_seven_of_grade_le_eight c.fourFree c.no14
    hAlpha c.lowGrade hGradeAll hSpokes hGrade

open Classical in
theorem Context.nine_centered_grade_deficit_bound (c : Context G H)
    (hAlpha : G.indepNum = 9) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {I : Finset (Fin 67)} {u : Fin 67} {r : Nat}
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hu : u ∉ I) (hContact : r ≤ bareContacts G I u) :
    52 + (r - 2) + (∑ v ∈ I ∩ H, (8 - bareDegree G v)) ≤ 45 + 3 * (I ∩ H).card := by
  have hFloor := c.nine_floor hAlpha hI hI9
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCharge := single_le_sum (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, hu⟩)
  have hLow : (∑ v ∈ I \ H, bareDegree G v) ≤ 5 * (I \ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := I \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  have hHigh : (∑ v ∈ I ∩ H, bareDegree G v) + (∑ v ∈ I ∩ H, (8 - bareDegree G v)) =
      8 * (I ∩ H).card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ I ∩ H, (8 : Nat) := sum_congr rfl (fun v hv =>
        Nat.add_sub_of_le (hGrade v (mem_inter.mp hv).2))
      _ = _ := by simp [Nat.mul_comm]
  have hCut := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hCut
  have hPart := card_sdiff_add_card_inter I H
  omega


open Classical in
theorem bare_contacts_le_ordinary_contacts (I : Finset (Fin 67)) (u : Fin 67) :
    bareContacts G I u ≤ ordinaryContacts G I u := by
  apply card_le_card
  intro v hv
  exact mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩

open Classical in
theorem Context.nine_high_ordinary_low_contact_lower (c : Context G H)
    (hAlpha : G.indepNum = 9) {I P : Finset (Fin 67)} {u : Fin 67} {q : Nat}
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hu : u ∈ H \ I)
    (hP : P ⊆ I) (hPure : ∀ v ∈ P, ∀ w, G.Adj v w → Bare G v w)
    (hRetained : q ≤ ordinaryContacts G (I \ H) u) :
    15 * (I ∩ H).card + P.card + q ≤
      41 + ∑ v ∈ I ∩ H, ordinaryContacts G (lows H) v := by
  have hLocal := ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)
  have hPrivate := ordinary_private_budget_of_local c.fourFree hLocal hP hPure
  have hLower := ordinary_low_contacts_lower_bound hI hLocal.1 (fun v _ => c.degree v)
    (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2 hRetained hPrivate
  rw [hI9, c.eleven] at hLower
  change 2 * 67 + 15 * (I ∩ H).card + P.card + q ≤
    (∑ v ∈ I ∩ H, ordinaryContacts G (lows H) v) + 17 * 9 + 2 * 11 at hLower
  omega

open Classical in
theorem Context.nine_grade_eight_nonbare_neighbor_width (c : Context G H)
    (hAlpha : G.indepNum = 9) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {u x : Fin 67} (hU8 : bareDegree G u = 8) (hx : G.Adj u x) (hxBare : ¬ Bare G u x) :
    let B := univ.filter (Bare G u)
    let I := insert x B
    G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I ∧ 8 ≤ bareContacts G I u ∧ 5 ≤ (I ∩ H).card := by
  dsimp only
  let B := univ.filter (Bare G u)
  let I := insert x B
  have hB8 : B.card = 8 := hU8
  have hxB : x ∉ B := fun h => hxBare (mem_filter.mp h).2
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hI : G.IsIndepSet I := indep_insert_of_misses (bareNeighbors_independent G univ u)
    (fun v hv hEdge => (mem_filter.mp hv).2.2 ⟨x, hx.symm, hEdge⟩)
  have hI9 : I.card = 9 := by
    change (insert x B).card = 9
    rw [card_insert_of_notMem hxB, hB8]
  have huI : u ∉ I := by simp [I, huB, hx.ne]
  change G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I ∧ 8 ≤ bareContacts G I u ∧ 5 ≤ (I ∩ H).card
  have hRetained : 8 ≤ bareContacts G I u := by
    rw [← hB8]
    exact card_le_card (show B ⊆ I.filter (Bare G u) from
      fun v hv => mem_filter.mpr ⟨mem_insert_of_mem hv, (mem_filter.mp hv).2⟩)
  have hWidth := c.nine_grade_eight_centered_width_cap hAlpha hGrade hI hI9 huI hRetained
  exact ⟨hI, hI9, huI, hRetained, by omega⟩

open Classical in
theorem Context.nine_grade_eight_pure_of_five_spokes (c : Context G H)
    (hAlpha : G.indepNum = 9) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {u : Fin 67} (hU8 : bareDegree G u = 8) (hSpokes : 5 ≤ spokes G H u) :
    ∀ x, G.Adj u x → Bare G u x := by
  intro x hx
  by_contra hNotBare
  have hWidth := (c.nine_grade_eight_nonbare_neighbor_width hAlpha hGrade hU8 hx hNotBare).2.2.2.2
  have hSplit := nine_bare_neighborhood_width (G := G) (H := H) u
  let B := univ.filter (Bare G u)
  have hSub : (insert x B) ∩ H ⊆ insert x (B ∩ H) := by
    intro v hv
    obtain ⟨hv, hvH⟩ := mem_inter.mp hv
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_inter.mpr ⟨hv, hvH⟩)
  have hCap := (card_le_card hSub).trans (card_insert_le x (B ∩ H))
  change 5 ≤ ((insert x B) ∩ H).card at hWidth
  change (B ∩ H).card + spokes G H u = bareDegree G u at hSplit
  omega

open Classical in
theorem Context.nine_grade_eight_high_contacts_of_nonpure (c : Context G H)
    (hAlpha : G.indepNum = 9) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {u : Fin 67} (hU8 : bareDegree G u = 8)
    (hNotPure : ¬ (∀ x, G.Adj u x → Bare G u x)) :
    5 ≤ ordinaryContacts G H u := by
  push Not at hNotPure
  obtain ⟨x, hx, hNotBare⟩ := hNotPure
  have hWidth := (c.nine_grade_eight_nonbare_neighbor_width hAlpha hGrade hU8 hx hNotBare).2.2.2.2
  apply hWidth.trans
  apply card_le_card
  intro v hv
  obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
  refine mem_filter.mpr ⟨hvH, ?_⟩
  rcases mem_insert.mp hvI with rfl | hvB
  · exact hx
  · exact (mem_filter.mp hvB).2.1

open Classical in
theorem Context.nine_grade_eight_no_retained_small_width (c : Context G H)
    (hAlpha : G.indepNum = 9) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hu : u ∈ H \ I)
    (hRetain : 7 ≤ bareContacts G I u) (hRetainLow : 4 ≤ bareContacts G (I \ H) u)
    (hWidth : (I ∩ H).card ≤ 4) : False := by
  let S := I ∩ H
  let O := univ \ I
  have hBudget := c.nine_centered_grade_deficit_bound hAlpha hGrade hI hI9 (mem_sdiff.mp hu).2 hRetain
  change 52 + (7 - 2) + (∑ v ∈ S, (8 - bareDegree G v)) ≤ 45 + 3 * S.card at hBudget
  have hS4 : S.card = 4 := by change S.card ≤ 4 at hWidth; omega
  have hB8 (v : Fin 67) (hv : v ∈ S) : bareDegree G v = 8 := by
    have h := single_le_sum (s := S) (f := fun w => 8 - bareDegree G w)
      (fun _ _ => Nat.zero_le _) hv
    have := hGrade v (mem_inter.mp hv).2
    omega
  have hOrd (v : Fin 67) (hv : v ∈ S) : G.degree v ≤ 10 :=
    independence_nine_grade_eight_degree_le_ten c.fourFree hAlpha (hB8 v hv)
  have hLocal := ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)
  have hLedger := ordinary_private_card_add_degree_sum hI hLocal.1
  rw [hI9] at hLedger
  have hCharge := single_le_sum (s := O) (f := fun v => ordinaryContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, (mem_sdiff.mp hu).2⟩)
  have hOrdCenter := bare_contacts_le_ordinary_contacts (G := G) I u
  have hNotPure (v : Fin 67) (hv : v ∈ S) : ¬ (∀ w, G.Adj v w → Bare G v w) := by
    intro hPure
    have hV8 := (pure_vertex_degree_eq_bare_degree hPure).trans (hB8 v hv)
    have hSlot := ordinary_private_budget_of_local (P := {v}) c.fourFree hLocal
      (singleton_subset_iff.mpr (mem_inter.mp hv).1) (fun w hw => (mem_singleton.mp hw).symm ▸ hPure)
    simp only [card_singleton, hI9] at hSlot
    have hOther := sum_le_sum (s := S.erase v) (fun w hw => hOrd w (mem_of_mem_erase hw))
    simp only [sum_const, smul_eq_mul, card_erase_of_mem hv, hS4] at hOther
    have hHigh := sum_erase_add S (fun w => G.degree w) hv
    have hLow := sum_le_sum (s := I \ H) (fun w _ => c.degree w)
    simp only [sum_const, smul_eq_mul] at hLow
    have hCut := sum_sdiff (f := fun w => G.degree w) (show S ⊆ I from inter_subset_left)
    change (∑ w ∈ I \ (I ∩ H), G.degree w) + (∑ w ∈ S, G.degree w) = _ at hCut
    rw [sdiff_inter_self_left] at hCut
    have hPart : (I \ H).card + S.card = I.card := card_sdiff_add_card_inter I H
    change (ordinaryContacts G I u - 2) ≤
      ∑ v ∈ univ \ I, ((I.filter (G.Adj v)).card - 2) at hCharge
    omega
  have hLowCap (v : Fin 67) (hv : v ∈ S) : ordinaryContacts G (lows H) v ≤ 5 := by
    have hHigh := c.nine_grade_eight_high_contacts_of_nonpure hAlpha hGrade (hB8 v hv) (hNotPure v hv)
    have hSplit := ordinary_degree_high_low_partition G H v
    change ordinaryContacts G (lows H) v + ordinaryContacts G H v = G.degree v at hSplit
    exact show ordinaryContacts G (lows H) v ≤ 5 by have := hOrd v hv; omega
  have hUpper := sum_le_sum (s := S) hLowCap
  simp only [sum_const, smul_eq_mul, hS4] at hUpper
  have hLower := c.nine_high_ordinary_low_contact_lower hAlpha hI hI9 hu (empty_subset _)
    (by simp) (hRetainLow.trans (bare_contacts_le_ordinary_contacts (I \ H) u))
  change 15 * S.card + (∅ : Finset (Fin 67)).card + 4 ≤
    41 + ∑ v ∈ S, ordinaryContacts G (lows H) v at hLower
  omega

end
end Erdos151.Order67.ElevenHighThirteen
