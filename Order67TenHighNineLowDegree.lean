import Order67TenHighNineGrades

/-! Ordinary low degrees and the raw centered cap at independence nine. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem nine_bare_neighborhood_width (u : Fin 67) :
    ((univ.filter (Bare G u)) ∩ H).card + spokes G H u = bareDegree G u := by
  have hPart := card_sdiff_add_card_inter (univ.filter (Bare G u)) H
  have hLow : (univ.filter (Bare G u)) \ H = (lows H).filter (Bare G u) := by
    ext v
    simp [lows]
    tauto
  rw [hLow] at hPart
  exact (Nat.add_comm _ _).trans hPart

open Classical in
/-- Nonbare ordinary neighbors miss the entire bare neighborhood. -/
theorem bare_neighborhood_union_extra_independent {u : Fin 67} {T : Finset (Fin 67)}
    (hExtra : ∀ v ∈ T, G.Adj u v ∧ ¬ Bare G u v) (hT : G.IsIndepSet T) :
    G.IsIndepSet (univ.filter (Bare G u) ∪ T : Finset (Fin 67)) := by
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hMiss (x : Fin 67) (hx : x ∈ T) (y : Fin 67) (hy : y ∈ B) : ¬ G.Adj x y := fun hxy =>
    (mem_filter.mp hy).2.2 ⟨x, (hExtra x hx).1.symm, hxy⟩
  intro x hx y hy hxy hEdge
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact hB hx hy hxy hEdge
  · exact hMiss y hy x hx hEdge.symm
  · exact hMiss x hx y hy hEdge
  · exact hT hx hy hxy hEdge

open Classical in
theorem ordinary_low_contacts_add_bare_degree_le (u : Fin 67) :
    ordinaryContacts G (lows H) u + bareDegree G u ≤ spokes G H u + G.degree u := by
  have hOrd := ordinary_degree_high_low_partition G H u
  have hBare := eight_high_total_bare_degree_eq_low_add_high (G := G) H u
  have hCard : bareContacts G H u ≤ ordinaryContacts G H u := by
    apply card_le_card
    intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩
  change ordinaryContacts G (lows H) u + ordinaryContacts G H u = G.degree u at hOrd
  change bareDegree G u = spokes G H u + bareContacts G H u at hBare
  omega

open Classical in
/-- A retained center pays its excess from the bare sum of a maximum nine. -/
theorem Context.nine_centered_width_cap (c : Context G H)
    (hAlpha : G.indepNum = 9) {I : Finset (Fin 67)} {u : Fin 67} {r : Nat}
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (huI : u ∉ I)
    (hContact : r ≤ bareContacts G I u) : 52 + (r - 2) ≤ 45 + 3 * (I ∩ H).card := by
  have hFloor := c.nine_floor hAlpha I hI hI9
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := I) (r := 8)
    (fun v _ => c.nine_bare_grade_le_eight hAlpha v)
  have hPart := card_sdiff_add_card_inter I H
  have hCharge := single_le_sum (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  omega

open Classical in
private theorem Context.nine_extra_low_extension_cap (c : Context G H)
    (hAlpha : G.indepNum = 9) {u : Fin 67} {T : Finset (Fin 67)}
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
  have hBound := c.nine_centered_width_cap hAlpha hI hI9 huI hContact
  rw [hHigh] at hBound
  omega

open Classical in
/-- A grade-six or grade-seven high has ordinary low degree at most eleven
or eight, respectively. -/
theorem Context.nine_ordinary_low_degree_of_grade_six_or_seven (c : Context G H)
    (hAlpha : G.indepNum = 9) {u : Fin 67} (hGrade : 6 ≤ bareDegree G u ∧ bareDegree G u ≤ 7) :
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
    exact c.fourFree _ (hTC.insert (a := u) fun v hv => (hE v (hTE hv)).1)
  have hGradeCases : bareDegree G u = 6 ∨ bareDegree G u = 7 := by omega
  rcases hGradeCases with h6 | h7
  · by_cases hSmall : spokes G H u ≤ 2
    · have hSum := ordinary_low_contacts_add_bare_degree_le (G := G) (H := H) u
      have := c.degree u
      omega
    · have hNoTriple (T : Finset (Fin 67)) (hTE : T ⊆ E) (hT : G.IsIndepSet T) : T.card ≤ 2 := by
        by_contra! hBig
        obtain ⟨R, hRT, hR3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
        have hRE := hRT.trans hTE
        have hBound := c.nine_extra_low_extension_cap hAlpha (fun v hv => hE v (hRE hv))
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
        have hBound := c.nine_extra_low_extension_cap hAlpha (fun v hv => hE v (hTE hv))
          (hTE.trans hEL) hT (by omega)
        omega
      have hE2 : E.card ≤ 2 := by
        by_contra! hBig
        obtain ⟨T, hTE, hT3⟩ := exists_subset_card_eq (show 3 ≤ E.card by omega)
        have hTC : G.IsNClique 3 T := ⟨hClique.subset (coe_subset.mpr hTE), hT3⟩
        exact hTri (coe_subset.mpr hTE) hTC
      have hSpokeCap : spokes G H u ≤ 6 := by
        by_cases hu : u ∈ H
        · exact c.nine_spokes_le_six hAlpha u hu
        · have := c.lowGrade u hu
          omega
      omega

end
end Erdos151.Order67.TenHighThirteen
