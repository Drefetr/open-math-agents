import Order67TwelveHighSevenNineProfile

/-! Counting exclusive bare lows after the grade-eleven four-spoke profile is excluded. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective bare_grade_spoke_split bare_chain_retained_spoke_count
  retained_center_contact)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem Context.seven_nine_eleven_terminal (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hTop : ∀ v ∈ H, bareDegree G v ≤ 11)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 9)
    (hTen : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 5)
    (hEleven : ∀ v ∈ H, bareDegree G v = 11 → spokes G H v ≤ 3)
    (hAlpha : G.indepNum ≤ 12)
    (hNoTwelve : ∀ (I : Finset (Fin 67)), G.IsIndepSet I → I.card = 12 → ∀ u ∈ H \ I,
      1 ≤ bareContacts G (I \ H) u → False)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 9) (hs : spokes G H u = 7) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ OrdinaryLocal G I ∧ EnlargementChain (bareRow G u) I 2 := by
  let B := bareRow G u
  have hB9 : B.card = 9 := hb
  have hB : G.IsIndepSet B := bare_row_independent u
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hB
  have hBounds := enlargement_chain_bounds hChain
  have hTopI := hI.card_le_indepNum.trans hAlpha
  have hm : m ≤ 3 := by omega
  have hBHigh := (bare_row_cut (G := G) (H := H) u).1
  change (B ∩ H).card + spokes G H u = bareDegree G u at hBHigh
  have hWidth := enlargement_chain_high_count (H := H) hChain
  obtain ⟨huI, hKeep⟩ := bare_chain_retained_spoke_count (H := H) hI hChain (by omega)
  have hCases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hCases with h | h | h | h
  · have hI9 : I.card = 9 := by omega
    have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.many.fourFree c.many.no14 hI hLocal hI9
    have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
    have hTotal := (retained_center_contact hOld hI hChain (show m < B.card by omega)).2
    have hCenter := centered_raw_bound hI huI
    have hCap := independent_bare_sum_high_low_cap (I := I) c.many.lowGrade
      (fun v hv => hTop v (mem_inter.mp hv).2)
    have hPart := card_sdiff_add_card_inter I H
    omega
  · subst m
    obtain ⟨_, _, hOne, _, hProfile, _⟩ := c.nine_seven_local_ten_profile hSpokes hTop hTen
      (fun v hv hb => (hEleven v hv hb).trans (by decide)) hu hb hs hI hLocal hChain
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < ((I ∩ H).filter fun v => bareDegree G v = 11).card by omega)
    obtain ⟨hvS, hv11⟩ := mem_filter.mp hv
    have hV := hProfile v hvS
    rcases hV with hV | hV | hV
    · have := hEleven v (mem_inter.mp hvS).2 hv11
      omega
    · omega
    · omega
  · subst m
    exact ⟨I, hI, hLocal, hChain⟩
  · exact (hNoTwelve I hI (by omega) u (mem_sdiff.mpr ⟨hu, huI⟩) (by omega)).elim

open Classical in
private theorem Context.seven_nine_has_only_seven_nine_bare_high_neighbors (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hTop : ∀ v ∈ H, bareDegree G v ≤ 11)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 9)
    (hTen : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 5)
    (hEleven : ∀ v ∈ H, bareDegree G v = 11 → spokes G H v ≤ 3)
    (hAlpha : G.indepNum ≤ 12)
    (hNoTwelve : ∀ (I : Finset (Fin 67)), G.IsIndepSet I → I.card = 12 → ∀ u ∈ H \ I,
      1 ≤ bareContacts G (I \ H) u → False)
    {u v : Fin 67} (hu : u ∈ H) (hv : v ∈ H) (hb : bareDegree G u = 9) (hs : spokes G H u = 7)
    (hBare : Bare G u v) : bareDegree G v = 9 ∧ spokes G H v = 7 := by
  obtain ⟨I, hI, hLocal, hChain⟩ :=
    c.seven_nine_eleven_terminal hSpokes hTop hSeven hTen hEleven hAlpha hNoTwelve hu hb hs
  obtain ⟨hKeep, _, hGrade, _⟩ := c.nine_seven_local_eleven_profile hSpokes hSeven hu hb hs hI hLocal hChain
  have hvB : v ∈ bareRow G u := mem_filter.mpr ⟨mem_univ _, hBare⟩
  exact hGrade v (mem_inter.mpr ⟨hKeep (mem_inter.mpr ⟨hvB, hv⟩), hv⟩)

open Classical in
private theorem Context.seven_nine_terminal_crossings (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 9)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 9) (hs : spokes G H u = 7)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hChain : EnlargementChain (bareRow G u) I 2) :
    (∀ w ∈ H \ I, bareContacts G (I ∩ H) w = 2) ∧
      ∀ w ∈ H \ I, w ≠ u → bareContacts G I w ≤ 2 := by
  let S := I ∩ H
  let W := H \ I
  obtain ⟨_, hS6, hGrade, hE⟩ := c.nine_seven_local_eleven_profile hSpokes hSeven hu hb hs hI hLocal hChain
  have hB9 : (bareRow G u).card = 9 := hb
  have hOld (v : Fin 67) (hv : v ∈ bareRow G u) : Bare G u v := (mem_filter.mp hv).2
  obtain ⟨huI, hRetained⟩ := retained_center_contact hOld hI hChain (by omega)
  change (bareRow G u).card - 2 ≤ bareContacts G I u at hRetained
  have hNoOther (w : Fin 67) (hw : w ∈ W) (hwNe : w ≠ u) : bareContacts G I w ≤ 2 := by
    have hBoth := add_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
      (mem_sdiff.mpr ⟨mem_univ w, (mem_sdiff.mp hw).2⟩) hwNe.symm
    omega
  have hTwo (v : Fin 67) (hv : v ∈ S) : bareContacts G W v = 2 := by
    have hSplit := bare_grade_spoke_split (G := G) (H := H) v
    have hRow : H.filter (Bare G v) = W.filter (Bare G v) := by
      ext w
      simp only [W, mem_filter, mem_sdiff]
      constructor
      · intro ⟨hwH, hw⟩
        exact ⟨⟨hwH, fun hwI => hI (mem_inter.mp hv).1 hwI hw.1.ne hw.1⟩, hw⟩
      · exact fun h => ⟨h.1.1, h.2⟩
    have hContacts : bareContacts G H v = bareContacts G W v := congrArg card hRow
    obtain ⟨hB, hC⟩ := hGrade v hv
    omega
  have hCross : (∑ w ∈ W, bareContacts G S w) = 12 := by
    rw [← sum_bareContacts_comm]
    calc
      _ = ∑ _v ∈ S, (2 : Nat) := sum_congr rfl hTwo
      _ = _ := by simp [show S.card = 6 from hS6]
  have hW6 : W.card = 6 := by
    have hPart := card_sdiff_add_card_inter H I
    rw [inter_comm H I, c.twelve, hS6] at hPart
    change (H \ I).card = 6
    omega
  have hBound (w : Fin 67) (hw : w ∈ W) : bareContacts G S w ≤ 2 := by
    by_cases hwEq : w = u
    · subst w
      have hCut := bare_grade_spoke_split (G := G) (H := H) u
      have hMono : bareContacts G S u ≤ bareContacts G H u :=
        card_le_card (filter_subset_filter _ inter_subset_right)
      omega
    · exact (card_le_card (filter_subset_filter _ inter_subset_left)).trans (hNoOther w hw hwEq)
  have hSumEq : (∑ w ∈ W, bareContacts G S w) = ∑ _w ∈ W, (2 : Nat) := by
    rw [hCross, sum_const, smul_eq_mul, hW6]
  exact ⟨(sum_eq_sum_iff_of_le hBound).mp hSumEq, hNoOther⟩

open Classical in
theorem Context.seven_spoke_grade_le_eight_after_eleven_four (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hTop : ∀ v ∈ H, bareDegree G v ≤ 11)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 9)
    (hTen : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 5)
    (hEleven : ∀ v ∈ H, bareDegree G v = 11 → spokes G H v ≤ 3)
    (hAlpha : G.indepNum ≤ 12)
    (hNoTwelve : ∀ (I : Finset (Fin 67)), G.IsIndepSet I → I.card = 12 → ∀ u ∈ H \ I,
      1 ≤ bareContacts G (I \ H) u → False)
    {u : Fin 67} (hu : u ∈ H) (hs : spokes G H u = 7) : bareDegree G u ≤ 8 := by
  by_contra! hMore
  have hb : bareDegree G u = 9 := by have := hSeven u hu hs; omega
  obtain ⟨I, hI, hLocal, hChain⟩ :=
    c.seven_nine_eleven_terminal hSpokes hTop hSeven hTen hEleven hAlpha hNoTwelve hu hb hs
  obtain ⟨_, _, hGrades, _⟩ := c.nine_seven_local_eleven_profile hSpokes hSeven hu hb hs hI hLocal hChain
  obtain ⟨hCross, _⟩ := c.seven_nine_terminal_crossings hSpokes hSeven hu hb hs hI hLocal hChain
  have hAll (v : Fin 67) (hv : v ∈ H) : bareDegree G v = 9 ∧ spokes G H v = 7 := by
    by_cases hvI : v ∈ I
    · exact hGrades v (mem_inter.mpr ⟨hvI, hv⟩)
    · have hV := hCross v (mem_sdiff.mpr ⟨hv, hvI⟩)
      obtain ⟨w, hw⟩ :=
        card_pos.mp (show 0 < ((I ∩ H).filter (Bare G v)).card from (show 0 < bareContacts G (I ∩ H) v by omega))
      obtain ⟨hwS, hvw⟩ := mem_filter.mp hw
      obtain ⟨hB, hC⟩ := hGrades w hwS
      exact c.seven_nine_has_only_seven_nine_bare_high_neighbors hSpokes hTop hSeven hTen hEleven hAlpha
        hNoTwelve (mem_inter.mp hwS).2 hv hB hC
        ⟨hvw.1.symm, fun ⟨x, hxw, hxv⟩ => hvw.2 ⟨x, hxv, hxw⟩⟩
  let E (v : Fin 67) := (lows H).filter fun x => Bare G v x ∧
    ∀ w ∈ H, w ≠ v → ¬ Bare G w x
  have hE (v : Fin 67) (hv : v ∈ H) : 5 ≤ (E v).card := by
    obtain ⟨hB, hC⟩ := hAll v hv
    obtain ⟨J, hJ, hLocalJ, hChainJ⟩ :=
      c.seven_nine_eleven_terminal hSpokes hTop hSeven hTen hEleven hAlpha hNoTwelve hv hB hC
    obtain ⟨hCrossJ, hNoOther⟩ := c.seven_nine_terminal_crossings hSpokes hSeven hv hB hC hJ hLocalJ hChainJ
    obtain ⟨_, hKeep⟩ := bare_chain_retained_spoke_count (H := H) hJ hChainJ (by omega)
    have hSub : (J \ H).filter (Bare G v) ⊆ E v := by
      intro x hx
      obtain ⟨hxJH, hvx⟩ := mem_filter.mp hx
      obtain ⟨hxJ, hxH⟩ := mem_sdiff.mp hxJH
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxH⟩, hvx, ?_⟩
      intro w hw hNe hBare
      by_cases hwJ : w ∈ J
      · exact hJ hwJ hxJ hBare.1.ne hBare.1
      · have hwW : w ∈ H \ J := mem_sdiff.mpr ⟨hw, hwJ⟩
        have hTwo := hCrossJ w hwW
        have hTooMany := hNoOther w hwW hNe
        have hPositive : 0 < bareContacts G (J \ H) w :=
          card_pos.mpr ⟨x, mem_filter.mpr ⟨hxJH, hBare⟩⟩
        have hSplit := bareContacts_partition (G := G) (I := J) (H := H) w
        omega
    have hCard : bareContacts G (J \ H) v ≤ (E v).card := card_le_card hSub
    omega
  have hDisjoint : ∀ v ∈ H, ∀ w ∈ H, v ≠ w → Disjoint (E v) (E w) := by
    intro v hv w hw hNe
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (mem_filter.mp hx).2.2 w hw hNe.symm (mem_filter.mp hy).2.1
  have hCover : H.biUnion E ⊆ lows H := by
    intro x hx
    obtain ⟨v, _, hxV⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hxV).1
  have hCount := card_le_card hCover
  rw [card_biUnion hDisjoint] at hCount
  have hTotal := sum_le_sum hE
  rw [sum_const, smul_eq_mul, c.twelve] at hTotal
  have hLow : (lows H).card = 55 := by simp [lows, card_sdiff, c.twelve]
  omega

#print axioms Context.seven_spoke_grade_le_eight_after_eleven_four

end Erdos151.Order67.TwelveHighUpper
