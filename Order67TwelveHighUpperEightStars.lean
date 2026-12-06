import Order67TwelveHighUpperIsolatedClose

/-! Eight eight-spoke highs either isolate or form the leaf set of four bare stars. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective)
open AtMostFiveHigh (ordinaryContacts)
open ManyHigh (markedShortage)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem reverse_bare {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨v, hvy, hvx⟩ => h.2 ⟨v, hvx, hvy⟩⟩

open Classical in
private theorem omitted_card_ge_matching_card {I T : Finset (Fin 67)}
    (hI : G.IsIndepSet I) (f : Fin 67 → Fin 67) (hT : T ⊆ H)
    (hTarget : ∀ x ∈ T, f x ∈ H \ T) (hOne : Set.InjOn f T)
    (hEdge : ∀ x ∈ T, G.Adj x (f x)) : T.card ≤ (H \ I).card := by
  let g (x : Fin 67) := if x ∈ I then f x else x
  apply card_le_card_of_injOn g
  · intro x hx
    by_cases hxI : x ∈ I
    · rw [show g x = f x from if_pos hxI]
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp (hTarget x hx)).1,
        fun hfI => hI hxI hfI (hEdge x hx).ne (hEdge x hx)⟩
    · rw [show g x = x from if_neg hxI]
      exact mem_sdiff.mpr ⟨hT hx, hxI⟩
  · intro x hx y hy he
    by_cases hxI : x ∈ I <;> by_cases hyI : y ∈ I
    · exact hOne hx hy (by simpa [g, hxI, hyI] using he)
    · have hxy : f x = y := by simpa [g, hxI, hyI] using he
      exact ((mem_sdiff.mp (hTarget x hx)).2 (hxy.symm ▸ hy)).elim
    · have hxy : x = f y := by simpa [g, hxI, hyI] using he
      exact ((mem_sdiff.mp (hTarget y hy)).2 (hxy ▸ hx)).elim
    · simpa [g, hxI, hyI] using he

open Classical in
theorem Context.eight_contacts_le_two_of_eight (c : Context G H)
    (hEight : (eightSpokeHighs G H).card = 8) {v : Fin 67} (hv : v ∈ H) :
    ordinaryContacts G (eightSpokeHighs G H) v ≤ 2 := by
  let A := eightSpokeHighs G H
  change A.card = 8 at hEight
  by_cases hVis : 0 < ordinaryContacts G A v
  · obtain ⟨u, huAdj⟩ := card_pos.mp hVis
    obtain ⟨huA, hvu⟩ := mem_filter.mp huAdj
    have hSix : 6 ≤ A.card := by omega
    obtain ⟨I, hI⟩ := c.retained_twelve_from_high_edge hSix huA hv hvu.symm
    have hRaw := (c.retained_twelve_refined_counts huA hI).1
    change A.card + spokeDeficitSeven G H I + bareRemainingExcess G H I u + 4 ≤
      2 * (I ∩ A).card at hRaw
    have hAI := card_sdiff_add_card_inter A I
    rw [inter_comm A I] at hAI
    have hSub : A.filter (G.Adj v) ⊆ A \ I := fun w hw =>
      mem_sdiff.mpr ⟨(mem_filter.mp hw).1,
        fun hwI => hI.independent hI.includes hwI (mem_filter.mp hw).2.ne (mem_filter.mp hw).2⟩
    have hBound := card_le_card hSub
    change ordinaryContacts G A v ≤ (A \ I).card at hBound
    change ordinaryContacts G A v ≤ 2
    omega
  · change ordinaryContacts G A v ≤ 2
    omega

open Classical in
theorem Context.eight_eights_isolated_of_no_cross_edge (c : Context G H)
    (hEight : (eightSpokeHighs G H).card = 8)
    (hNoCross : ∀ u ∈ eightSpokeHighs G H, ∀ v ∈ H \ eightSpokeHighs G H, ¬ G.Adj u v) :
    EightSpokesIsolated G H := by
  let A := eightSpokeHighs G H
  change A.card = 8 at hEight
  have hSix : 6 ≤ A.card := by omega
  intro u hu v hv huv
  obtain ⟨I, hI⟩ := c.retained_twelve_from_high_edge hSix hu hv huv
  let K := I ∩ A
  let O := H \ A
  let W := (H \ I).erase u
  have hMin := (c.retained_twelve_refined_counts hu hI).1
  change A.card + spokeDeficitSeven G H I + bareRemainingExcess G H I u + 4 ≤ 2 * K.card at hMin
  have hMax := card_le_card (show K ⊆ I ∩ H from inter_subset_inter Subset.rfl eight_spoke_highs_subset)
  have hWidth := hI.width
  have hShort := (c.retained_twelve_refined_counts hu hI).2
  change _ ≤ K.card at hShort
  have hOther : (I ∩ O).card ≤ 1 := by
    have hQ := hI.retain
    have huI := omitted_of_positive_low_contacts hI.independent (by omega : 0 < bareContacts G (I \ H) u)
    have hPart := (isolated_cut_counts hu huI).1
    change K.card + (I ∩ O).card = _ at hPart
    omega
  have hO4 : O.card = 4 := by
    change (H \ A).card = 4
    rw [card_sdiff_of_subset eight_spoke_highs_subset, c.twelve, hEight]
  have hOCount := card_sdiff_add_card_inter O I
  rw [inter_comm O I] at hOCount
  have hSub : O \ I ⊆ W := fun w hw => by
    obtain ⟨hwO, hwI⟩ := mem_sdiff.mp hw
    obtain ⟨hwH, hwA⟩ := mem_sdiff.mp hwO
    exact mem_erase.mpr ⟨fun h => hwA (h.symm ▸ hu), mem_sdiff.mpr ⟨hwH, hwI⟩⟩
  have hEach (w : Fin 67) (hw : w ∈ O \ I) : 1 ≤ 2 - bareContacts G (I ∩ H) w := by
    have hOnly : (I ∩ H).filter (Bare G w) ⊆ I ∩ O := by
      intro x hx
      obtain ⟨hxS, hwx⟩ := mem_filter.mp hx
      exact mem_inter.mpr ⟨(mem_inter.mp hxS).1, mem_sdiff.mpr ⟨(mem_inter.mp hxS).2,
        fun hxA => hNoCross x hxA w (mem_sdiff.mp hw).1 hwx.1.symm⟩⟩
    have hCap : bareContacts G (I ∩ H) w ≤ (I ∩ O).card := card_le_card hOnly
    omega
  have hSum := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, mul_one] at hSum
  have hMany := sum_le_sum_of_subset_of_nonneg hSub
    (f := fun w => 2 - bareContacts G (I ∩ H) w) (fun _ _ _ => Nat.zero_le _)
  change _ ≤ markedShortage G H I u at hMany
  omega

open Classical in
private theorem Context.eight_spoke_neighbor_labels_unique (c : Context G H) {x v w : Fin 67}
    (hx : x ∈ eightSpokeHighs G H) (hv : v ∈ H) (hw : w ∈ H)
    (hxv : Bare G x v) (hxw : Bare G x w) : v = w := by
  have hCap : (H.filter (Bare G x)).card ≤ 1 := c.eight_spoke_high_bare_contacts_le_one hx
  exact card_le_one.mp hCap v (mem_filter.mpr ⟨hv, hxv⟩) w (mem_filter.mpr ⟨hw, hxw⟩)

open Classical in
private theorem Context.no_five_pair_matching (c : Context G H) (hAlpha : G.indepNum = 13)
    (hSix : 6 ≤ (eightSpokeHighs G H).card) {T : Finset (Fin 67)} (hT5 : T.card = 5)
    (f : Fin 67 → Fin 67) (hT : T ⊆ H) (hTarget : ∀ x ∈ T, f x ∈ H \ T)
    (hInj : Set.InjOn f T) (hEdge : ∀ x ∈ T, G.Adj x (f x)) : False := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hI13 := hI.card_eq.trans hAlpha
  have hWidth := c.thirteen_width_eight_of_six_eights hSix hI.isIndepSet hI13
  have hCount := card_sdiff_add_card_inter H I
  rw [inter_comm H I, c.twelve] at hCount
  have hMatching := omitted_card_ge_matching_card hI.isIndepSet f hT hTarget hInj hEdge
  omega

open Classical in
private theorem exclusive_lows_of_shortage_one
    {I : Finset (Fin 67)} {u v : Fin 67} (hI : RetainedTwelve G H u v I)
    (hShort : markedShortage G H I u ≤ 1) (hExcess : bareRemainingExcess G H I u = 0) :
    4 ≤ (exclusiveLows G H u).card := by
  let R := bareRetainedLows G H I u
  let B := R \ exclusiveLows G H u
  have hR5 : R.card = 5 := hI.retain
  have hTotal := sum_bareContacts_retained_le_shortage_add_remaining_excess (M := H)
    (m := u) hI.independent (Subset.rfl : H ⊆ H)
  change (∑ w ∈ H.erase u, bareContacts G R w) ≤ markedShortage G H I u + _ at hTotal
  rw [sum_bareContacts_comm (H.erase u) R] at hTotal
  have hBad (x : Fin 67) (hx : x ∈ B) : 1 ≤ bareContacts G (H.erase u) x := by
    obtain ⟨hxR, hxE⟩ := mem_sdiff.mp hx
    obtain ⟨hxLow, hux⟩ := mem_filter.mp hxR
    by_contra! hNone
    have hOnly (w : Fin 67) (hwH : w ∈ H) (hwx : Bare G w x) : w = u := by
      by_contra hne
      have hPos : 0 < bareContacts G (H.erase u) x :=
        card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hwH⟩, reverse_bare hwx⟩⟩
      omega
    exact hxE (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hxLow).2⟩, hux, hOnly⟩)
  have hBCount := sum_le_sum hBad
  rw [sum_const, smul_eq_mul, mul_one] at hBCount
  have hSub : B ⊆ R := sdiff_subset
  have hInc := sum_le_sum_of_subset_of_nonneg hSub (f := bareContacts G (H.erase u))
    (fun _ _ _ => Nat.zero_le _)
  have hPart := card_sdiff_add_card_inter R (exclusiveLows G H u)
  change B.card + _ = R.card at hPart
  have hCapacity := card_le_card (inter_subset_right : R ∩ exclusiveLows G H u ⊆ exclusiveLows G H u)
  omega

open Classical in
theorem Context.eight_cross_edge_stars_at_u (c : Context G H) (hAlpha : G.indepNum = 13)
    (hEight : (eightSpokeHighs G H).card = 8) {u v : Fin 67}
    (hu : u ∈ eightSpokeHighs G H) (hv : v ∈ H \ eightSpokeHighs G H) (huv : G.Adj u v) :
    (∀ w ∈ H \ eightSpokeHighs G H, ((eightSpokeHighs G H).filter (Bare G w)).card = 2) ∧
      4 ≤ (exclusiveLows G H u).card := by
  let A := eightSpokeHighs G H
  let O := H \ A
  change A.card = 8 at hEight
  have hSix : 6 ≤ A.card := by omega
  obtain ⟨hvH, hvA⟩ := mem_sdiff.mp hv
  have huH := eight_spoke_highs_subset hu
  obtain ⟨I, hI⟩ := c.retained_twelve_from_high_edge hSix hu hvH huv
  let K := I ∩ A
  let S := I ∩ H
  let W := (H \ I).erase u
  have hRetain := hI.retain
  have huI := omitted_of_positive_low_contacts hI.independent (by omega : 0 < bareContacts G (I \ H) u)
  have hKMin := (c.retained_twelve_refined_counts hu hI).1
  change A.card + spokeDeficitSeven G H I + bareRemainingExcess G H I u + 4 ≤ 2 * K.card at hKMin
  have hIns : insert v K ⊆ S :=
    insert_subset (mem_inter.mpr ⟨hI.includes, hvH⟩) (inter_subset_inter Subset.rfl eight_spoke_highs_subset)
  have hvK : v ∉ K := fun h => hvA (mem_inter.mp h).2
  have hKMax := card_le_card hIns
  rw [card_insert_of_notMem hvK] at hKMax
  have hS7 : S.card = 7 := hI.width
  have hK6 : K.card = 6 := by omega
  have hS : S = insert v K := (eq_of_subset_of_card_le hIns (by rw [card_insert_of_notMem hvK]; omega)).symm
  have hD0 : spokeDeficitSeven G H I = 0 := by omega
  have hRem : bareRemainingExcess G H I u = 0 := by omega
  have hShort := (c.retained_twelve_refined_counts hu hI).2
  change _ ≤ K.card at hShort
  have hW4 : W.card = 4 := by
    have hCut := card_sdiff_add_card_inter H I
    rw [inter_comm H I, c.twelve, hI.width] at hCut
    change ((H \ I).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huI⟩)]
    omega
  have hWA : W ∩ A = (A \ I).erase u := by
    ext w
    simp only [W, mem_inter, mem_sdiff, mem_erase]
    exact ⟨fun ⟨⟨hw, _, hwI⟩, hwA⟩ => ⟨hw, hwA, hwI⟩,
      fun ⟨hw, hwA, hwI⟩ => ⟨⟨hw, eight_spoke_highs_subset hwA, hwI⟩, hwA⟩⟩
  have hY1 : (W ∩ A).card = 1 := by
    have hCut := card_sdiff_add_card_inter A I
    rw [inter_comm A I, hEight] at hCut
    change (A \ I).card + K.card = 8 at hCut
    have huAI : u ∈ A \ I := mem_sdiff.mpr ⟨hu, huI⟩
    rw [hWA, card_erase_of_mem huAI]
    omega
  obtain ⟨y, hY⟩ := card_eq_one.mp hY1
  have hyWA : y ∈ W ∩ A := by rw [hY]; exact mem_singleton_self _
  obtain ⟨hyW, hyA⟩ := mem_inter.mp hyWA
  have hyH := eight_spoke_highs_subset hyA
  have hyu : y ≠ u := ne_of_mem_erase hyW
  have hYCap : bareContacts G S y ≤ 1 :=
    (card_le_card (filter_subset_filter _ inter_subset_right)).trans (c.eight_spoke_high_bare_contacts_le_one hyA)
  have hYShort := single_le_sum (s := W) (f := fun w => 2 - bareContacts G S w)
    (fun _ _ => Nat.zero_le _) hyW
  change _ ≤ markedShortage G H I u at hYShort
  have hF1 : markedShortage G H I u = 1 := by omega
  have hYOne : 1 ≤ bareContacts G S y := by omega
  have hOtherTwo (w : Fin 67) (hw : w ∈ W) (hne : w ≠ y) : 2 ≤ bareContacts G S w := by
    have hTwo := add_le_sum (s := W) (f := fun x => 2 - bareContacts G S x)
      (fun _ _ => Nat.zero_le _) hw hyW hne
    change _ ≤ markedShortage G H I u at hTwo
    omega
  have hOtherLeaf (w : Fin 67) (hw : w ∈ W) (hne : w ≠ y) : ∃ x ∈ K, Bare G x w := by
    by_contra hNo
    have hOnly : S.filter (Bare G w) ⊆ {v} := by
      intro x hx
      obtain ⟨hxS, hwx⟩ := mem_filter.mp hx
      rw [hS] at hxS
      rcases mem_insert.mp hxS with rfl | hxK
      · exact mem_singleton_self _
      · exact (hNo ⟨x, hxK, reverse_bare hwx⟩).elim
    have hCap := card_le_card hOnly
    rw [card_singleton] at hCap
    change bareContacts G S w ≤ 1 at hCap
    have := hOtherTwo w hw hne
    omega
  have hYNoLeaf : ∀ x ∈ K, ¬ Bare G x y := by
    intro x hx hxy
    have hAll (w : Fin 67) (hw : w ∈ W) : ∃ z ∈ K, Bare G z w := by
      by_cases hwy : w = y
      · subst w
        exact ⟨x, hx, hxy⟩
      · exact hOtherLeaf w hw hwy
    let g (w : Fin 67) := if hw : w ∈ W then Classical.choose (hAll w hw) else u
    have hg (w : Fin 67) (hw : w ∈ W) : g w ∈ K ∧ Bare G (g w) w := by
      simpa only [g, dif_pos hw] using Classical.choose_spec (hAll w hw)
    let T := insert v W
    let f (w : Fin 67) := if w = v then u else g w
    have hvW : v ∉ W := fun h => (mem_sdiff.mp (mem_of_mem_erase h)).2 hI.includes
    have hT5 : T.card = 5 := by
      change (insert v W).card = 5
      rw [card_insert_of_notMem hvW, hW4]
    have hTH : T ⊆ H := insert_subset hvH ((erase_subset _ _).trans sdiff_subset)
    have hTarget (w : Fin 67) (hw : w ∈ T) : f w ∈ H \ T := by
      rcases mem_insert.mp hw with hwv | hwW
      · rw [show f w = u from if_pos hwv]
        exact mem_sdiff.mpr ⟨huH, fun h => (mem_insert.mp h).elim huv.ne
          (fun huW => (ne_of_mem_erase huW) rfl)⟩
      · have hwv : w ≠ v := fun h => hvW (h ▸ hwW)
        rw [show f w = g w from if_neg hwv]
        have hgI := (mem_inter.mp (hg w hwW).1).1
        have hgA := (mem_inter.mp (hg w hwW).1).2
        exact mem_sdiff.mpr ⟨eight_spoke_highs_subset hgA, fun h =>
          (mem_insert.mp h).elim (fun he => hvA (he ▸ hgA))
            (fun hgW => (mem_sdiff.mp (mem_of_mem_erase hgW)).2 hgI)⟩
    have hInj : Set.InjOn f T := by
      intro w hw z hz he
      rcases mem_insert.mp hw with hwv | hwW <;> rcases mem_insert.mp hz with hzv | hzW
      · exact hwv.trans hzv.symm
      · have hne : z ≠ v := fun h => hvW (h ▸ hzW)
        have heq : u = g z := by simpa only [f, if_pos hwv, if_neg hne] using he
        exact (huI (heq.symm ▸ (mem_inter.mp (hg z hzW).1).1)).elim
      · have hne : w ≠ v := fun h => hvW (h ▸ hwW)
        have heq : g w = u := by simpa only [f, if_neg hne, if_pos hzv] using he
        exact (huI (heq ▸ (mem_inter.mp (hg w hwW).1).1)).elim
      · have hwv : w ≠ v := fun h => hvW (h ▸ hwW)
        have hzv : z ≠ v := fun h => hvW (h ▸ hzW)
        have heq : g w = g z := by simpa [f, hwv, hzv] using he
        exact c.eight_spoke_neighbor_labels_unique (mem_inter.mp (hg w hwW).1).2
          (hTH (mem_insert_of_mem hwW)) (hTH (mem_insert_of_mem hzW)) (hg w hwW).2
          (heq.symm ▸ (hg z hzW).2)
    have hEdge (w : Fin 67) (hw : w ∈ T) : G.Adj w (f w) := by
      rcases mem_insert.mp hw with rfl | hwW
      · simpa [f] using huv.symm
      · have hne : w ≠ v := fun h => hvW (h ▸ hwW)
        simpa [f, hne] using (hg w hwW).2.1.symm
    exact c.no_five_pair_matching hAlpha hSix hT5 f hTH hTarget hInj hEdge
  have hvy : Bare G v y := by
    have hPos : 0 < bareContacts G S y := by omega
    obtain ⟨x, hx⟩ := card_pos.mp hPos
    obtain ⟨hxS, hyx⟩ := mem_filter.mp hx
    rw [hS] at hxS
    rcases mem_insert.mp hxS with rfl | hxK
    · exact reverse_bare hyx
    · exact (hYNoLeaf x hxK (reverse_bare hyx)).elim
  have hv7 : spokes G H v = 7 := by
    have hOne : 7 - spokes G H v ≤ spokeDeficitSeven G H I :=
      single_le_sum (s := S) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _)
        (mem_inter.mpr ⟨hI.includes, hvH⟩)
    have hSpoke := c.many.spokesCap v hvH
    have hne : spokes G H v ≠ 8 := fun h => hvA (mem_filter.mpr ⟨hvH, h⟩)
    omega
  have hOnlyLeafTwo (w : Fin 67) (hw : w ∈ W) (hne : w ≠ y) (hwv : ¬ Bare G w v) :
      2 ≤ (K.filter (Bare G w)).card := by
    have hEq : S.filter (Bare G w) = K.filter (Bare G w) := by
      rw [hS]
      ext z
      simp only [mem_filter, mem_insert]
      exact ⟨fun ⟨hz, hwz⟩ => ⟨hz.resolve_left (fun h => hwv (h ▸ hwz)), hwz⟩,
        fun ⟨hzK, hwz⟩ => ⟨Or.inr hzK, hwz⟩⟩
    have hTwo := hOtherTwo w hw hne
    change 2 ≤ (S.filter (Bare G w)).card at hTwo
    rwa [hEq] at hTwo
  have huvBare : Bare G u v := by
    refine ⟨huv, ?_⟩
    rintro ⟨w, hwu, hwv⟩
    have hwH : w ∈ H := by
      by_contra hwL
      have huw := c.eight_spoke_low_neighbors_bare hSix huH (mem_filter.mp hu).2
        (mem_sdiff.mpr ⟨mem_univ w, hwL⟩) hwu.symm
      exact huw.2 ⟨v, huv.symm, hwv.symm⟩
    have hwI : w ∉ I := fun h => hI.independent h hI.includes hwv.ne hwv
    have hwW : w ∈ W := mem_erase.mpr ⟨hwu.ne, mem_sdiff.mpr ⟨hwH, hwI⟩⟩
    have hne : w ≠ y := fun h => hvy.2 ⟨u, huv, h ▸ hwu.symm⟩
    have hwNotBare : ¬ Bare G w v := fun h => h.2 ⟨u, hwu.symm, huv⟩
    have hTwo := hOnlyLeafTwo w hwW hne hwNotBare
    have hSub : insert u (K.filter (Bare G w)) ⊆ A.filter (G.Adj w) :=
      insert_subset (mem_filter.mpr ⟨hu, hwu⟩) (fun x hx =>
        mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).2, (mem_filter.mp hx).2.1⟩)
    have huK : u ∉ K.filter (Bare G w) := fun h => huI (mem_inter.mp (mem_filter.mp h).1).1
    have hCap := card_le_card hSub
    rw [card_insert_of_notMem huK] at hCap
    change (K.filter (Bare G w)).card + 1 ≤ ordinaryContacts G A w at hCap
    have hUpper : ordinaryContacts G A w ≤ 2 := c.eight_contacts_le_two_of_eight hEight hwH
    omega
  have hvOnly : H.filter (Bare G v) = {u, y} := by
    symm
    have hSub : ({u, y} : Finset (Fin 67)) ⊆ H.filter (Bare G v) :=
      insert_subset (mem_filter.mpr ⟨huH, reverse_bare huvBare⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hyH, hvy⟩))
    have hBound := c.non_eight_bare_high_cap hSix hv
    change (H.filter (Bare G v)).card ≤ 2 + 2 * (7 - spokes G H v) at hBound
    exact eq_of_subset_of_card_le hSub (by rw [card_pair hyu.symm]; omega)
  refine ⟨?_, exclusive_lows_of_shortage_one hI (by omega) hRem⟩
  intro w hwO
  obtain ⟨hwH, hwA⟩ := mem_sdiff.mp hwO
  have hUpper : (A.filter (Bare G w)).card ≤ 2 := by
    have hSub : (A.filter (Bare G w)).card ≤ ordinaryContacts G A w :=
      card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩
    exact hSub.trans (c.eight_contacts_le_two_of_eight hEight hwH)
  apply le_antisymm hUpper
  by_cases hwv : w = v
  · subst w
    have hSub : ({u, y} : Finset (Fin 67)) ⊆ A.filter (Bare G v) :=
      insert_subset (mem_filter.mpr ⟨hu, reverse_bare huvBare⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hyA, hvy⟩))
    simpa only [card_pair hyu.symm] using card_le_card hSub
  · have hwI : w ∉ I := fun h => by
      have hwS : w ∈ S := mem_inter.mpr ⟨h, hwH⟩
      rw [hS] at hwS
      exact hwA (mem_inter.mp ((mem_insert.mp hwS).resolve_left hwv)).2
    have hwu : w ≠ u := fun h => hwA (h.symm ▸ hu)
    have hwy : w ≠ y := fun h => hwA (h.symm ▸ hyA)
    have hwW : w ∈ W := mem_erase.mpr ⟨hwu, mem_sdiff.mpr ⟨hwH, hwI⟩⟩
    have hNot : ¬ Bare G w v := fun h => by
      have hm : w ∈ H.filter (Bare G v) := mem_filter.mpr ⟨hwH, reverse_bare h⟩
      rw [hvOnly] at hm
      exact (mem_insert.mp hm).elim hwu (fun h => hwy (mem_singleton.mp h))
    exact (hOnlyLeafTwo w hwW hwy hNot).trans (card_le_card (filter_subset_filter _ inter_subset_right))

open Classical in
theorem Context.impossible_of_eight_eights_with_cross_edge (c : Context G H) (hAlpha : G.indepNum = 13)
    (hEight : (eightSpokeHighs G H).card = 8) {u v : Fin 67}
    (hu : u ∈ eightSpokeHighs G H) (hv : v ∈ H \ eightSpokeHighs G H) (huv : G.Adj u v) : False := by
  let A := eightSpokeHighs G H
  let O := H \ A
  let F (w : Fin 67) := A.filter (Bare G w)
  change A.card = 8 at hEight
  have hSix : 6 ≤ A.card := by omega
  have hAH : A ⊆ H := eight_spoke_highs_subset
  have hO4 : O.card = 4 := by
    change (H \ A).card = 4
    rw [card_sdiff_of_subset hAH, c.twelve, hEight]
  have hPairs : ∀ w ∈ O, (F w).card = 2 := (c.eight_cross_edge_stars_at_u hAlpha hEight hu hv huv).1
  have hDisjoint : (O : Set (Fin 67)).PairwiseDisjoint F := by
    intro w hw z hz hne
    apply Finset.disjoint_left.mpr
    intro x hx hzF
    have he := c.eight_spoke_neighbor_labels_unique (mem_filter.mp hx).1
      (mem_sdiff.mp hw).1 (mem_sdiff.mp hz).1 (reverse_bare (mem_filter.mp hx).2)
      (reverse_bare (mem_filter.mp hzF).2)
    exact hne he
  have hCovers : O.biUnion F = A := by
    have hSub : O.biUnion F ⊆ A := fun x hx => by
      obtain ⟨w, _, hxF⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hxF).1
    apply eq_of_subset_of_card_le hSub
    rw [card_biUnion hDisjoint]
    have hSum := sum_congr rfl hPairs
    rw [sum_const, smul_eq_mul, hO4] at hSum
    omega
  have hExclusive (x : Fin 67) (hx : x ∈ A) : 4 ≤ (exclusiveLows G H x).card := by
    have hxUnion := hCovers.symm ▸ hx
    obtain ⟨w, hwO, hxF⟩ := mem_biUnion.mp hxUnion
    exact (c.eight_cross_edge_stars_at_u hAlpha hEight hx hwO (mem_filter.mp hxF).2.1.symm).2
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hI13 := hI.card_eq.trans hAlpha
  have hWidth := c.thirteen_width_eight_of_six_eights hSix hI.isIndepSet hI13
  let D := I ∩ O
  have hDisjointD : (D : Set (Fin 67)).PairwiseDisjoint F :=
    fun _ hx _ hy hne => hDisjoint (mem_inter.mp hx).2 (mem_inter.mp hy).2 hne
  have hMissing : D.biUnion F ⊆ A \ I := by
    intro x hx
    obtain ⟨w, hwD, hxF⟩ := mem_biUnion.mp hx
    obtain ⟨hxA, hwx⟩ := mem_filter.mp hxF
    exact mem_sdiff.mpr ⟨hxA, fun hxI => hI.isIndepSet (mem_inter.mp hwD).1 hxI hwx.1.ne hwx.1⟩
  have hCount := card_le_card hMissing
  rw [card_biUnion hDisjointD] at hCount
  have hSum : (∑ w ∈ D, (F w).card) = D.card * 2 := by
    rw [sum_congr rfl (fun w hw => hPairs w (mem_inter.mp hw).2), sum_const, smul_eq_mul]
  rw [hSum] at hCount
  have hAS : I ∩ A ⊆ I ∩ H := inter_subset_inter Subset.rfl hAH
  have hSet : (I ∩ H) \ (I ∩ A) = D := by
    ext w
    simp only [D, O, mem_sdiff, mem_inter]
    tauto
  have hPart := card_sdiff_add_card_eq_card hAS
  rw [hSet] at hPart
  have hACut := card_sdiff_add_card_inter A I
  rw [inter_comm A I, hEight] at hACut
  have hSelected : I ∩ A = A := eq_of_subset_of_card_le inter_subset_right (by omega)
  have hHigh : I ∩ H = A := by
    apply (eq_of_subset_of_card_le (show A ⊆ I ∩ H from hSelected ▸ hAS) (by omega)).symm
  have hAI : A ⊆ I := by rw [← hSelected]; exact inter_subset_left
  let L := lows H
  let X := I \ H
  let M := L.filter fun x => 0 < bareContacts G A x
  let U := L.filter fun x => bareContacts G A x = 1
  let Z := U.filter fun x => bareContacts G X x = 0
  have hL55 : L.card = 55 := by simp [L, lows, card_sdiff, c.twelve]
  have hX5 : X.card = 5 := by
    have hXCut := card_sdiff_add_card_inter I H
    rw [hHigh, hEight, hI13] at hXCut
    change X.card + 8 = 13 at hXCut
    omega
  have hXL : X ⊆ L := fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
  have hUsub : U ⊆ M := fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1, by have := (mem_filter.mp hx).2; omega⟩
  have hU32 : 32 ≤ U.card := by
    have hD : (A : Set (Fin 67)).PairwiseDisjoint (exclusiveLows G H) := by
      intro a ha b hb hne
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact hne ((mem_filter.mp hy).2.2 a (hAH ha) (mem_filter.mp hx).2.1)
    have hSub : A.biUnion (exclusiveLows G H) ⊆ U := by
      intro x hx
      obtain ⟨a, ha, hxE⟩ := mem_biUnion.mp hx
      obtain ⟨hxL, hax, hOnly⟩ := mem_filter.mp hxE
      refine mem_filter.mpr ⟨hxL, ?_⟩
      change (A.filter (Bare G x)).card = 1
      have hOne : A.filter (Bare G x) = {a} := by
        ext b
        exact ⟨fun hb => mem_singleton.mpr (hOnly b (hAH (mem_filter.mp hb).1)
          (reverse_bare (mem_filter.mp hb).2)),
          fun hb => by obtain rfl := mem_singleton.mp hb; exact mem_filter.mpr ⟨ha, reverse_bare hax⟩⟩
      rw [hOne, card_singleton]
    have hCount := card_le_card hSub
    rw [card_biUnion hD] at hCount
    have hAtLeast := sum_le_sum (s := A) hExclusive
    rw [sum_const, smul_eq_mul, hEight] at hAtLeast
    omega
  have hSupply : (∑ x ∈ L, bareContacts G A x) = 64 := by
    rw [sum_bareContacts_comm L A]
    change (∑ v ∈ A, spokes G H v) = 64
    have hEach (v : Fin 67) (hv : v ∈ A) : spokes G H v = 8 := (mem_filter.mp hv).2
    rw [sum_congr rfl hEach, sum_const, smul_eq_mul, hEight]
  have hUnionBudget : U.card + 2 * (M.card - U.card) ≤ 64 := by
    have hRest (x : Fin 67) (hx : x ∈ M \ U) : 2 ≤ bareContacts G A x := by
      obtain ⟨hxM, hxU⟩ := mem_sdiff.mp hx
      have hPos := (mem_filter.mp hxM).2
      have hne : bareContacts G A x ≠ 1 := fun h => hxU (mem_filter.mpr ⟨(mem_filter.mp hxM).1, h⟩)
      omega
    have hRestSum := sum_le_sum hRest
    rw [sum_const, smul_eq_mul, card_sdiff_of_subset hUsub] at hRestSum
    have hUSum : (∑ x ∈ U, bareContacts G A x) = U.card := by
      rw [sum_congr rfl (fun x hx => (mem_filter.mp hx).2), sum_const, smul_eq_mul, mul_one]
    have hSplit := sum_sdiff (f := bareContacts G A) hUsub
    rw [hUSum] at hSplit
    have hMono := sum_le_sum_of_subset_of_nonneg (show M ⊆ L from filter_subset _ _)
      (f := bareContacts G A) (fun _ _ _ => Nat.zero_le _)
    omega
  have hXDis : Disjoint M X := by
    apply Finset.disjoint_left.mpr
    intro x hx hxX
    obtain ⟨a, ha⟩ := card_pos.mp (mem_filter.mp hx).2
    obtain ⟨haA, hxa⟩ := mem_filter.mp ha
    exact hI.isIndepSet (mem_sdiff.mp hxX).1 (hAI haA) hxa.1.ne hxa.1
  have hZ8 : Z.card ≤ 8 := by
    rw [← hEight]
    apply bare_private_card_le_anchor_subset_of_independent_thirteen c.many.no14 hI.isIndepSet hI13 hAI
    · apply Finset.disjoint_left.mpr
      intro x hxI hxZ
      have hxU := (mem_filter.mp hxZ).1
      have hxL := (mem_filter.mp hxU).1
      exact Finset.disjoint_left.mp hXDis (hUsub hxU) (mem_sdiff.mpr ⟨hxI, (mem_sdiff.mp hxL).2⟩)
    · intro x hx
      obtain ⟨hxU, hxZ⟩ := mem_filter.mp hx
      obtain ⟨a, hAone⟩ := card_eq_one.mp (mem_filter.mp hxU).2
      have ha : a ∈ A.filter (Bare G x) := by rw [hAone]; exact mem_singleton_self _
      refine ⟨a, (mem_filter.mp ha).1, reverse_bare (mem_filter.mp ha).2, ?_⟩
      intro b hb hbx
      obtain ⟨hne, hbI⟩ := mem_erase.mp hb
      by_cases hbH : b ∈ H
      · have hbA : b ∈ A := by rw [← hHigh]; exact mem_inter.mpr ⟨hbI, hbH⟩
        have hMem : b ∈ A.filter (Bare G x) := mem_filter.mpr ⟨hbA, reverse_bare hbx⟩
        exact hne (mem_singleton.mp (hAone ▸ hMem))
      · have hPos : 0 < bareContacts G X x :=
          card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hbI, hbH⟩, reverse_bare hbx⟩⟩
        omega
  let Y := L \ (M ∪ X)
  have hYCard : Y.card = 50 - M.card := by
    have hSub : M ∪ X ⊆ L := union_subset (filter_subset _ _) hXL
    change (L \ (M ∪ X)).card = _
    rw [card_sdiff_of_subset hSub, hL55, card_union_of_disjoint hXDis, hX5]
    omega
  have hM50 : M.card ≤ 50 := by
    have hCap := card_le_card (union_subset (filter_subset _ _) hXL : M ∪ X ⊆ L)
    rw [card_union_of_disjoint hXDis, hL55, hX5] at hCap
    omega
  have hHitY (x : Fin 67) (hx : x ∈ Y) : 1 ≤ bareContacts G X x := by
    obtain ⟨hxL, hxMiss⟩ := mem_sdiff.mp hx
    have hxI : x ∉ I := fun h => hxMiss (mem_union_right _ (mem_sdiff.mpr ⟨h, (mem_sdiff.mp hxL).2⟩))
    obtain ⟨a, haI, hax⟩ := bare_contact_of_independent_thirteen c.many.no14 hI.isIndepSet hI13 hxI
    have haH : a ∉ H := by
      intro haH
      have haA : a ∈ A := by rw [← hHigh]; exact mem_inter.mpr ⟨haI, haH⟩
      exact hxMiss (mem_union_left _ (mem_filter.mpr ⟨hxL, card_pos.mpr
        ⟨a, mem_filter.mpr ⟨haA, reverse_bare hax⟩⟩⟩))
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_sdiff.mpr ⟨haI, haH⟩, reverse_bare hax⟩⟩
  have hHitU (x : Fin 67) (hx : x ∈ U \ Z) : 1 ≤ bareContacts G X x := by
    obtain ⟨hxU, hxZ⟩ := mem_sdiff.mp hx
    have hne : bareContacts G X x ≠ 0 := fun h => hxZ (mem_filter.mpr ⟨hxU, h⟩)
    omega
  let T := (U \ Z) ∪ Y
  have hTDis : Disjoint (U \ Z) Y := Finset.disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp hy).2 (mem_union_left _ (hUsub (mem_sdiff.mp hx).1))
  have hTCount : T.card = U.card - Z.card + (50 - M.card) := by
    change ((U \ Z) ∪ Y).card = _
    rw [card_union_of_disjoint hTDis, card_sdiff_of_subset (filter_subset _ _), hYCard]
  have hTEach (x : Fin 67) (hx : x ∈ T) : 1 ≤ bareContacts G X x :=
    (mem_union.mp hx).elim (hHitU x) (hHitY x)
  have hTSum := sum_le_sum hTEach
  rw [sum_const, smul_eq_mul, mul_one] at hTSum
  have hTL : T ⊆ L := union_subset (sdiff_subset.trans (filter_subset _ _)) sdiff_subset
  have hTSupply := sum_le_sum_of_subset_of_nonneg hTL (f := bareContacts G X) (fun _ _ _ => Nat.zero_le _)
  rw [sum_bareContacts_comm L X] at hTSupply
  have hLow (x : Fin 67) (hx : x ∈ X) : bareContacts G L x ≤ 5 := by
    have hLe : bareContacts G L x ≤ bareDegree G x := card_le_card (filter_subset_filter _ (subset_univ _))
    exact hLe.trans (c.many.lowGrade x (mem_sdiff.mp hx).2)
  have hLowSum := sum_le_sum hLow
  rw [sum_const, smul_eq_mul, hX5] at hLowSum
  have hNeed := star_leaf_bare_contact_lower_bound hU32 hM50 hUnionBudget
  omega

#print axioms Context.impossible_of_eight_eights_with_cross_edge

end Erdos151.Order67.TwelveHighUpper
