import Order67TwelveHighUpperComplete
import Order67TenHighNineLedger

/-! The eight-member eight-spoke class at independence twelve. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective step_high_bound)
open AtMostFiveHigh (ordinaryContacts)
open ManyHigh (bareRow bare_row_cut markedShortage)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem bare_reverse {v w : Fin 67} (h : Bare G v w) : Bare G w v :=
  ⟨h.1.symm, fun ⟨x, hxw, hxv⟩ => h.2 ⟨x, hxv, hxw⟩⟩

open Classical in
theorem Context.cross_edge_selects_six_eights (c : Context G H)
    (hEight : (eightSpokeHighs G H).card = 8) {I : Finset (Fin 67)} {u v : Fin 67}
    (hu : u ∈ eightSpokeHighs G H) (hv : v ∈ H \ eightSpokeHighs G H)
    (hI : RetainedTwelve G H u v I) :
    (I ∩ eightSpokeHighs G H).card = 6 ∧ spokeDeficitSeven G H I = 0 ∧
      spokes G H v = 7 ∧ markedShortage G H I u ≤ 1 := by
  have hLow := (c.retained_twelve_refined_counts hu hI).1
  have hUpper := (c.retained_twelve_refined_counts hu hI).2
  have hIns : insert v (I ∩ eightSpokeHighs G H) ⊆ I ∩ H :=
    insert_subset (mem_inter.mpr ⟨hI.includes, (mem_sdiff.mp hv).1⟩)
      (inter_subset_inter Subset.rfl eight_spoke_highs_subset)
  have hCap := card_le_card hIns
  rw [card_insert_of_notMem (fun h => (mem_sdiff.mp hv).2 (mem_inter.mp h).2), hI.width] at hCap
  have hPoint : 7 - spokes G H v ≤ spokeDeficitSeven G H I :=
    single_le_sum (s := I ∩ H) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _)
      (mem_inter.mpr ⟨hI.includes, (mem_sdiff.mp hv).1⟩)
  have hvCap := c.many.spokesCap v (mem_sdiff.mp hv).1
  have hvNot : spokes G H v ≠ 8 := fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, h⟩)
  exact ⟨by omega, by omega, by omega, by omega⟩

open Classical in
structure RankTwelveEightCross (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67))
    (u v y : Fin 67) (I : Finset (Fin 67)) : Prop where
  terminal : RetainedTwelve G H u v I
  eightWidth : (I ∩ eightSpokeHighs G H).card = 6
  selected : I ∩ H = insert v (I ∩ eightSpokeHighs G H)
  omittedEight : ((H \ I).erase u) ∩ eightSpokeHighs G H = {y}
  yContact : 1 ≤ bareContacts G (I ∩ H) y
  otherContacts : ∀ w ∈ (H \ I).erase u, w ≠ y → 2 ≤ bareContacts G (I ∩ H) w
  otherLeaf : ∀ w ∈ (H \ I).erase u, w ≠ y → ∃ x ∈ I ∩ eightSpokeHighs G H, Bare G x w
  edgeBare : Bare G u v
  gradeNine : ∀ w ∈ H, bareDegree G w = 9
  pure : ∀ w ∈ H, ∀ x, G.Adj w x → Bare G w x

open Classical in
theorem Context.rank_twelve_eight_cross (c : Context G H)
    (hEight : (eightSpokeHighs G H).card = 8) {u v : Fin 67}
    (hu : u ∈ eightSpokeHighs G H) (hv : v ∈ H \ eightSpokeHighs G H) (huv : G.Adj u v) :
    ∃ I y, RankTwelveEightCross G H u v y I := by
  let A := eightSpokeHighs G H
  change A.card = 8 at hEight
  have hSix : 6 ≤ A.card := by omega
  obtain ⟨hvH, hvA⟩ := mem_sdiff.mp hv
  have huH := eight_spoke_highs_subset hu
  obtain ⟨I, hI⟩ := c.retained_twelve_from_high_edge hSix hu hvH huv
  obtain ⟨hK6, hD0, hv7, hShort⟩ := c.cross_edge_selects_six_eights hEight hu hv hI
  let K := I ∩ A
  let S := I ∩ H
  let W := (H \ I).erase u
  have hWSub : W ⊆ H := (erase_subset _ _).trans sdiff_subset
  change K.card = 6 at hK6
  have hRetain := hI.retain
  have huI := omitted_of_positive_low_contacts hI.independent (by omega : 0 < bareContacts G (I \ H) u)
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨huH, huI⟩
  have hvS : v ∈ S := mem_inter.mpr ⟨hI.includes, hvH⟩
  have hvK : v ∉ K := fun h => hvA (mem_inter.mp h).2
  have hS : S = insert v K := by
    have hSub : insert v K ⊆ S := insert_subset hvS (inter_subset_inter Subset.rfl eight_spoke_highs_subset)
    symm
    apply eq_of_subset_of_card_le hSub
    rw [card_insert_of_notMem hvK, hK6]
    exact hI.width.le
  have hW4 : W.card = 4 := by
    have hCut := card_sdiff_add_card_inter H I
    rw [inter_comm H I, c.twelve, hI.width] at hCut
    change ((H \ I).erase u).card = 4
    rw [card_erase_of_mem huOut]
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
  have hYCap : bareContacts G S y ≤ 1 :=
    (card_le_card (filter_subset_filter _ inter_subset_right)).trans
      (c.eight_spoke_high_bare_contacts_le_one hyA)
  have hYShort := single_le_sum (s := W) (f := fun w => 2 - bareContacts G S w)
    (fun _ _ => Nat.zero_le _) hyW
  change _ ≤ markedShortage G H I u at hYShort
  have hYOne : 1 ≤ bareContacts G S y := by omega
  have hOtherTwo (w : Fin 67) (hw : w ∈ W) (hne : w ≠ y) : 2 ≤ bareContacts G S w := by
    have hBoth := add_le_sum (s := W) (f := fun x => 2 - bareContacts G S x)
      (fun _ _ => Nat.zero_le _) hw hyW hne
    change _ ≤ markedShortage G H I u at hBoth
    omega
  have hOtherLeaf (w : Fin 67) (hw : w ∈ W) (hne : w ≠ y) : ∃ x ∈ K, Bare G x w := by
    by_contra hNo
    have hOnly : S.filter (Bare G w) ⊆ {v} := by
      intro x hx
      obtain ⟨hxS, hwx⟩ := mem_filter.mp hx
      rw [hS] at hxS
      rcases mem_insert.mp hxS with rfl | hxK
      · exact mem_singleton_self _
      · exact (hNo ⟨x, hxK, bare_reverse hwx⟩).elim
    have hCap := card_le_card hOnly
    rw [card_singleton] at hCap
    change bareContacts G S w ≤ 1 at hCap
    have := hOtherTwo w hw hne
    omega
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
    have hwNotBare : ¬ Bare G w v := fun h => h.2 ⟨u, hwu.symm, huv⟩
    have hne : w ≠ y := by
      intro he
      subst w
      have hPos : 0 < bareContacts G S y := by omega
      obtain ⟨x, hx⟩ := card_pos.mp hPos
      obtain ⟨hxS, hyx⟩ := mem_filter.mp hx
      have hxv := c.eight_spoke_bare_high_neighbor_unique
        (eight_spoke_highs_subset hyA) (mem_filter.mp hyA).2 (mem_inter.mp hxS).2 hvH hyx hwv
      exact hwNotBare (hxv.symm ▸ hyx)
    have hEq : S.filter (Bare G w) = K.filter (Bare G w) := by
      rw [hS]
      ext z
      simp only [mem_filter, mem_insert]
      exact ⟨fun ⟨hz, hwz⟩ => ⟨hz.resolve_left (fun h => hwNotBare (h ▸ hwz)), hwz⟩,
        fun ⟨hzK, hwz⟩ => ⟨Or.inr hzK, hwz⟩⟩
    have hTwo := hOtherTwo w hwW hne
    change 2 ≤ (S.filter (Bare G w)).card at hTwo
    rw [hEq] at hTwo
    have hSub : insert u (K.filter (Bare G w)) ⊆ A.filter (G.Adj w) :=
      insert_subset (mem_filter.mpr ⟨hu, hwu⟩) (fun x hx =>
        mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).2, (mem_filter.mp hx).2.1⟩)
    have huK : u ∉ K.filter (Bare G w) := fun h => huI (mem_inter.mp (mem_filter.mp h).1).1
    have hCap := card_le_card hSub
    rw [card_insert_of_notMem huK] at hCap
    change (K.filter (Bare G w)).card + 1 ≤ ordinaryContacts G A w at hCap
    have hUpper : ordinaryContacts G A w ≤ 2 := c.eight_contacts_le_two_of_eight hEight hwH
    omega
  have hAllSelectedCross (x : Fin 67) (hx : x ∈ S) : bareContacts G W x = 1 := by
    have hEach (z : Fin 67) (hz : z ∈ S) : bareContacts G W z ≤ 1 := by
      rw [hS] at hz
      rcases mem_insert.mp hz with he | hzK
      · subst z
        have hSub : insert u (W.filter (Bare G v)) ⊆ H.filter (Bare G v) :=
          insert_subset (mem_filter.mpr ⟨huH, bare_reverse huvBare⟩) (filter_subset_filter _ hWSub)
        have hLe := card_le_card hSub
        rw [card_insert_of_notMem (fun h => (ne_of_mem_erase (mem_filter.mp h).1) rfl)] at hLe
        change bareContacts G W v + 1 ≤ bareContacts G H v at hLe
        have hBound := c.non_eight_bare_high_cap hSix (show v ∈ H \ A from mem_sdiff.mpr ⟨hvH, hvA⟩)
        omega
      · have hSub : bareContacts G W z ≤ bareContacts G H z := card_le_card (filter_subset_filter _ hWSub)
        exact hSub.trans (c.eight_spoke_high_bare_contacts_le_one (mem_inter.mp hzK).2)
    by_contra hne
    have hLess := sum_lt_sum hEach ⟨x, hx, lt_of_le_of_ne (hEach x hx) hne⟩
    rw [sum_const, smul_eq_mul, show S.card = 7 from hI.width, sum_bareContacts_comm S W] at hLess
    have hDemand := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) S W
    rw [hW4] at hDemand
    change _ + markedShortage G H I u = _ at hDemand
    omega
  have hGrade9 (w : Fin 67) (hw : w ∈ H) : bareDegree G w = 9 := by
    have hCut := bareContacts_partition (G := G) (I := univ) (H := H) w
    rw [univ_inter] at hCut
    change spokes G H w + bareContacts G H w = bareDegree G w at hCut
    by_cases hwu : w = u
    · subst w
      have hPos : 0 < bareContacts G H u := card_pos.mpr ⟨v, mem_filter.mpr ⟨hvH, huvBare⟩⟩
      have h8 := (mem_filter.mp hu).2
      have := c.eight_spoke_grade_le_nine huH h8
      omega
    · by_cases hwI : w ∈ I
      · have hS' : w ∈ S := mem_inter.mpr ⟨hwI, hw⟩
        have hOne := hAllSelectedCross w hS'
        rw [hS] at hS'
        rcases mem_insert.mp hS' with hwv | hwK
        · subst w
          have hSub : insert u (W.filter (Bare G v)) ⊆ H.filter (Bare G v) :=
            insert_subset (mem_filter.mpr ⟨huH, bare_reverse huvBare⟩) (filter_subset_filter _ hWSub)
          have hLe := card_le_card hSub
          rw [card_insert_of_notMem (fun h => (ne_of_mem_erase (mem_filter.mp h).1) rfl)] at hLe
          change bareContacts G W v + 1 ≤ bareContacts G H v at hLe
          have := c.seven_spoke_grade_le_nine_of_six_eights hSix hvH hv7
          omega
        · have hSub : bareContacts G W w ≤ bareContacts G H w := card_le_card (filter_subset_filter _ hWSub)
          have h8 := (mem_filter.mp (mem_inter.mp hwK).2).2
          have := c.eight_spoke_grade_le_nine hw h8
          omega
      · have hwW : w ∈ W := mem_erase.mpr ⟨hwu, mem_sdiff.mpr ⟨hw, hwI⟩⟩
        by_cases hwA : w ∈ A
        · have hwY := mem_inter.mpr ⟨hwW, hwA⟩
          rw [hY] at hwY
          have hEq := mem_singleton.mp hwY
          subst w
          have hSub : bareContacts G S y ≤ bareContacts G H y := card_le_card (filter_subset_filter _ inter_subset_right)
          have h8 := (mem_filter.mp hyA).2
          have := c.eight_spoke_grade_le_nine hw h8
          omega
        · have hne : w ≠ y := fun h => hwA (h.symm ▸ hyA)
          obtain ⟨x, hxK, hxw⟩ := hOtherLeaf w hwW hne
          have hxA := (mem_inter.mp hxK).2
          obtain ⟨J, hJ⟩ := c.retained_twelve_from_high_edge hSix hxA hw hxw.1
          have hw7 := (c.cross_edge_selects_six_eights hEight hxA (mem_sdiff.mpr ⟨hw, hwA⟩) hJ).2.2.1
          have hSub : bareContacts G S w ≤ bareContacts G H w := card_le_card (filter_subset_filter _ inter_subset_right)
          have := hOtherTwo w hwW hne
          have := c.seven_spoke_grade_le_nine_of_six_eights hSix hw hw7
          omega
  have hPure (w : Fin 67) (hw : w ∈ H) (x : Fin 67) (hwx : G.Adj w x) : Bare G w x := by
    by_cases hwA : w ∈ A
    · have hw8 := (mem_filter.mp hwA).2
      by_cases hxH : x ∈ H
      · have hCut := bareContacts_partition (G := G) (I := univ) (H := H) w
        rw [univ_inter] at hCut
        change spokes G H w + bareContacts G H w = bareDegree G w at hCut
        have hw9 := hGrade9 w hw
        have hPos : 0 < bareContacts G H w := by omega
        obtain ⟨z, hz⟩ := card_pos.mp hPos
        obtain ⟨hzH, hwz⟩ := mem_filter.mp hz
        have hEq := c.eight_spoke_bare_high_neighbor_unique hw hw8 hzH hxH hwz hwx
        exact hEq.symm ▸ hwz
      · exact c.eight_spoke_low_neighbors_bare hSix hw hw8 (mem_sdiff.mpr ⟨mem_univ x, hxH⟩) hwx
    · have hw7 : spokes G H w = 7 := by
        by_cases he : w = v
        · exact he.symm ▸ hv7
        · have hwI : w ∉ I := fun h => by
            have hwS : w ∈ S := mem_inter.mpr ⟨h, hw⟩
            rw [hS] at hwS
            exact hwA (mem_inter.mp ((mem_insert.mp hwS).resolve_left he)).2
          have hwW : w ∈ W := mem_erase.mpr ⟨fun h => hwA (h.symm ▸ hu), mem_sdiff.mpr ⟨hw, hwI⟩⟩
          obtain ⟨z, hzK, hzw⟩ := hOtherLeaf w hwW (fun h => hwA (h.symm ▸ hyA))
          have hzA := (mem_inter.mp hzK).2
          obtain ⟨J, hJ⟩ := c.retained_twelve_from_high_edge hSix hzA hw hzw.1
          exact (c.cross_edge_selects_six_eights hEight hzA (mem_sdiff.mpr ⟨hw, hwA⟩) hJ).2.2.1
      by_contra hNot
      let B := ManyHigh.bareRow G w
      let J := insert x B
      have hB : G.IsIndepSet B := bare_row_independent w
      have hxB : x ∉ B := fun h => hNot (mem_filter.mp h).2
      have hJ : G.IsIndepSet J := indep_insert_of_misses hB (fun y hy hxy =>
        (mem_filter.mp hy).2.2 ⟨x, hwx.symm, hxy⟩)
      have hB9 : B.card = 9 := (bare_row_card w).trans (hGrade9 w hw)
      have hJ10 : J.card = 10 := by rw [show J = insert x B from rfl, card_insert_of_notMem hxB, hB9]
      have hBWidth : (B ∩ H).card = 2 := by
        have hSplit := (ManyHigh.bare_row_cut (G := G) (H := H) w).1
        change (B ∩ H).card + spokes G H w = _ at hSplit
        have hBGrade := hGrade9 w hw
        omega
      have hJSub : J ∩ H ⊆ insert x (B ∩ H) := by
        intro y hy
        obtain ⟨hyJ, hyH⟩ := mem_inter.mp hy
        rcases mem_insert.mp hyJ with rfl | hyB
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hyB, hyH⟩)
      have hJWidth := (card_le_card hJSub).trans (card_insert_le _ _)
      have hB7 : (B \ H).card = 7 := by have := card_sdiff_add_card_inter B H; omega
      have hJLow : (B \ H).card ≤ bareContacts G (J \ H) w := card_le_card fun y hy =>
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hy).1, (mem_sdiff.mp hy).2⟩,
          (mem_filter.mp (mem_sdiff.mp hy).1).2⟩
      have hJNo : ¬ OrdinaryLocal G J := fun hLocal =>
        c.no_local_ten_width_three_retaining_seven hSix hw hJ hJ10 hLocal (by omega) (by omega)
      obtain ⟨L, hL, hJL⟩ := exists_ordinary_enlargement_step hJ hJNo
      have hL11 : L.card = 11 := hJL.size.trans (by rw [hJ10])
      have hLWidth := ElevenHighThirteen.step_high_bound (H := H) hJL
      have hLLow := low_contacts_drop_at_most_one (H := H) w hJL
      have hLNo : ¬ OrdinaryLocal G L := fun hLocal =>
        c.no_local_eleven_width_five_retaining_six hSix hw hL hL11 hLocal (by omega) (by omega)
      obtain ⟨M, hM, hLM⟩ := exists_ordinary_enlargement_step hL hLNo
      have hM12 : M.card = 12 := hLM.size.trans (by rw [hL11])
      have hMWidth := ElevenHighThirteen.step_high_bound (H := H) hLM
      have hMLow := low_contacts_drop_at_most_one (H := H) w hLM
      obtain ⟨hLocal, hM7, _⟩ := c.twelve_width_seven_retaining_five hw hM hM12 (by omega) (by omega)
      have hChain : EnlargementChain J M 2 := .step hJL.size hJL.lost (.step hLM.size hLM.lost (.refl M))
      have hGain := enlargement_chain_high_count (H := H) hChain
      have hLost : ((J ∩ H) \ M).card = 0 := by omega
      have hKept := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost)
      have hOldHigh : B ∩ H ⊆ (M ∩ H).filter (Bare G w) := fun y hy =>
        mem_filter.mpr ⟨mem_inter.mpr ⟨hKept (mem_inter.mpr
          ⟨mem_insert_of_mem (mem_inter.mp hy).1, (mem_inter.mp hy).2⟩), (mem_inter.mp hy).2⟩,
          (mem_filter.mp (mem_inter.mp hy).1).2⟩
      have hRetained := card_le_card hOldHigh
      change (B ∩ H).card ≤ bareContacts G (M ∩ H) w at hRetained
      have hContacts := bareContacts_partition (G := G) (I := M) (H := H) w
      have hwM := omitted_of_positive_low_contacts hM (by omega : 0 < bareContacts G (M \ H) w)
      have hExtra := single_le_sum (s := univ \ M) (f := fun z => bareContacts G M z - 2)
        (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ w, hwM⟩)
      have hRaw := bareDegree_sum_eq_effective_add_excess hM
      change (∑ z ∈ M, bareDegree G z) = effective G M + _ at hRaw
      have hFloor : 84 ≤ effective G M :=
        effective_floor_at_local_twelve c.many.fourFree c.many.no14 hM hLocal hM12
      have hCap := independent_bare_sum_high_low_cap c.many.lowGrade (I := M) (r := 9)
        (fun z hz => (hGrade9 z (mem_inter.mp hz).2).le)
      have hPart := card_sdiff_add_card_inter M H
      omega
  exact ⟨I, y, hI, hK6, hS, hY, hYOne, hOtherTwo, hOtherLeaf, huvBare, hGrade9, hPure⟩

open Classical in
private theorem Context.rank_twelve_star_pairs (c : Context G H)
    (hEight : (eightSpokeHighs G H).card = 8) {I : Finset (Fin 67)} {u v y : Fin 67}
    (hu : u ∈ eightSpokeHighs G H) (hv : v ∈ H \ eightSpokeHighs G H)
    (hI : RankTwelveEightCross G H u v y I) (hvy : Bare G v y) :
    ∀ w ∈ H \ eightSpokeHighs G H, ((eightSpokeHighs G H).filter (Bare G w)).card = 2 := by
  let A := eightSpokeHighs G H
  let K := I ∩ A
  let S := I ∩ H
  let W := (H \ I).erase u
  have hyWA : y ∈ W ∩ A := by rw [hI.omittedEight]; exact mem_singleton_self _
  have hyA := (mem_inter.mp hyWA).2
  have hyu := ne_of_mem_erase (mem_inter.mp hyWA).1
  have huH := eight_spoke_highs_subset hu
  have hyH := eight_spoke_highs_subset hyA
  obtain ⟨hvH, hvA⟩ := mem_sdiff.mp hv
  obtain ⟨_, _, hv7, _⟩ := c.cross_edge_selects_six_eights hEight hu hv hI.terminal
  have hOnly : H.filter (Bare G v) = {u, y} := by
    have hSub : ({u, y} : Finset (Fin 67)) ⊆ H.filter (Bare G v) :=
      insert_subset (mem_filter.mpr ⟨huH, bare_reverse hI.edgeBare⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hyH, hvy⟩))
    have hCut := bareContacts_partition (G := G) (I := univ) (H := H) v
    rw [univ_inter] at hCut
    change spokes G H v + (H.filter (Bare G v)).card = bareDegree G v at hCut
    have hV9 := hI.gradeNine v hvH
    exact (eq_of_subset_of_card_le hSub (by rw [card_pair hyu.symm]; omega)).symm
  have hS : S = insert v K := hI.selected
  intro w hw
  obtain ⟨hwH, hwA⟩ := mem_sdiff.mp hw
  have hUpper : (A.filter (Bare G w)).card ≤ 2 := by
    have hSub : (A.filter (Bare G w)).card ≤ ordinaryContacts G A w :=
      card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩
    exact hSub.trans (c.eight_contacts_le_two_of_eight hEight hwH)
  apply le_antisymm hUpper
  by_cases hwv : w = v
  · subst w
    have hSub : ({u, y} : Finset (Fin 67)) ⊆ A.filter (Bare G v) :=
      insert_subset (mem_filter.mpr ⟨hu, bare_reverse hI.edgeBare⟩)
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
      have hm : w ∈ H.filter (Bare G v) := mem_filter.mpr ⟨hwH, bare_reverse h⟩
      rw [hOnly] at hm
      exact (mem_insert.mp hm).elim hwu (fun h => hwy (mem_singleton.mp h))
    have hEq : S.filter (Bare G w) = K.filter (Bare G w) := by
      rw [hS]
      ext z
      simp only [mem_filter, mem_insert]
      exact ⟨fun ⟨hz, hwz⟩ => ⟨hz.resolve_left (fun h => hNot (h ▸ hwz)), hwz⟩,
        fun ⟨hzK, hwz⟩ => ⟨Or.inr hzK, hwz⟩⟩
    have hCount := hI.otherContacts w hwW hwy
    change 2 ≤ (S.filter (Bare G w)).card at hCount
    rw [hEq] at hCount
    exact hCount.trans (card_le_card (filter_subset_filter _ inter_subset_right))

open Classical in
private theorem Context.rank_twelve_star_leaf_terminal (c : Context G H)
    (hEight : (eightSpokeHighs G H).card = 8) (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    {u v : Fin 67} (hu : u ∈ eightSpokeHighs G H) (hv : v ∈ H \ eightSpokeHighs G H)
    (huv : Bare G u v) (hPair : ((eightSpokeHighs G H).filter (Bare G v)).card = 2) :
    ∃ I, RetainedTwelve G H u v I ∧
      I ∩ eightSpokeHighs G H = eightSpokeHighs G H \ ((eightSpokeHighs G H).filter (Bare G v)) ∧
      u ∉ I ∧ (∑ z ∈ univ \ I, (bareContacts G I z - 2)) = bareContacts G I u - 2 := by
  let A := eightSpokeHighs G H
  let F := A.filter (Bare G v)
  have hSix : 6 ≤ A.card := by change 6 ≤ (eightSpokeHighs G H).card; omega
  obtain ⟨I, hI⟩ := c.retained_twelve_from_high_edge hSix hu (mem_sdiff.mp hv).1 huv.1
  have hK6 := (c.cross_edge_selects_six_eights hEight hu hv hI).1
  have hMatch : I ∩ A = A \ F := by
    have hSub : I ∩ A ⊆ A \ F := fun x hx =>
      mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun h =>
        hI.independent hI.includes (mem_inter.mp hx).1 (mem_filter.mp h).2.1.ne (mem_filter.mp h).2.1⟩
    apply eq_of_subset_of_card_le hSub
    change F.card = 2 at hPair
    rw [card_sdiff_of_subset (filter_subset _ _), hEight, hPair]
    exact hK6.ge
  have hQ := hI.retain
  have huI := omitted_of_positive_low_contacts hI.independent (by omega : 0 < bareContacts G (I \ H) u)
  have hFloor : 84 ≤ effective G I :=
    effective_floor_at_local_twelve c.many.fourFree c.many.no14 hI.independent hI.localRow hI.size
  have hRaw := bareDegree_sum_eq_effective_add_excess hI.independent
  change (∑ z ∈ I, bareDegree G z) = effective G I + _ at hRaw
  have hCap := independent_bare_sum_high_low_cap c.many.lowGrade (I := I) (r := 9)
    (fun z hz => (hGrade z (mem_inter.mp hz).2).le)
  have hPart := card_sdiff_add_card_inter I H
  have hSize := hI.size
  have hWidth := hI.width
  have hHigh : 0 < bareContacts G (I ∩ H) u :=
    card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_inter.mpr ⟨hI.includes, (mem_sdiff.mp hv).1⟩, huv⟩⟩
  have hSplit := bareContacts_partition (G := G) (I := I) (H := H) u
  have hOne := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  exact ⟨I, hI, hMatch, huI, by omega⟩

open Classical in
theorem Context.rank_twelve_eight_impossible_of_stars (c : Context G H)
    (hEight : (eightSpokeHighs G H).card = 8) {I : Finset (Fin 67)} {u v y : Fin 67}
    (hu : u ∈ eightSpokeHighs G H) (hv : v ∈ H \ eightSpokeHighs G H)
    (hI : RankTwelveEightCross G H u v y I) (hvy : Bare G v y) : False := by
  let A := eightSpokeHighs G H
  let O := H \ A
  let F (w : Fin 67) := A.filter (Bare G w)
  change A.card = 8 at hEight
  have hAH : A ⊆ H := eight_spoke_highs_subset
  have hO4 : O.card = 4 := by
    change (H \ A).card = 4
    rw [card_sdiff_of_subset hAH, c.twelve, hEight]
  have hPairs : ∀ w ∈ O, (F w).card = 2 := c.rank_twelve_star_pairs hEight hu hv hI hvy
  have hDis : (O : Set (Fin 67)).PairwiseDisjoint F := by
    intro w hw z hz hne
    apply Finset.disjoint_left.mpr
    intro x hx hzF
    have hxA := (mem_filter.mp hx).1
    have hCap := c.eight_spoke_high_bare_contacts_le_one hxA
    change (H.filter (Bare G x)).card ≤ 1 at hCap
    exact hne (card_le_one.mp hCap w (mem_filter.mpr ⟨(mem_sdiff.mp hw).1, bare_reverse (mem_filter.mp hx).2⟩)
      z (mem_filter.mpr ⟨(mem_sdiff.mp hz).1, bare_reverse (mem_filter.mp hzF).2⟩))
  have hLowTwo (z : Fin 67) (hz : z ∈ lows H) : bareContacts G A z ≤ 2 := by
    have hLow (w : Fin 67) (hw : w ∈ O) : bareContacts G (A \ F w) z ≤ 2 := by
      obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (F w).card by rw [hPairs w hw]; decide)
      obtain ⟨hpA, hwp⟩ := mem_filter.mp hp
      obtain ⟨J, hJ, hMatch, hpJ, hExcess⟩ :=
        c.rank_twelve_star_leaf_terminal hEight hI.gradeNine hpA hw (bare_reverse hwp) (hPairs w hw)
      by_cases hzJ : z ∈ J
      · change ((A \ F w).filter (Bare G z)).card ≤ 2
        have hNone : (A \ F w).filter (Bare G z) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨hxS, hzx⟩ := mem_filter.mp hx
          have hxJ : x ∈ J := (mem_inter.mp (hMatch.symm ▸ hxS)).1
          exact hJ.independent hzJ hxJ hzx.1.ne hzx.1
        rw [hNone, card_empty]
        decide
      · have hDiff : z ≠ p := fun h => (mem_sdiff.mp hz).2 (hAH (h.symm ▸ hpA))
        have hCap := bareContacts_le_two_of_concentrated_excess hpJ hzJ hDiff hExcess
        have hSub : A \ F w ⊆ J := fun x hx => (mem_inter.mp (hMatch.symm ▸ hx)).1
        exact (card_le_card (filter_subset_filter _ hSub)).trans hCap
    by_contra! hBig
    obtain ⟨T, hT, hT3⟩ := exists_subset_card_eq (show 3 ≤ (A.filter (Bare G z)).card from hBig)
    have hMeets (w : Fin 67) (hw : w ∈ O) : 1 ≤ (F w ∩ T).card := by
      by_contra! hNo
      have hEmpty : F w ∩ T = ∅ := card_eq_zero.mp (by omega)
      have hSub : T ⊆ (A \ F w).filter (Bare G z) := fun x hx =>
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp (hT hx)).1, fun hxF =>
          (notMem_empty x) (hEmpty ▸ mem_inter.mpr ⟨hxF, hx⟩)⟩, (mem_filter.mp (hT hx)).2⟩
      have hCount := card_le_card hSub
      change T.card ≤ bareContacts G (A \ F w) z at hCount
      have := hLow w hw
      omega
    have hDisT : (O : Set (Fin 67)).PairwiseDisjoint (fun w => F w ∩ T) :=
      fun _ hw _ hx hne => (hDis hw hx hne).mono inter_subset_left inter_subset_left
    have hSubT : O.biUnion (fun w => F w ∩ T) ⊆ T := by
      intro x hx
      obtain ⟨_, _, hxQ⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hxQ).2
    have hBound := card_le_card hSubT
    rw [card_biUnion hDisT, hT3] at hBound
    have hSum := sum_le_sum hMeets
    rw [sum_const, smul_eq_mul, hO4] at hSum
    omega
  obtain ⟨J, hJ, hMatch, huJ, _⟩ := c.rank_twelve_star_leaf_terminal hEight hI.gradeNine hu hv hI.edgeBare
    (hPairs v hv)
  let C := (lows H).filter (Bare G u)
  let R := bareRetainedLows G H J u
  let Q := A \ F v
  change J ∩ A = Q at hMatch
  have hC8 : C.card = 8 := (mem_filter.mp hu).2
  have hR5 : R.card = 5 := hJ.retain
  have hQ6 : Q.card = 6 := by
    change (A \ F v).card = 6
    rw [card_sdiff_of_subset (filter_subset _ _), hEight, hPairs v hv]
  have hSubR : R ⊆ C := fun z hz => mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨mem_univ z, (mem_sdiff.mp (mem_filter.mp hz).1).2⟩, (mem_filter.mp hz).2⟩
  have hQSub : Q ⊆ J := fun z hz => (mem_inter.mp (hMatch.symm ▸ hz)).1
  have hRZero (z : Fin 67) (hz : z ∈ R) : bareContacts G Q z = 0 := by
    change (Q.filter (Bare G z)).card = 0
    rw [card_eq_zero, filter_eq_empty_iff]
    intro w hw hzw
    exact hJ.independent (mem_sdiff.mp (mem_filter.mp hz).1).1 (hQSub hw) hzw.1.ne hzw.1
  have hCLower (w : Fin 67) (hw : w ∈ Q) : 1 ≤ bareContacts G C w := by
    have hwA := (mem_sdiff.mp hw).1
    have hwH := hAH hwA
    have hvH := (mem_sdiff.mp hv).1
    have hne : v ≠ w := fun h => (mem_sdiff.mp hv).2 (h.symm ▸ hwA)
    have hVmiss (z : Fin 67) (hz : z ∈ C) : ¬ G.Adj v z := fun hvz =>
      (mem_filter.mp hz).2.2 ⟨v, hI.edgeBare.1.symm, hvz⟩
    by_contra! hNo
    have hWmiss (z : Fin 67) (hz : z ∈ C) : ¬ G.Adj w z := by
      intro hwz
      have hPositive : 0 < bareContacts G C w :=
        card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, hI.pure w hwH z hwz⟩⟩
      omega
    have hVAdj := c.highs_missing_eight_spokes_adjacent (hAH hu) (mem_filter.mp hu).2 hvH hwH hne hVmiss hWmiss
    exact (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨hwA, hI.pure v hvH w hVAdj⟩)
  have hRest (z : Fin 67) (hz : z ∈ C \ R) : bareContacts G Q z ≤ 1 := by
    have hzC := (mem_sdiff.mp hz).1
    have hzu := bare_reverse (mem_filter.mp hzC).2
    have hSub : insert u (Q.filter (Bare G z)) ⊆ A.filter (Bare G z) :=
      insert_subset (mem_filter.mpr ⟨hu, hzu⟩) (filter_subset_filter _ sdiff_subset)
    have huQ : u ∉ Q := fun h => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hu, bare_reverse hI.edgeBare⟩)
    have hCap := card_le_card hSub
    rw [card_insert_of_notMem (fun h => huQ (mem_filter.mp h).1)] at hCap
    change bareContacts G Q z + 1 ≤ bareContacts G A z at hCap
    have := hLowTwo z (mem_filter.mp hzC).1
    omega
  have hUpper := sum_le_sum hRest
  rw [sum_const, smul_eq_mul, mul_one, card_sdiff_of_subset hSubR, hC8, hR5] at hUpper
  have hLower := sum_le_sum hCLower
  rw [sum_const, smul_eq_mul, mul_one, hQ6, sum_bareContacts_comm Q C] at hLower
  have hSplit := sum_sdiff (f := fun z => bareContacts G Q z) hSubR
  rw [sum_eq_zero hRZero, add_zero] at hSplit
  omega

open Classical in
private theorem matching_card_le_omissions {P J T : Finset (Fin 67)}
    (hJ : G.IsIndepSet J) (f : Fin 67 → Fin 67) (hT : T ⊆ P)
    (hTargets : ∀ x ∈ T, f x ∈ P \ T) (hInj : Set.InjOn f T)
    (hAdj : ∀ x ∈ T, G.Adj x (f x)) : T.card ≤ (P \ J).card := by
  let g (x : Fin 67) := if x ∈ J then f x else x
  apply card_le_card_of_injOn g
  · intro x hx
    by_cases hxJ : x ∈ J
    · rw [show g x = f x from if_pos hxJ]
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp (hTargets x hx)).1,
        fun hfJ => hJ hxJ hfJ (hAdj x hx).ne (hAdj x hx)⟩
    · rw [show g x = x from if_neg hxJ]
      exact mem_sdiff.mpr ⟨hT hx, hxJ⟩
  · intro x hx y hy he
    by_cases hxJ : x ∈ J <;> by_cases hyJ : y ∈ J
    · exact hInj hx hy (by simpa [g, hxJ, hyJ] using he)
    · have hxy : f x = y := by simpa [g, hxJ, hyJ] using he
      exact ((mem_sdiff.mp (hTargets x hx)).2 (hxy.symm ▸ hy)).elim
    · have hxy : x = f y := by simpa [g, hxJ, hyJ] using he
      exact ((mem_sdiff.mp (hTargets y hy)).2 (hxy ▸ hx)).elim
    · simpa [g, hxJ, hyJ] using he

open Classical in
private theorem Context.rank_twelve_pair_forces_mate (c : Context G H)
    {I : Finset (Fin 67)} {u v x y : Fin 67}
    (hu : u ∈ eightSpokeHighs G H) (hv : v ∈ H \ eightSpokeHighs G H)
    (hI : RankTwelveEightCross G H u v y I) (hx : x ∈ I ∩ eightSpokeHighs G H) (hxy : Bare G x y) :
    ∀ J : Finset (Fin 67), G.IsIndepSet J → 7 ≤ (J ∩ H).card → x ∉ J → y ∈ J := by
  let A := eightSpokeHighs G H
  let K := I ∩ A
  let W := (H \ I).erase u
  let V := W.erase y
  let P := (H.erase x).erase y
  have huH := eight_spoke_highs_subset hu
  have hxH := eight_spoke_highs_subset (mem_inter.mp hx).2
  have hxI := (mem_inter.mp hx).1
  have hyWA : y ∈ W ∩ A := by rw [hI.omittedEight]; exact mem_singleton_self _
  obtain ⟨hyW, hyA⟩ := mem_inter.mp hyWA
  have hyH := eight_spoke_highs_subset hyA
  have hyu := ne_of_mem_erase hyW
  have hyI := (mem_sdiff.mp (mem_of_mem_erase hyW)).2
  have huI := omitted_of_positive_low_contacts hI.terminal.independent
    (by have := hI.terminal.retain; omega : 0 < bareContacts G (I \ H) u)
  have hvI := hI.terminal.includes
  have hvH := (mem_sdiff.mp hv).1
  have huP : u ∈ P := mem_erase.mpr ⟨hyu.symm, mem_erase.mpr ⟨fun h => huI (h.symm ▸ hxI), huH⟩⟩
  have hvP : v ∈ P := mem_erase.mpr ⟨fun h => (mem_sdiff.mp hv).2 (h.symm ▸ hyA),
    mem_erase.mpr ⟨fun h => (mem_sdiff.mp hv).2 (h.symm ▸ (mem_inter.mp hx).2), hvH⟩⟩
  have hP10 : P.card = 10 := by
    change ((H.erase x).erase y).card = 10
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.1.ne.symm, hyH⟩), card_erase_of_mem hxH, c.twelve]
  have hW4 : W.card = 4 := by
    have hCut := card_sdiff_add_card_inter H I
    rw [inter_comm H I, c.twelve, hI.terminal.width] at hCut
    change ((H \ I).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huI⟩)]
    omega
  have hV3 : V.card = 3 := by
    change (W.erase y).card = 3
    rw [card_erase_of_mem hyW, hW4]
  have hAll (w : Fin 67) (hw : w ∈ V) : ∃ z ∈ K.erase x, Bare G z w := by
    obtain ⟨hwy, hwW⟩ := mem_erase.mp hw
    obtain ⟨z, hzK, hzw⟩ := hI.otherLeaf w hwW hwy
    have hne : z ≠ x := by
      intro he
      subst z
      have hEq := c.eight_spoke_bare_high_neighbor_unique hxH (mem_filter.mp (mem_inter.mp hx).2).2
        hyH (mem_sdiff.mp (mem_of_mem_erase hwW)).1 hxy hzw.1
      exact hwy hEq
    exact ⟨z, mem_erase.mpr ⟨hne, hzK⟩, hzw⟩
  let g (w : Fin 67) := if hw : w ∈ V then Classical.choose (hAll w hw) else u
  have hg (w : Fin 67) (hw : w ∈ V) : g w ∈ K.erase x ∧ Bare G (g w) w := by
    simpa only [g, dif_pos hw] using Classical.choose_spec (hAll w hw)
  let T := insert v V
  let f (w : Fin 67) := if w = v then u else g w
  have hvV : v ∉ V := fun h => (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase h))).2 hvI
  have hT4 : T.card = 4 := by
    change (insert v V).card = 4
    rw [card_insert_of_notMem hvV, hV3]
  have hTH : T ⊆ P := by
    intro w hw
    rcases mem_insert.mp hw with he | hwV
    · exact he.symm ▸ hvP
    · obtain ⟨hwy, hwW⟩ := mem_erase.mp hwV
      obtain ⟨_, hwOut⟩ := mem_erase.mp hwW
      exact mem_erase.mpr ⟨hwy, mem_erase.mpr ⟨fun h => (mem_sdiff.mp hwOut).2 (h.symm ▸ hxI),
        (mem_sdiff.mp hwOut).1⟩⟩
  have hTarget (w : Fin 67) (hw : w ∈ T) : f w ∈ P \ T := by
    rcases mem_insert.mp hw with hwv | hwV
    · rw [show f w = u from if_pos hwv]
      exact mem_sdiff.mpr ⟨huP, fun h => (mem_insert.mp h).elim hI.edgeBare.1.ne
        (fun huV => (ne_of_mem_erase (mem_of_mem_erase huV)) rfl)⟩
    · have hwv : w ≠ v := fun h => hvV (h ▸ hwV)
      rw [show f w = g w from if_neg hwv]
      have hMember := (hg w hwV).1
      have hgI := (mem_inter.mp (mem_of_mem_erase hMember)).1
      have hgA := (mem_inter.mp (mem_of_mem_erase hMember)).2
      have hgP : g w ∈ P := mem_erase.mpr ⟨fun h => hyI (h ▸ hgI),
        mem_erase.mpr ⟨ne_of_mem_erase hMember, eight_spoke_highs_subset hgA⟩⟩
      exact mem_sdiff.mpr ⟨hgP, fun h => (mem_insert.mp h).elim (fun he => (mem_sdiff.mp hv).2 (he ▸ hgA))
        (fun hgV => (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase hgV))).2 hgI)⟩
  have hInj : Set.InjOn f T := by
    intro w hw z hz he
    rcases mem_insert.mp hw with hwv | hwV <;> rcases mem_insert.mp hz with hzv | hzV
    · exact hwv.trans hzv.symm
    · have hne : z ≠ v := fun h => hvV (h ▸ hzV)
      have heq : u = g z := by simpa only [f, if_pos hwv, if_neg hne] using he
      exact (huI (heq.symm ▸ (mem_inter.mp (mem_of_mem_erase (hg z hzV).1)).1)).elim
    · have hne : w ≠ v := fun h => hvV (h ▸ hwV)
      have heq : g w = u := by simpa only [f, if_neg hne, if_pos hzv] using he
      exact (huI (heq ▸ (mem_inter.mp (mem_of_mem_erase (hg w hwV).1)).1)).elim
    · have hwv : w ≠ v := fun h => hvV (h ▸ hwV)
      have hzv : z ≠ v := fun h => hvV (h ▸ hzV)
      have heq : g w = g z := by simpa [f, hwv, hzv] using he
      have hwH := (mem_erase.mp (mem_erase.mp (hTH (mem_insert_of_mem hwV))).2).2
      have hzH := (mem_erase.mp (mem_erase.mp (hTH (mem_insert_of_mem hzV))).2).2
      exact (c.eight_spoke_bare_high_neighbor_unique
        (eight_spoke_highs_subset (mem_inter.mp (mem_of_mem_erase (hg w hwV).1)).2)
        (mem_filter.mp (mem_inter.mp (mem_of_mem_erase (hg w hwV).1)).2).2 hwH hzH (hg w hwV).2
        (heq.symm ▸ (hg z hzV).2.1)).symm
  have hEdge (w : Fin 67) (hw : w ∈ T) : G.Adj w (f w) := by
    rcases mem_insert.mp hw with hwv | hwV
    · subst w
      rw [show f v = u from if_pos rfl]
      exact hI.edgeBare.1.symm
    · have hne : w ≠ v := fun h => hvV (h ▸ hwV)
      simpa [f, hne] using (hg w hwV).2.1.symm
  intro J hJ hWidth hxJ
  by_contra hyJ
  have hEq : P ∩ J = J ∩ H := by
    ext z
    constructor
    · intro hz
      exact mem_inter.mpr ⟨(mem_inter.mp hz).2,
        (mem_erase.mp (mem_erase.mp (mem_inter.mp hz).1).2).2⟩
    · intro hz
      obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
      exact mem_inter.mpr ⟨mem_erase.mpr ⟨fun h => hyJ (h ▸ hzJ),
        mem_erase.mpr ⟨fun h => hxJ (h ▸ hzJ), hzH⟩⟩, hzJ⟩
  have hPart := card_sdiff_add_card_inter P J
  rw [hEq, hP10] at hPart
  have hPairs := matching_card_le_omissions hJ f hTH hTarget hInj hEdge
  omega

open Classical in
private theorem Context.no_low_nine_retaining_seven_of_rank_twelve_grade_nine (c : Context G H)
    (hAlpha : G.indepNum = 12) (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    {J : Finset (Fin 67)} {u : Fin 67} (hJ : G.IsIndepSet J) (hJL : J ⊆ lows H)
    (hJ9 : J.card = 9) (hKeep : 7 ≤ bareContacts G (J \ H) u) : False := by
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hJ
  obtain ⟨hSize, hLost, _⟩ := enlargement_chain_bounds hChain
  have hMax := hI.card_le_indepNum.trans_eq hAlpha
  have hWidth := ElevenHighThirteen.low_chain_high_bound hJL hChain
  let R := (J \ H).filter (Bare G u)
  have hRSub : R \ I ⊆ J \ I := fun x hx =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hx).1).1).1, (mem_sdiff.mp hx).2⟩
  have hRDrop := (card_le_card hRSub).trans hLost
  have hRCut := card_sdiff_add_card_inter R I
  have hSub : R ∩ I ⊆ (I \ H).filter (Bare G u) := fun x hx =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hx).2,
      (mem_sdiff.mp (mem_filter.mp (mem_inter.mp hx).1).1).2⟩, (mem_filter.mp (mem_inter.mp hx).1).2⟩
  change 7 ≤ R.card at hKeep
  have hCount := card_le_card hSub
  change (R ∩ I).card ≤ bareContacts G (I \ H) u at hCount
  have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hRaw := effective_add_center_excess_le_raw (H := H) hI huI
  have hCap := independent_bare_sum_high_low_cap c.many.lowGrade (I := I) (r := 9)
    (fun x hx => (hGrade x (mem_inter.mp hx).2).le)
  have hPart := card_sdiff_add_card_inter I H
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hCases : I.card = 9 ∨ I.card = 10 ∨ I.card = 11 ∨ I.card = 12 := by omega
  rcases hCases with h | h | h | h <;> simp [ElevenHighThirteen.rankFloor, h] at hFloor <;> omega

open Classical in
private theorem Context.low_eight_missed_highs_clique_of_grade_nine (c : Context G H)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9) {J : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H)
    (hJ : G.IsIndepSet J) (hJL : J ⊆ lows H) (hJ8 : J.card = 8)
    (hKeep : 7 ≤ bareContacts G (J \ H) u) {v w : Fin 67} (hv : v ∈ H) (hw : w ∈ H) (hne : v ≠ w)
    (hVMiss : ∀ x ∈ J, ¬ G.Adj v x) (hWMiss : ∀ x ∈ J, ¬ G.Adj w x) : G.Adj v w := by
  by_contra hNo
  let I := insert v (insert w J)
  have hvJ : v ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 hv
  have hwJ : w ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 hw
  have hI : G.IsIndepSet I := indep_insert_of_misses (indep_insert_of_misses hJ hWMiss) (by
    intro x hx
    rcases mem_insert.mp hx with rfl | hxJ
    · exact hNo
    · exact hVMiss x hxJ)
  have hI10 : I.card = 10 := by
    rw [show I = insert v (insert w J) from rfl, card_insert_of_notMem (by simp [hne, hvJ]),
      card_insert_of_notMem hwJ, hJ8]
  have hWidth : (I ∩ H).card ≤ 2 := by
    have hSub : I ∩ H ⊆ {v, w} := by
      intro x hx
      obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxI with rfl | hxI
      · exact mem_insert_self _ _
      rcases mem_insert.mp hxI with rfl | hxJ
      · exact mem_insert_of_mem (mem_singleton_self _)
      exact ((mem_sdiff.mp (hJL hxJ)).2 hxH).elim
    exact (card_le_card hSub).trans card_le_two
  have hQSub : (J \ H).filter (Bare G u) ⊆ (I \ H).filter (Bare G u) := fun x hx =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mp (mem_filter.mp hx).1).1),
      (mem_sdiff.mp (mem_filter.mp hx).1).2⟩, (mem_filter.mp hx).2⟩
  have hQ : 7 ≤ bareContacts G (I \ H) u := hKeep.trans (card_le_card hQSub)
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨K, hK, hIK⟩ := exists_ordinary_enlargement_step hI hNot
    have hK11 : K.card = 11 := hIK.size.trans (by rw [hI10])
    have hKWidth := step_high_bound (H := H) hIK
    have hKKeep := low_contacts_drop_at_most_one (H := H) u hIK
    have hKLocal : OrdinaryLocal G K := by
      by_contra hKNot
      obtain ⟨M, hM, hKM⟩ := exists_ordinary_enlargement_step hK hKNot
      have hM12 : M.card = 12 := hKM.size.trans (by rw [hK11])
      have hMWidth := step_high_bound (H := H) hKM
      have hMKeep := low_contacts_drop_at_most_one (H := H) u hKM
      have hTerminal := c.twelve_width_seven_retaining_five hu hM hM12 (by omega) (by omega)
      omega
    have hFloor : 74 ≤ effective G K :=
      effective_floor_at_local_eleven c.many.fourFree c.many.no14 hK hKLocal hK11
    have hRaw := bareDegree_sum_eq_effective_add_excess hK
    change (∑ x ∈ K, bareDegree G x) = effective G K + _ at hRaw
    have hCap := independent_bare_sum_high_low_cap c.many.lowGrade (I := K) (r := 9)
      (fun x hx => (hGrade x (mem_inter.mp hx).2).le)
    have hPart := card_sdiff_add_card_inter K H
    omega
  have hFloor : 63 ≤ effective G I :=
    effective_floor_at_local_ten c.many.fourFree c.many.no14 hI hLocal hI10
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hCap := independent_bare_sum_high_low_cap c.many.lowGrade (I := I) (r := 9)
    (fun x hx => (hGrade x (mem_inter.mp hx).2).le)
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
private theorem Context.paired_mark_triple_holder_impossible (c : Context G H)
    (hGrade : ∀ z ∈ H, bareDegree G z = 9) {x y a : Fin 67} (hx : x ∈ H) (hy : y ∈ H)
    (hxy : Bare G x y) (ha : a ∈ lows H)
    (hMate : ∀ M : Finset (Fin 67), G.IsIndepSet M → 7 ≤ (M ∩ H).card → x ∉ M → y ∈ M)
    {J T : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ10 : J.card = 10) (hWidth : (J ∩ H).card ≤ 3)
    (hRetain : 7 ≤ bareContacts G (J \ H) x) (hT3 : T.card = 3) (hTJ : T ⊆ J ∩ H)
    (hT : ∀ z ∈ T, Bare G a z) : False := by
  have hJNo : ¬ OrdinaryLocal G J := by
    intro hLocal
    have hFloor : 63 ≤ effective G J :=
      effective_floor_at_local_ten c.many.fourFree c.many.no14 hJ hLocal hJ10
    have hCap := independent_bare_sum_high_low_cap c.many.lowGrade (I := J) (r := 9)
      (fun z hz => (hGrade z (mem_inter.mp hz).2).le)
    have hPart := card_sdiff_add_card_inter J H
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ z ∈ J, bareDegree G z) = effective G J + _ at hRaw
    omega
  obtain ⟨K, hK, hJK⟩ := exists_ordinary_enlargement_step hJ hJNo
  have hK11 : K.card = 11 := hJK.size.trans (by rw [hJ10])
  have hKWidth := step_high_bound (H := H) hJK
  have hKKeep := low_contacts_drop_at_most_one (H := H) x hJK
  have hKNo : ¬ OrdinaryLocal G K := by
    intro hLocal
    have hxK := omitted_of_positive_low_contacts hK (by omega : 0 < bareContacts G (K \ H) x)
    have hFloor : 74 ≤ effective G K :=
      effective_floor_at_local_eleven c.many.fourFree c.many.no14 hK hLocal hK11
    have hRaw := effective_add_center_excess_le_raw (H := H) hK hxK
    have hCap := independent_bare_sum_high_low_cap c.many.lowGrade (I := K) (r := 9)
      (fun z hz => (hGrade z (mem_inter.mp hz).2).le)
    have hPart := card_sdiff_add_card_inter K H
    omega
  obtain ⟨M, hM, hKM⟩ := exists_ordinary_enlargement_step hK hKNo
  have hM12 : M.card = 12 := hKM.size.trans (by rw [hK11])
  have hMWidth := step_high_bound (H := H) hKM
  have hMKeep := low_contacts_drop_at_most_one (H := H) x hKM
  obtain ⟨hLocal, hM7, _⟩ := c.twelve_width_seven_retaining_five hx hM hM12 (by omega) (by omega)
  have hChain : EnlargementChain J M 2 := .step hJK.size hJK.lost (.step hKM.size hKM.lost (.refl M))
  have hGain := enlargement_chain_high_count (H := H) hChain
  have hLost : ((J ∩ H) \ M).card = 0 := by omega
  have hKept := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost)
  have hTM := hTJ.trans hKept
  have hxM := omitted_of_positive_low_contacts hM (by omega : 0 < bareContacts G (M \ H) x)
  have hyM := hMate M hM (by omega) hxM
  have hYHit : 0 < bareContacts G (M ∩ H) x :=
    card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_inter.mpr ⟨hyM, hy⟩, hxy⟩⟩
  have hContacts := bareContacts_partition (G := G) (I := M) (H := H) x
  have haM : a ∉ M := by
    intro h
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < T.card by omega)
    have haz := hT z hz
    exact hM h (hTM hz) haz.1.ne haz.1
  have haHit : 3 ≤ bareContacts G M a := hT3.symm.le.trans
    (card_le_card fun z hz => mem_filter.mpr ⟨hTM hz, hT z hz⟩)
  have hne : x ≠ a := fun h => (mem_sdiff.mp ha).2 (h ▸ hx)
  have hRaw := effective_sum_add_two_excess_le_bare_sum hM hxM haM hne
  change effective G M + (bareContacts G M x - 2) + (bareContacts G M a - 2) ≤ _ at hRaw
  have hFloor : 84 ≤ effective G M :=
    effective_floor_at_local_twelve c.many.fourFree c.many.no14 hM hLocal hM12
  have hCap := independent_bare_sum_high_low_cap c.many.lowGrade (I := M) (r := 9)
    (fun z hz => (hGrade z (mem_inter.mp hz).2).le)
  have hPart := card_sdiff_add_card_inter M H
  omega

open Classical in
theorem Context.rank_twelve_eight_impossible_of_leaf_pair (c : Context G H) (hAlpha : G.indepNum = 12)
    {I : Finset (Fin 67)} {u v x y : Fin 67}
    (hu : u ∈ eightSpokeHighs G H) (hv : v ∈ H \ eightSpokeHighs G H)
    (hShape : RankTwelveEightCross G H u v y I) (hx : x ∈ I ∩ eightSpokeHighs G H) (hxy : Bare G x y) : False := by
  let L := lows H
  let C := L.filter (Bare G x)
  let O := (H.erase x).erase y
  let W := L \ C
  let P (a : Fin 67) := AtMostFiveHigh.fiber G C W a
  let B (a : Fin 67) := AtMostFiveHigh.fiber G C O a
  have hxA := (mem_inter.mp hx).2
  have hxH := eight_spoke_highs_subset hxA
  have hx8 := (mem_filter.mp hxA).2
  have hyA : y ∈ eightSpokeHighs G H := by
    have hy : y ∈ ((H \ I).erase u) ∩ eightSpokeHighs G H := by
      rw [hShape.omittedEight]; exact mem_singleton_self _
    exact (mem_inter.mp hy).2
  have hyH := eight_spoke_highs_subset hyA
  have hy8 := (mem_filter.mp hyA).2
  have hO10 : O.card = 10 := by
    change ((H.erase x).erase y).card = 10
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.1.ne.symm, hyH⟩), card_erase_of_mem hxH, c.twelve]
  have hMate := c.rank_twelve_pair_forces_mate hu hv hShape hx hxy
  have hC : G.IsIndepSet C := bareNeighbors_independent G L x
  have hCL : C ⊆ L := filter_subset _ _
  have hC8 : C.card = 8 := hx8
  have hOld (z : Fin 67) (hz : z ∈ C) : Bare G x z := (mem_filter.mp hz).2
  have hRetain (J : Finset (Fin 67)) : (C ∩ J).card ≤ bareContacts G (J \ H) x := by
    apply card_le_card
    intro z hz
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hz).2, (mem_sdiff.mp (hCL (mem_inter.mp hz).1)).2⟩,
      hOld z (mem_inter.mp hz).1⟩
  have hNoLow : ¬ AtMostFiveHigh.enlargesIn G C L := by
    rintro ⟨J, hJL, hJ, hSize, hLost⟩
    have hCut := card_sdiff_add_card_inter C J
    have hCount := hRetain J
    exact c.no_low_nine_retaining_seven_of_rank_twelve_grade_nine hAlpha hShape.gradeNine (u := x)
      hJ hJL (by omega) (by omega)
  obtain ⟨hDomLow, hFib⟩ := AtMostFiveHigh.induced_local_of_no_enlargement hC hCL hNoLow
  have hyMiss (z : Fin 67) (hz : z ∈ C) : ¬ G.Adj y z := fun hyz =>
    (hOld z hz).2 ⟨y, hxy.1.symm, hyz⟩
  have hMissClique {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJL : J ⊆ L) (hJ8 : J.card = 8)
      (hKeep : 7 ≤ (C ∩ J).card) {v w : Fin 67} (hv : v ∈ H) (hw : w ∈ H) (hne : v ≠ w)
      (hV : ∀ z ∈ J, ¬ G.Adj v z) (hW : ∀ z ∈ J, ¬ G.Adj w z) : G.Adj v w :=
    c.low_eight_missed_highs_clique_of_grade_nine hShape.gradeNine hxH hJ hJL hJ8
      (hKeep.trans (hRetain J)) hv hw hne hV hW
  have hMeet (w : Fin 67) (hw : w ∈ O) : 0 < ordinaryContacts G C w := by
    by_contra! hNone
    have hwH := mem_of_mem_erase (mem_of_mem_erase hw)
    have hMiss (z : Fin 67) (hz : z ∈ C) : ¬ G.Adj w z := by
      intro h
      have hPos : 0 < ordinaryContacts G C w := card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, h⟩⟩
      omega
    have hyw := hMissClique hC hCL hC8 (by simp [hC8]) hyH hwH (ne_of_mem_erase hw).symm hyMiss hMiss
    have hwx := c.eight_spoke_bare_high_neighbor_unique hyH hy8 hxH hwH (bare_reverse hxy) hyw
    exact (ne_of_mem_erase (mem_of_mem_erase hw)) hwx
  have hBareHolder (a : Fin 67) (w : Fin 67) (hw : w ∈ B a) : Bare G w a :=
    hShape.pure w (mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp hw).1)) a (AtMostFiveHigh.fiber_contact hw).2
  have hBInd (a : Fin 67) : G.IsIndepSet (B a : Set (Fin 67)) := by
    intro v hv w hw _ hvw
    exact (hBareHolder a v hv).2 ⟨w, hvw.symm, (hBareHolder a w hw).1⟩
  have hB2 (a : Fin 67) (ha : a ∈ C) : (B a).card ≤ 2 := by
    by_contra! hBig
    obtain ⟨T, hTB, hT3⟩ := exists_subset_card_eq (show 3 ≤ (B a).card by omega)
    let J := C.erase a ∪ T
    have hTO : T ⊆ O := hTB.trans (filter_subset _ _)
    have hTH : T ⊆ H := hTO.trans ((erase_subset _ _).trans (erase_subset _ _))
    have hTI := (hBInd a).mono (coe_subset.mpr hTB)
    have hDis : Disjoint (C.erase a) T := Finset.disjoint_left.mpr fun z hz hzt =>
      (mem_sdiff.mp (hCL (mem_of_mem_erase hz))).2 (hTH hzt)
    have hPriv (v : Fin 67) (hv : v ∈ T) (z : Fin 67) (hz : z ∈ C.erase a) : ¬ G.Adj v z := by
      have hvC : v ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 (hTH hv)
      exact (AtMostFiveHigh.fiber_private (hTB hv) hvC).2.2 z (mem_of_mem_erase hz) (ne_of_mem_erase hz)
    have hJ : G.IsIndepSet J := by
      intro v hv w hw hne
      rcases mem_union.mp hv with hvC | hvT <;> rcases mem_union.mp hw with hwC | hwT
      · exact hC (mem_of_mem_erase hvC) (mem_of_mem_erase hwC) hne
      · exact fun h => hPriv w hwT v hvC h.symm
      · exact hPriv v hvT w hwC
      · exact hTI hvT hwT hne
    have hJ10 : J.card = 10 := by
      change (C.erase a ∪ T).card = 10
      rw [card_union_of_disjoint hDis, card_erase_of_mem ha, hC8, hT3]
    have hTJ : T ⊆ J ∩ H := fun v hv => mem_inter.mpr ⟨mem_union_right _ hv, hTH hv⟩
    have hWidth : (J ∩ H).card ≤ 3 := by
      rw [← hT3]
      apply card_le_card
      intro v hv
      obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
      rcases mem_union.mp hvJ with hvC | hvT
      · exact ((mem_sdiff.mp (hCL (mem_of_mem_erase hvC))).2 hvH).elim
      · exact hvT
    have hKeep : C.erase a ⊆ C ∩ J := fun v hv => mem_inter.mpr ⟨mem_of_mem_erase hv, mem_union_left _ hv⟩
    have hKept := card_le_card hKeep
    rw [card_erase_of_mem ha, hC8] at hKept
    exact c.paired_mark_triple_holder_impossible hShape.gradeNine hxH hyH hxy (hCL ha) hMate
      hJ hJ10 hWidth (by have := hRetain J; omega) hT3 hTJ (fun v hv => bare_reverse (hBareHolder a v (hTB hv)))
  have hSwap (a : Fin 67) (ha : a ∈ C) (z : Fin 67) (hz : z ∈ P a) :
      let J := insert z (C.erase a)
      G.IsIndepSet J ∧ J ⊆ L ∧ J.card = 8 ∧ 7 ≤ (C ∩ J).card ∧
        ∀ w ∈ B a, ∀ t ∈ J, ¬ G.Adj w t := by
    let J := insert z (C.erase a)
    obtain ⟨hzL, hzC⟩ := mem_sdiff.mp (mem_filter.mp hz).1
    obtain ⟨hJ, hSize⟩ := AtMostFiveHigh.swap_one hC ha (AtMostFiveHigh.fiber_private hz hzC)
    have hJL : J ⊆ L := insert_subset hzL ((erase_subset _ _).trans hCL)
    have hSub : C.erase a ⊆ C ∩ J := fun v hv =>
      mem_inter.mpr ⟨mem_of_mem_erase hv, mem_insert_of_mem hv⟩
    have hKeep := card_le_card hSub
    rw [card_erase_of_mem ha, hC8] at hKeep
    refine ⟨hJ, hJL, hSize.trans hC8, hKeep, ?_⟩
    intro w hw t ht hwt
    rcases mem_insert.mp ht with htEq | htC
    · subst t
      exact (hBareHolder a w hw).2 ⟨z, hwt.symm, (AtMostFiveHigh.fiber_contact hz).2⟩
    · have hwH := mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp hw).1)
      have hwC : w ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 hwH
      exact (AtMostFiveHigh.fiber_private hw hwC).2.2 t (mem_of_mem_erase htC) (ne_of_mem_erase htC) hwt
  have hSlot (a : Fin 67) (ha : a ∈ C) : (P a).card + (B a).card ≤ 2 := by
    have hP2 := AtMostFiveHigh.fiber_card_le_two c.many.fourFree (hFib a ha)
    change (P a).card ≤ 2 at hP2
    have hB := hB2 a ha
    by_cases hPPos : 0 < (P a).card
    · obtain ⟨z, hz⟩ := card_pos.mp hPPos
      have hB1 : (B a).card ≤ 1 := by
        apply card_le_one.mpr
        intro v hvB w hwB
        by_contra hne
        obtain ⟨hJ, hJL, hJ8, hRetain, hAllMiss⟩ := hSwap a ha z hz
        have hvH := mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp hvB).1)
        have hwH := mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp hwB).1)
        have hvw := hMissClique hJ hJL hJ8 hRetain hvH hwH hne (hAllMiss v hvB) (hAllMiss w hwB)
        exact hBInd a hvB hwB hne hvw
      by_cases hPFull : (P a).card = 2
      · have hBZero : (B a).card = 0 := by
          by_contra hNonzero
          obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (B a).card by omega)
          obtain ⟨p, q, hpq, hPQ⟩ := card_eq_two.mp hPFull
          have hp : p ∈ P a := by rw [hPQ]; exact mem_insert_self _ _
          have hq : q ∈ P a := by rw [hPQ]; exact mem_insert_of_mem (mem_singleton_self _)
          have hwO := (mem_filter.mp hw).1
          have hwy := ne_of_mem_erase hwO
          have hwx := ne_of_mem_erase (mem_of_mem_erase hwO)
          have hwH := mem_of_mem_erase (mem_of_mem_erase hwO)
          have hpqAdj := hFib a ha hp hq hpq
          have hExists : ∃ t ∈ P a, ¬ G.Adj y t := by
            by_cases hyp : G.Adj y p
            · exact ⟨q, hq, fun hyq => (hShape.pure y hyH p hyp).2 ⟨q, hyq.symm, hpqAdj.symm⟩⟩
            · exact ⟨p, hp, hyp⟩
          obtain ⟨t, ht, hyt⟩ := hExists
          obtain ⟨hJ, hJL, hJ8, hRetain, hAllMiss⟩ := hSwap a ha t ht
          have hyJ : ∀ k ∈ insert t (C.erase a), ¬ G.Adj y k := by
            intro k hk
            rcases mem_insert.mp hk with rfl | hkC
            · exact hyt
            · exact hyMiss k (mem_of_mem_erase hkC)
          have hyw := hMissClique hJ hJL hJ8 hRetain hyH hwH hwy.symm hyJ (hAllMiss w hw)
          exact hwx (c.eight_spoke_bare_high_neighbor_unique hyH hy8 hxH hwH (bare_reverse hxy) hyw)
        omega
      · omega
    · omega
  have hCountLow := AtMostFiveHigh.induced_incidence_bound hC hCL hDomLow
  have hL55 : L.card = 55 := by simp [L, lows, card_sdiff, c.twelve]
  rw [hL55, hC8] at hCountLow
  change 2 * (55 - 8) ≤ (∑ z ∈ C, ordinaryContacts G L z) + (AtMostFiveHigh.oneContact G C W).card at hCountLow
  have hDegrees : (∑ z ∈ C, G.degree z) ≤ 104 := by
    simpa [hC8] using (sum_le_sum (s := C) (fun z _ => c.degree_le_thirteen z))
  have hPartition : (∑ z ∈ C, ordinaryContacts G L z) + (∑ w ∈ H, ordinaryContacts G C w) =
      ∑ z ∈ C, G.degree z := by
    rw [← sum_ordinary_contacts_comm C H, ← sum_add_distrib]
    exact sum_congr rfl (fun z _ => ordinary_degree_high_low_partition G H z)
  have hCrossX : ordinaryContacts G C x = 8 := by
    change (C.filter (G.Adj x)).card = 8
    rw [filter_eq_self.mpr (fun z hz => (hOld z hz).1), hC8]
  have hCrossY : ordinaryContacts G C y = 0 := by
    change (C.filter (G.Adj y)).card = 0
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun z hz => hyMiss z hz
  have hCrossPart : (∑ w ∈ O, ordinaryContacts G C w) + 8 = ∑ w ∈ H, ordinaryContacts G C w := by
    have hxE : x ∈ H := hxH
    have hyE : y ∈ H.erase x := mem_erase.mpr ⟨hxy.1.ne.symm, hyH⟩
    have h1 := sum_erase_add (H.erase x) (ordinaryContacts G C) hyE
    have h2 := sum_erase_add H (ordinaryContacts G C) hxE
    change (∑ w ∈ O, ordinaryContacts G C w) + ordinaryContacts G C y = _ at h1
    omega
  have hOtherEach (w : Fin 67) (hw : w ∈ O) :
      2 ≤ ordinaryContacts G C w + (if ordinaryContacts G C w = 1 then 1 else 0) := by
    have hPos := hMeet w hw
    split <;> omega
  have hOther := sum_le_sum hOtherEach
  rw [sum_const, smul_eq_mul, hO10, sum_add_distrib, ← sum_filter] at hOther
  simp only [sum_const, smul_eq_mul, mul_one] at hOther
  change 20 ≤ (∑ w ∈ O, ordinaryContacts G C w) + (AtMostFiveHigh.oneContact G C O).card at hOther
  have hSum := sum_le_sum hSlot
  change (∑ a ∈ C, ((AtMostFiveHigh.fiber G C W a).card + (AtMostFiveHigh.fiber G C O a).card)) ≤
    ∑ _a ∈ C, 2 at hSum
  rw [sum_add_distrib, AtMostFiveHigh.sum_fiber_sizes, AtMostFiveHigh.sum_fiber_sizes, sum_const,
    smul_eq_mul, hC8] at hSum
  omega

open Classical in
theorem Context.rank_twelve_impossible_of_eight_eights (c : Context G H) (hAlpha : G.indepNum = 12)
    (hEight : (eightSpokeHighs G H).card = 8) : False := by
  let A := eightSpokeHighs G H
  by_cases hCross : ∃ u ∈ A, ∃ v ∈ H \ A, G.Adj u v
  · obtain ⟨u, hu, v, hv, huv⟩ := hCross
    obtain ⟨I, y, hShape⟩ := c.rank_twelve_eight_cross hEight hu hv huv
    by_cases hvy : Bare G v y
    · exact c.rank_twelve_eight_impossible_of_stars hEight hu hv hShape hvy
    · have hPos : 0 < bareContacts G (I ∩ H) y := hShape.yContact
      obtain ⟨x, hx⟩ := card_pos.mp hPos
      obtain ⟨hxS, hyx⟩ := mem_filter.mp hx
      rw [hShape.selected] at hxS
      have hxA := (mem_insert.mp hxS).resolve_left (fun h => hvy (h ▸ bare_reverse hyx))
      exact c.rank_twelve_eight_impossible_of_leaf_pair hAlpha hu hv hShape hxA (bare_reverse hyx)
  · have hIso : EightSpokesIsolated G H := c.eight_eights_isolated_of_no_cross_edge hEight
      (fun u hu v hv huv => hCross ⟨u, hu, v, hv, huv⟩)
    exact c.impossible_of_isolated_six_to_eight hIso (by omega) hEight.le

theorem Context.rank_twelve_impossible_of_at_least_six_eights (c : Context G H) (hAlpha : G.indepNum = 12)
    (hSix : 6 ≤ (eightSpokeHighs G H).card) : False := by
  by_cases hSeven : (eightSpokeHighs G H).card ≤ 7
  · exact c.impossible_of_six_or_seven_eights hSix hSeven
  · by_cases hNine : 9 ≤ (eightSpokeHighs G H).card
    · exact c.impossible_of_nine_or_more_eights hNine
    · exact c.rank_twelve_impossible_of_eight_eights hAlpha (by omega)

end Erdos151.Order67.TwelveHighUpper

namespace Erdos151.Order67

open Finset SimpleGraph ElevenHighThirteen

open Classical in
theorem safe_fourteen_of_twelve_highs_of_independence_twelve_of_at_least_six_eight_spoke_highs
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 12)
    (hAlpha : G.indepNum = 12)
    (hSix : 6 ≤ (TwelveHighUpper.eightSpokeHighs G (univ.filter fun v => 6 ≤ bareDegree G v)).card) :
    ∃ S, 14 ≤ S.card ∧ Safe G S := by
  by_contra hNoSafe
  have hNo14 (S : Finset (Fin 67)) (hSafe : Safe G S) : S.card ≤ 13 := by
    by_contra! hLarge
    exact hNoSafe ⟨S, by omega, hSafe⟩
  let H := (univ : Finset (Fin 67)).filter fun v => 6 ≤ bareDegree G v
  have hH12 : H.card = 12 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hLarge
    exact hv (mem_filter.mpr ⟨mem_univ v, hLarge⟩)
  have hAlphaUpper : G.indepNum ≤ 13 := by omega
  let c : TwelveHighUpper.Context G H :=
    ⟨⟨hG, hNo14, hH12.le.trans (by decide), hLow,
      fun v _ => bare_low_spokes_le_eight hG hNo14 hLow v⟩, hH12, hAlphaUpper⟩
  exact c.rank_twelve_impossible_of_at_least_six_eights hAlpha hSix

#print axioms TwelveHighUpper.Context.rank_twelve_impossible_of_eight_eights
#print axioms safe_fourteen_of_twelve_highs_of_independence_twelve_of_at_least_six_eight_spoke_highs

end Erdos151.Order67
