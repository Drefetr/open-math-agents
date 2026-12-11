import Order67ThirteenHighTwelveNoEightNoAGradeTenMaximumSupport

/-! Local successors from an eight-spoke leaf in the exact width-nine profile. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)
open ElevenHighThirteen (effective)

private theorem widthNine_bare_symm {G : SimpleGraph (Fin 67)} {x y : Fin 67}
    (h : Bare G x y) : Bare G y x := by
  refine ⟨h.1.symm, ?_⟩
  rintro ⟨z, hzx, hzy⟩
  exact h.2 ⟨z, hzy, hzx⟩

theorem rank_twelve_no_eight_noA_width_nine_retained_p_marks_seven
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v : Fin 67}
    (hpJ : p ∈ J) (hpH : p ∈ H) (hpv : Bare G p v)
    (hLow : 6 ≤ bareContacts G (J \ H) v) :
    7 ≤ bareContacts G J v := by
  classical
  have hpBare : Bare G v p := widthNine_bare_symm hpv
  have hpHigh : 1 ≤ bareContacts G (J ∩ H) v := by
    have hpMem : p ∈ (J ∩ H).filter (Bare G v) :=
      mem_filter.mpr ⟨mem_inter.mpr ⟨hpJ, hpH⟩, hpBare⟩
    have hpos : 0 < ((J ∩ H).filter (Bare G v)).card := card_pos.mpr ⟨p, hpMem⟩
    simpa [bareContacts] using hpos
  have hPart := bareContacts_partition (G := G) (I := J) (H := H) v
  omega

open Classical in
theorem rank_twelve_no_eight_noA_width_nine_V_leaf_local_successor_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v : Fin 67}
    (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 12)
    (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7) (hpH : p ∈ H)
    (hpv : Bare G p v) :
    ∃ J : Finset (Fin 67), ∃ m : ℕ,
      G.IsIndepSet J ∧ OrdinaryLocal G J ∧ EnlargementChain (ManyHigh.bareRow G v) J m ∧
      J.card = 8 + m ∧ m ≤ 4 ∧ (J ∩ H).card ≤ 1 + 2 * m ∧
      1 ≤ m ∧ 7 - m ≤ bareContacts G (J \ H) v ∧ v ∉ J := by
  let B := ManyHigh.bareRow G v
  have hBInd : G.IsIndepSet B := TwelveHighUpper.bare_row_independent v
  have hBCard : B.card = 8 := (TwelveHighUpper.bare_row_card (G := G) v).trans hv8
  have hpv' : Bare G v p := ⟨hpv.1.symm, by
    rintro ⟨w, hwv, hwp⟩
    exact hpv.2 ⟨w, hwp, hwv⟩⟩
  have hpB : p ∈ B := mem_filter.mpr ⟨mem_univ _, hpv'⟩
  have hBHighCard : (B ∩ H).card = 1 := by
    have hCut := (bare_row_cut (G := G) (H := H) v).1
    change (B ∩ H).card + spokes G H v = bareDegree G v at hCut
    omega
  have hLowCard : (B \ H).card = 7 := by
    have h := card_sdiff_add_card_inter B H
    change (B \ H).card + (B ∩ H).card = B.card at h
    rw [hBHighCard, hBCard] at h
    omega
  have hNonlocal := rank_twelve_no_eight_noA_eight_spoke_bare_row_not_local ctx hv8
  obtain ⟨J, m, hJ, hLocal, hOrdChain⟩ :=
    exists_ordinary_local_after_enlargements hBInd
  have hChain : EnlargementChain B J m := hOrdChain
  have hBounds := enlargement_chain_bounds hChain
  have hJCard : J.card = 8 + m := by rw [hBounds.1, hBCard]
  have hm : m ≤ 4 := by
    have hJMax : J.card ≤ G.indepNum := hJ.card_le_indepNum
    omega
  have hmPos : 1 ≤ m := by
    cases hChain with
    | refl => exact (hNonlocal hLocal).elim
    | step _ _ _ => omega
  have hHigh : (J ∩ H).card ≤ 1 + 2 * m := by
    have hCount := enlargement_chain_high_count (H := H) hChain
    have hNoLost : (J ∩ H).card ≤ (B ∩ H).card + 2 * m := by omega
    rw [hBHighCard] at hNoLost
    exact hNoLost
  have hRetained : 7 - m ≤ bareContacts G (J \ H) v := by
    let T := (B \ H) ∩ J
    have hLostLow : ((B \ H) \ J).card ≤ m := by
      apply le_trans (card_le_card ?_) hBounds.2.1
      intro x hx
      rcases mem_sdiff.mp hx with ⟨hxLow, hxJ⟩
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hxLow).1, hxJ⟩
    have hCardT : T.card + ((B \ H) \ J).card = 7 := by
      have h := card_sdiff_add_card_inter (B \ H) J
      dsimp [T]
      rw [hLowCard] at h
      omega
    have hTsub : T ⊆ (J \ H).filter (Bare G v) := by
      intro x hx
      have hxPair := mem_inter.mp hx
      have hxLow := mem_sdiff.mp hxPair.1
      have hxBare := (mem_filter.mp hxLow.1).2
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxPair.2, hxLow.2⟩, hxBare⟩
    have hTContacts : T.card ≤ bareContacts G (J \ H) v := by
      have h := card_le_card hTsub
      change T.card ≤ bareContacts G (J \ H) v at h
      exact h
    omega
  have hvNotJ : v ∉ J := by
    exact TwelveHighUpper.omitted_of_positive_low_contacts hJ
      (by omega : 0 < bareContacts G (J \ H) v)
  exact ⟨J, m, hJ, hLocal, hChain, hJCard, hm, hHigh, hmPos, hRetained, hvNotJ⟩

open Classical in
theorem rank_twelve_no_eight_noA_width_nine_V_local_nine_terminal_impossible
    {G : SimpleGraph (Fin 67)} {H J Y : Finset (Fin 67)} {p d₁ d₂ v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hJ : G.IsIndepSet J)
    (hLocal : OrdinaryLocal G J) (hJ9 : J.card = 9)
    (hHighSet : J ∩ H = {p, d₁, d₂})
    (hpH : p ∈ H) (hd₁H : d₁ ∈ H) (hd₂H : d₂ ∈ H)
    (hp10 : bareDegree G p = 10) (hd₁9 : bareDegree G d₁ = 9)
    (hd₂9 : bareDegree G d₂ = 9)
    (hpJ : p ∈ J) (hd₁J : d₁ ∈ J) (hd₂J : d₂ ∈ J)
    (hpNe : p ≠ d₁) (hpNe₂ : p ≠ d₂) (hdNe : d₁ ≠ d₂)
    (hvNotJ : v ∉ J) (hvNotY : v ∉ Y) (hMarked : 6 ≤ bareContacts G J v)
    (hYcard : Y.card = 3) (hYsub : Y ⊆ H)
    (hYedges : ∀ y ∈ Y, Bare G p y ∧ Bare G d₁ y ∧ Bare G d₂ y) : False := by
  have hYout : Y ⊆ univ \ J := by
    intro y hy
    have hpY := (hYedges y hy).1
    have hyJ : y ∉ J := by
      intro hyJ
      exact hJ hpJ hyJ hpY.1.ne hpY.1
    exact mem_sdiff.mpr ⟨mem_univ _, hyJ⟩
  have hYContacts (y : Fin 67) (hy : y ∈ Y) : 3 ≤ bareContacts G J y := by
    have hpy := widthNine_bare_symm (hYedges y hy).1
    have hd₁y := widthNine_bare_symm (hYedges y hy).2.1
    have hd₂y := widthNine_bare_symm (hYedges y hy).2.2
    have hSub : ({p, d₁, d₂} : Finset (Fin 67)) ⊆ J.filter (Bare G y) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hpJ, hpy⟩
      · exact mem_filter.mpr ⟨hd₁J, hd₁y⟩
      · exact mem_filter.mpr ⟨hd₂J, hd₂y⟩
    have h := card_le_card hSub
    have hTriple : ({p, d₁, d₂} : Finset (Fin 67)).card = 3 := by
      simp [hpNe, hpNe₂, hdNe]
    rw [hTriple] at h
    change 3 ≤ bareContacts G J y
    exact h
  have hExV : 4 ≤ bareContacts G J v - 2 := by omega
  have hExY : Y.card ≤ ∑ y ∈ Y, (bareContacts G J y - 2) := by
    calc
      Y.card = ∑ _y ∈ Y, (1 : ℕ) := by simp
      _ ≤ ∑ y ∈ Y, (bareContacts G J y - 2) := sum_le_sum (fun y hy => by
        have := hYContacts y hy
        omega)
  have hExSet : 7 ≤ ∑ x ∈ insert v Y, (bareContacts G J x - 2) := by
    rw [sum_insert hvNotY]
    rw [hYcard] at hExY
    omega
  have hAllEx : 7 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have hSub := sum_le_sum_of_subset_of_nonneg (s := insert v Y) (t := univ \ J)
      (f := fun x => bareContacts G J x - 2)
      (by
        intro x hx
        rcases mem_insert.mp hx with rfl | hxY
        · exact mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩
        · exact hYout hxY)
      (by intros; exact Nat.zero_le _)
    exact hExSet.trans hSub
  have hFloor : 52 ≤ effective G J :=
    effective_floor_at_local_nine ctx.fourFree ctx.no14 hJ hLocal hJ9
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hLowCard : (J \ H).card = 6 := by
    have h := card_sdiff_add_card_inter J H
    have hHighCard : (J ∩ H).card = 3 := by
      rw [hHighSet]
      simp [hpNe, hpNe₂, hdNe]
    omega
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 30 := by
    have h := sum_le_sum (s := J \ H) (fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const, smul_eq_mul, hLowCard] at h
    omega
  have hHighSum : (∑ x ∈ J ∩ H, bareDegree G x) = 28 := by
    rw [hHighSet]
    simp [hp10, hd₁9, hd₂9, hpNe, hpNe₂, hdNe]
  have hSplit := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ J ∩ H, bareDegree G x) = _ at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 58 := by omega
  omega

open Classical in
theorem rank_twelve_no_eight_noA_width_nine_exact_crossing_geometry
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 3)
    (hWidth : (I ∩ H).card = 9) (hpH : p ∈ H) (hp10 : bareDegree G p = 10) :
    let X := I ∩ H
    let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
    let Y := H \ X
    (∀ v ∈ Z, Bare G p v) ∧
      (∀ d ∈ X, spokes G H d = 6 → ∀ q ∈ Y.erase p, Bare G d q) := by
  intro X Z Y
  have hTypes := rank_twelve_no_eight_noA_width_nine_exact_selected_types
    ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10
  obtain ⟨_, hCCard, hpYEdges⟩ := rank_twelve_no_eight_noA_width_nine_grade_ten_exact_hub_neighbors
    ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10
  let C := X.filter (Bare G p)
  have hZCard : Z.card = 3 := hTypes.1
  have hYCard : Y.card = 4 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hH, hWidth] at h
    simpa [Y] using h
  have hpNotX : p ∉ X := by
    intro hpX
    have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
    have hSel := hBudget.2.2 (by simpa [X, hWidth])
    have := hSel p hpX
    omega
  have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hRCard : (Y.erase p).card = 3 := by rw [card_erase_of_mem hpY, hYCard]
  have hRowCount (x : Fin 67) (hx : x ∈ X) :
      (H.filter (Bare G x)).card + spokes G H x = bareDegree G x := by
    have hCut := (bare_row_cut (G := G) (H := H) x).1
    have hSet : H.filter (Bare G x) = ManyHigh.bareRow G x ∩ H := by
      ext y
      simp [ManyHigh.bareRow, and_comm]
    rw [hSet]
    exact hCut
  have hRowSubY (x : Fin 67) (hx : x ∈ X) : H.filter (Bare G x) ⊆ Y := by
    intro y hy
    have hyH := (mem_filter.mp hy).1
    have hAdj := (mem_filter.mp hy).2.1
    have hyNotX : y ∉ X := by
      intro hyX
      exact hI (mem_inter.mp hx).1 (mem_inter.mp hyX).1 hAdj.ne hAdj
    exact mem_sdiff.mpr ⟨hyH, hyNotX⟩
  have hDNotC (d : Fin 67) (hd : d ∈ X) (hd6 : spokes G H d = 6) : d ∉ C := by
    intro hdC
    have hpd := (mem_filter.mp hdC).2
    have hb := hTypes.2.2.2.2.1 d hd hd6
    have hDCount : (H.filter (Bare G d)).card = 3 := by
      have hc := hRowCount d hd
      omega
    have hSmall : H.filter (Bare G d) ⊆ {p} := by
      intro y hy
      have hyY := hRowSubY d hd hy
      by_cases hyp : y = p
      · simp [hyp]
      · have hyR : y ∈ Y.erase p := mem_erase.mpr ⟨hyp, hyY⟩
        have hpy := hpYEdges y hyR
        have hdy := (mem_filter.mp hy).2
        exact False.elim (hpy.2 ⟨d, hpd.1.symm, hdy.1⟩)
    have hSmallCard := card_le_card hSmall
    simp at hSmallCard
    omega
  have hCsubZ : C ⊆ Z := by
    intro x hxC
    have hx := (mem_filter.mp hxC).1
    have hxH := (mem_inter.mp hx).2
    have hpx := (mem_filter.mp hxC).2
    have hcge := hTypes.2.2.2.2.2.2.2 x hx
    by_cases hc6 : spokes G H x = 6
    · exact False.elim (hDNotC x hx hc6 (mem_filter.mpr ⟨hx, hpx⟩))
    · have hxSp := hSp x hxH
      have hc7 : spokes G H x = 7 := by omega
      by_cases hxZ : x ∈ Z
      · exact hxZ
      · have hb7 := hTypes.2.2.2.2.2.1 x hx hc7 hxZ
        have hZero : (H.filter (Bare G x)).card = 0 := by
          have h := hRowCount x hx
          omega
        have hpxSymm := widthNine_bare_symm hpx
        have hPos : 0 < (H.filter (Bare G x)).card :=
          card_pos.mpr ⟨p, mem_filter.mpr ⟨hpH, hpxSymm⟩⟩
        omega
  have hCeqZ : C = Z := by
    apply eq_of_subset_of_card_le hCsubZ
    rw [hCCard, hZCard]
  have hDNotP (d : Fin 67) (hd : d ∈ X) (hd6 : spokes G H d = 6) :
      ¬ Bare G p d := by
    intro hpd
    have hdZ : d ∈ Z := hCeqZ ▸ mem_filter.mpr ⟨hd, hpd⟩
    have : spokes G H d = 7 := (mem_filter.mp hdZ).2.2
    omega
  constructor
  · intro v hv
    have hvC : v ∈ C := hCeqZ ▸ hv
    exact (mem_filter.mp hvC).2
  · intro d hd hd6 q hq
    have hDCount : (H.filter (Bare G d)).card = 3 := by
      have hb := hTypes.2.2.2.2.1 d hd hd6
      have hc := hRowCount d hd
      omega
    have hDsubR : H.filter (Bare G d) ⊆ Y.erase p := by
      intro y hy
      have hyY := hRowSubY d hd hy
      have hyNotP : y ≠ p := by
        intro he
        subst y
        exact hDNotP d hd hd6 (widthNine_bare_symm (mem_filter.mp hy).2)
      exact mem_erase.mpr ⟨hyNotP, hyY⟩
    have hDset : H.filter (Bare G d) = Y.erase p := by
      apply eq_of_subset_of_card_le hDsubR
      rw [hDCount, hRCard]
    exact (mem_filter.mp (hDset.symm ▸ hq)).2

open Classical in
theorem rank_twelve_no_eight_noA_width_nine_omitted_grade_and_V_rows
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 3)
    (hWidth : (I ∩ H).card = 9) (hpH : p ∈ H) (hp10 : bareDegree G p = 10) :
    let X := I ∩ H
    let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
    let Y := H \ X
    let D := X.filter (fun v => spokes G H v = 6)
    (∀ q ∈ Y.erase p, bareDegree G q ≤ 9 ∧ H.filter (Bare G q) = insert p D) ∧
      (∀ v ∈ Z, Bare G p v ∧ H.filter (Bare G v) = {p}) := by
  intro X Z Y D
  have hTypes := rank_twelve_no_eight_noA_width_nine_exact_selected_types
    ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10
  obtain ⟨_, _, hpYEdges⟩ := rank_twelve_no_eight_noA_width_nine_grade_ten_exact_hub_neighbors
    ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10
  obtain ⟨hVEdges, hDEdges⟩ := rank_twelve_no_eight_noA_width_nine_exact_crossing_geometry
    ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10
  have hDCard : D.card = 2 := hTypes.2.2.1
  have hDsub : D ⊆ X := filter_subset _ _
  have hZsub : Z ⊆ X := filter_subset _ _
  have hpNotX : p ∉ X := by
    intro hpX
    have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
    have hSelected := hBudget.2.2 (by simpa [X, hWidth])
    have := hSelected p hpX
    omega
  have hRowCount (x : Fin 67) :
      (H.filter (Bare G x)).card + spokes G H x = bareDegree G x := by
    have hCut := (bare_row_cut (G := G) (H := H) x).1
    have hSet : H.filter (Bare G x) = ManyHigh.bareRow G x ∩ H := by
      ext y
      simp [ManyHigh.bareRow, and_comm]
    rw [hSet]
    exact hCut
  have hYCard : Y.card = 4 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hH, hWidth] at h
    simpa [Y] using h
  have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hRCard : (Y.erase p).card = 3 := by rw [card_erase_of_mem hpY, hYCard]
  have hDset (q : Fin 67) (hq : q ∈ Y.erase p) :
      H.filter (Bare G q) = insert p D := by
    have hBarePQ := hpYEdges q hq
    have hSub : H.filter (Bare G q) ⊆ insert p D := by
      intro w hw
      have hwH := (mem_filter.mp hw).1
      have hqw := (mem_filter.mp hw).2
      by_cases hwP : w = p
      · subst w
        exact mem_insert_self p D
      · by_cases hwX : w ∈ X
        · have hw6 : spokes G H w = 6 := by
            have hcge := hTypes.2.2.2.2.2.2.2 w hwX
            have hwSp := hSp w (mem_inter.mp hwX).2
            have hwZ : w ∉ Z := by
              intro hwZ
              have hwp := hVEdges w hwZ
              exact hBarePQ.2 ⟨w, hwp.1.symm, hqw.1.symm⟩
            by_cases hw6 : spokes G H w = 6
            · exact hw6
            · have hw7 : spokes G H w = 7 := by omega
              have hb7 := hTypes.2.2.2.2.2.1 w hwX hw7 hwZ
              have hZero : (H.filter (Bare G w)).card = 0 := by
                have h := hRowCount w
                omega
              have hwq : Bare G w q := widthNine_bare_symm hqw
              have hPos : 0 < (H.filter (Bare G w)).card :=
                card_pos.mpr ⟨q, mem_filter.mpr ⟨(mem_sdiff.mp (mem_erase.mp hq).2).1, hwq⟩⟩
              omega
          exact mem_insert_of_mem (mem_filter.mpr ⟨hwX, hw6⟩)
        · have hwY : w ∈ Y := mem_sdiff.mpr ⟨hwH, hwX⟩
          have hwqne : w ≠ q := by
            intro he
            subst w
            exact G.irrefl hqw.1
          have hwR : w ∈ Y.erase p := mem_erase.mpr ⟨hwP, hwY⟩
          have hBarePW := hpYEdges w hwR
          exact False.elim (hBarePQ.2 ⟨w, hBarePW.1.symm, hqw.1.symm⟩)
    have hDedges : D ⊆ H.filter (Bare G q) := by
      intro d hd
      have hdX := hDsub hd
      have hd6 := (mem_filter.mp hd).2
      have hdq := hDEdges d hdX hd6 q hq
      exact mem_filter.mpr ⟨(mem_inter.mp hdX).2, widthNine_bare_symm hdq⟩
    have hPedge : p ∈ H.filter (Bare G q) := by
      exact mem_filter.mpr ⟨hpH, widthNine_bare_symm hBarePQ⟩
    have hSet : insert p D ⊆ H.filter (Bare G q) := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hwD
      · exact hPedge
      · exact hDedges hwD
    exact Finset.Subset.antisymm hSub hSet
  have hOmittedGrade : ∀ q ∈ Y.erase p, bareDegree G q ≤ 9 := by
    intro q hq
    have hSet := hDset q hq
    have hCard : (H.filter (Bare G q)).card = 3 := by
      rw [hSet]
      have hpNotD : p ∉ D := by
        intro hpD
        exact hpNotX (hDsub hpD)
      simp [hDCard, hpNotD]
    have hRow := hRowCount q
    have hqH : q ∈ H := (mem_sdiff.mp (mem_erase.mp hq).2).1
    have hqSp := hSp q hqH
    by_contra! h10
    have hEq10 : bareDegree G q = 10 := by
      have hGrade := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hqH
      omega
    have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hqH hEq10
    omega
  constructor
  · intro q hq
    exact ⟨hOmittedGrade q hq, hDset q hq⟩
  · intro v hv
    have hBpv := hVEdges v hv
    have hRowV : (H.filter (Bare G v)).card = 1 := by
      have h := hRowCount v
      have hv8 := (mem_filter.mp hv).2.1
      have hv7 := (mem_filter.mp hv).2.2
      omega
    have hSetV : H.filter (Bare G v) = {p} := by
      have hpV : p ∈ H.filter (Bare G v) :=
        mem_filter.mpr ⟨hpH, widthNine_bare_symm hBpv⟩
      have hCardEq := Finset.card_eq_one.mp hRowV
      obtain ⟨q, hq⟩ := hCardEq
      have hqp : q = p := by
        have : p ∈ ({q} : Finset (Fin 67)) := by simpa [← hq] using hpV
        exact (Finset.mem_singleton.mp this).symm
      simpa [hqp] using hq
    exact ⟨hBpv, hSetV⟩

open Classical in
theorem rank_twelve_no_eight_noA_width_nine_retained_p_high_classification
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 3)
    (hWidth : (I ∩ H).card = 9) (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hJInd : G.IsIndepSet J) (hpJ : p ∈ J) :
    ∀ x ∈ J ∩ H,
      x = p ∨ x ∈ (I ∩ H).filter (fun y => spokes G H y = 6) ∨ bareDegree G x = 7 := by
  let X := I ∩ H
  let Z := X.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)
  let Y := H \ X
  let D := X.filter (fun x => spokes G H x = 6)
  intro x hx
  have hTypes := rank_twelve_no_eight_noA_width_nine_exact_selected_types
    ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10
  have hRows := rank_twelve_no_eight_noA_width_nine_omitted_grade_and_V_rows
    ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10
  by_cases hxp : x = p
  · exact Or.inl hxp
  · have hxJ : x ∈ J := (mem_inter.mp hx).1
    have hxH : x ∈ H := (mem_inter.mp hx).2
    by_cases hxX : x ∈ X
    · by_cases hxZ : x ∈ Z
      · have hpx := hRows.2 x hxZ
        exact False.elim (hJInd hpJ hxJ (Ne.symm hxp) hpx.1.1)
      · by_cases hx6 : spokes G H x = 6
        · exact Or.inr (Or.inl (mem_filter.mpr ⟨hxX, hx6⟩))
        · have hcge := hTypes.2.2.2.2.2.2.2 x hxX
          have hcmax := hSp x hxH
          have hx7 : spokes G H x = 7 := by omega
          have hb7 := hTypes.2.2.2.2.2.1 x hxX hx7 hxZ
          exact Or.inr (Or.inr hb7)
    · have hxY : x ∈ Y := mem_sdiff.mpr ⟨hxH, hxX⟩
      have hxErase : x ∈ Y.erase p := mem_erase.mpr ⟨hxp, hxY⟩
      have hrow := (hRows.1 x hxErase).2
      have hpRow : p ∈ H.filter (Bare G x) := by
        rw [hrow]
        exact mem_insert_self p D
      have hpx : Bare G p x := widthNine_bare_symm (mem_filter.mp hpRow).2
      exact False.elim (hJInd hpJ hxJ (Ne.symm hxp) hpx.1)

/-- A one-step local successor cannot drop the unique high vertex of an eight-spoke row. -/
theorem rank_twelve_no_eight_noA_width_nine_p_dropped_local_nine_impossible
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7)
    (hpH : p ∈ H) (hpv : Bare G p v)
    (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ9 : J.card = 9)
    (hChain : EnlargementChain (ManyHigh.bareRow G v) J 1)
    (hpNotJ : p ∉ J) (hvNotJ : v ∉ J) : False := by
  classical
  let B := ManyHigh.bareRow G v
  let X := J ∩ H
  have hpBare : Bare G v p := widthNine_bare_symm hpv
  have hpB : p ∈ B := mem_filter.mpr ⟨mem_univ _, hpBare⟩
  have hBcard : B.card = 8 := (TwelveHighUpper.bare_row_card (G := G) v).trans hv8
  have hBhigh : (B ∩ H).card = 1 := by
    have hcut := (bare_row_cut (G := G) (H := H) v).1
    change (B ∩ H).card + spokes G H v = bareDegree G v at hcut
    omega
  have hBhighSet : B ∩ H = {p} := by
    have hpMem : p ∈ B ∩ H := mem_inter.mpr ⟨hpB, hpH⟩
    have hEq := Finset.card_eq_one.mp hBhigh
    obtain ⟨q, hq⟩ := hEq
    have hqp : q = p := by
      have : p ∈ ({q} : Finset (Fin 67)) := by simpa [← hq] using hpMem
      exact (Finset.mem_singleton.mp this).symm
    simpa [hqp] using hq
  have hNew : (J \ B).card ≤ 2 := by
    obtain ⟨hCard, hLoss, hNew⟩ := enlargement_chain_bounds hChain
    omega
  have hXle : X.card ≤ 2 := by
    have hXsub : X ⊆ J \ B := by
      intro x hx
      have hxJ := (mem_inter.mp hx).1
      have hxH := (mem_inter.mp hx).2
      have hxB : x ∉ B := by
        intro hxB
        have hxHigh : x ∈ B ∩ H := mem_inter.mpr ⟨hxB, hxH⟩
        rw [hBhighSet] at hxHigh
        have hxp := Finset.mem_singleton.mp hxHigh
        subst x
        exact hpNotJ hxJ
      exact mem_sdiff.mpr ⟨hxJ, hxB⟩
    exact (card_le_card hXsub).trans hNew
  have hHighGrade : ∀ x ∈ X, bareDegree G x ≤ 10 := by
    intro x hx
    exact rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp (mem_inter.mp hx).2
  have hHighSum : (∑ x ∈ X, bareDegree G x) ≤ 10 * X.card := by
    have h := sum_le_sum (s := X) hHighGrade
    rw [sum_const, smul_eq_mul] at h
    simpa [Nat.mul_comm] using h
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    have h := sum_le_sum (s := J \ H)
      (fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const, smul_eq_mul] at h
    simpa [Nat.mul_comm] using h
  have hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 55 := by
    have hSplit := sum_sdiff (f := bareDegree G) (show X ⊆ J from inter_subset_left)
    change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ X, bareDegree G x) = _ at hSplit
    rw [sdiff_inter_self_left] at hSplit
    have hCard : (J \ H).card + X.card = J.card := card_sdiff_add_card_inter J H
    omega
  have hFloor : 52 ≤ effective G J :=
    effective_floor_at_local_nine ctx.fourFree ctx.no14 hJInd hLocal hJ9
  have hRaw := bareDegree_sum_eq_effective_add_excess hJInd
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hEx : 4 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have hOne := single_le_sum (s := univ \ J)
      (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩)
    have hContacts : 6 ≤ bareContacts G J v := by
      let T := (B \ H) ∩ J
      obtain ⟨_, hLoss, _⟩ := enlargement_chain_bounds hChain
      have hLossB : (B \ J).card ≤ 1 := by simpa [B] using hLoss
      have hLossLow : ((B \ H) \ J).card = 0 := by
        have hNo : ((B \ H) \ J) ⊆ (∅ : Finset (Fin 67)) := by
          intro x hx
          have hpLost : p ∈ B \ J := mem_sdiff.mpr ⟨hpB, hpNotJ⟩
          have hxLost : x ∈ B \ J := by
            have hxB := (mem_sdiff.mp (mem_sdiff.mp hx).1).1
            have hxNotJ := (mem_sdiff.mp hx).2
            exact mem_sdiff.mpr ⟨hxB, hxNotJ⟩
          have hxNotH := (mem_sdiff.mp (mem_sdiff.mp hx).1).2
          have hne : x ≠ p := by
            intro he
            subst x
            exact hxNotH hpH
          have hsub : ({p, x} : Finset (Fin 67)) ⊆ B \ J := by
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact hpLost
            · exact hxLost
          have hcard := card_le_card hsub
          have hpaircard : ({p, x} : Finset (Fin 67)).card = 2 := by
            have hne' : p ≠ x := Ne.symm hne
            simp [hne']
          rw [hpaircard] at hcard
          omega
        rw [Finset.subset_empty.mp hNo]
        simp
      have hLow : (B \ H).card = 7 := by
        have h := card_sdiff_add_card_inter B H
        rw [hBhigh, hBcard] at h
        omega
      have hCardT : T.card = 7 := by
        have h := card_sdiff_add_card_inter (B \ H) J
        rw [hLow] at h
        simpa [T, hLossLow] using h
      have hTsub : T ⊆ J.filter (Bare G v) := by
        intro x hx
        have hpair := mem_inter.mp hx
        have hlow := mem_sdiff.mp hpair.1
        have hbare := (mem_filter.mp hlow.1).2
        exact mem_filter.mpr ⟨hpair.2, hbare⟩
      have hT : T.card ≤ bareContacts G J v := by
        have h := card_le_card hTsub
        change T.card ≤ bareContacts G J v at h
        exact h
      omega
    omega
  omega

/-- The retained-p local-nine branch is impossible when its two added highs are the
two selected six-spoke grade-nine hubs. The crossing theorem supplies all three
omitted contacts needed by the local excess count. -/
theorem rank_twelve_no_eight_noA_width_nine_V_local_nine_selected_D_impossible
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {p v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 3)
    (hWidth : (I ∩ H).card = 9) (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hvZ : v ∈ (I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7))
    (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ9 : J.card = 9)
    (hHighSet : J ∩ H = insert p ((I ∩ H).filter (fun x => spokes G H x = 6)))
    (hvNotJ : v ∉ J)
    (hMarked : 6 ≤ bareContacts G J v) : False := by
  classical
  let X := I ∩ H
  let Z := X.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)
  let Y := H \ X
  let D := X.filter (fun x => spokes G H x = 6)
  have hTypes := rank_twelve_no_eight_noA_width_nine_exact_selected_types
    ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10
  have hRows := rank_twelve_no_eight_noA_width_nine_omitted_grade_and_V_rows
    ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10
  have hDCard : D.card = 2 := by simpa [D, X] using hTypes.2.2.1
  obtain ⟨d₁, d₂, hdNe, hDpair⟩ := Finset.card_eq_two.mp hDCard
  have hDsub : D ⊆ X := filter_subset _ _
  have hd₁D : d₁ ∈ D := by rw [hDpair]; simp
  have hd₂D : d₂ ∈ D := by rw [hDpair]; simp [hdNe]
  have hd₁X : d₁ ∈ X := hDsub hd₁D
  have hd₂X : d₂ ∈ X := hDsub hd₂D
  have hd₁H : d₁ ∈ H := (mem_inter.mp hd₁X).2
  have hd₂H : d₂ ∈ H := (mem_inter.mp hd₂X).2
  have hd₁9 : bareDegree G d₁ = 9 := by
    exact hTypes.2.2.2.2.1 d₁ hd₁X (mem_filter.mp hd₁D).2
  have hd₂9 : bareDegree G d₂ = 9 := by
    exact hTypes.2.2.2.2.1 d₂ hd₂X (mem_filter.mp hd₂D).2
  have hpNotX : p ∉ X := by
    intro hpX
    have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
    have hSelected := hBudget.2.2 (by simpa [X, hWidth])
    have := hSelected p hpX
    omega
  have hvNotY : v ∉ Y.erase p := by
    intro hvY
    have hvNotX : v ∉ X := (mem_sdiff.mp (mem_erase.mp hvY).2).2
    exact hvNotX (mem_filter.mp hvZ).1
  have hpNe₁ : p ≠ d₁ := by
    intro he
    subst d₁
    exact hpNotX hd₁X
  have hpNe₂ : p ≠ d₂ := by
    intro he
    subst d₂
    exact hpNotX hd₂X
  have hHighSet' : J ∩ H = {p, d₁, d₂} := by
    have hHighSetD : J ∩ H = insert p D := by simpa [X, D] using hHighSet
    rw [hHighSetD, hDpair]
  have hpJ' : p ∈ J ∩ H := by rw [hHighSet']; simp
  have hd₁J : d₁ ∈ J := by
    have : d₁ ∈ J ∩ H := by rw [hHighSet']; simp [hpNe₁, hpNe₂, hdNe]
    exact (mem_inter.mp this).1
  have hd₂J : d₂ ∈ J := by
    have : d₂ ∈ J ∩ H := by rw [hHighSet']; simp [hpNe₁, hpNe₂, hdNe]
    exact (mem_inter.mp this).1
  have hYCard : ((Y.erase p).card) = 3 := by
    have hY : Y.card = 4 := by
      have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
      rw [hH, hWidth] at h
      simpa [Y] using h
    have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hpNotX⟩
    rw [card_erase_of_mem hpY, hY]
  have hYsub : Y.erase p ⊆ H := by
    intro y hy
    exact (mem_sdiff.mp ((mem_erase.mp hy).2)).1
  have hYedges : ∀ y ∈ Y.erase p,
      Bare G p y ∧ Bare G d₁ y ∧ Bare G d₂ y := by
    intro y hy
    have hRow := hRows.1 y hy |>.2
    have hpRow : p ∈ H.filter (Bare G y) := by rw [hRow]; exact mem_insert_self p D
    have hd₁Row : d₁ ∈ H.filter (Bare G y) := by
      rw [hRow]
      exact mem_insert_of_mem hd₁D
    have hd₂Row : d₂ ∈ H.filter (Bare G y) := by
      rw [hRow]
      exact mem_insert_of_mem hd₂D
    exact ⟨widthNine_bare_symm (mem_filter.mp hpRow).2,
      widthNine_bare_symm (mem_filter.mp hd₁Row).2,
      widthNine_bare_symm (mem_filter.mp hd₂Row).2⟩
  exact rank_twelve_no_eight_noA_width_nine_V_local_nine_terminal_impossible
    ctx hH hJInd hLocal hJ9 hHighSet' (mem_inter.mp hpJ').2 hd₁H hd₂H hp10 hd₁9 hd₂9
    (mem_inter.mp hpJ').1 hd₁J hd₂J hpNe₁ hpNe₂ hdNe hvNotJ hvNotY hMarked hYCard hYsub hYedges

/-- A raw sum cap of 56 is incompatible with a local nine-set having a
seven-contact outside center. -/
theorem rank_twelve_no_eight_noA_width_nine_raw_cap_local_nine_impossible
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hJInd : G.IsIndepSet J)
    (hLocal : OrdinaryLocal G J) (hJ9 : J.card = 9) (hvNotJ : v ∉ J)
    (hMarked : 7 ≤ bareContacts G J v)
    (hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 56) : False := by
  have hFloor : 52 ≤ effective G J :=
    effective_floor_at_local_nine ctx.fourFree ctx.no14 hJInd hLocal hJ9
  have hRaw := bareDegree_sum_eq_effective_add_excess hJInd
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hEx : 5 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have hOne := single_le_sum (s := univ \ J)
      (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩)
    omega
  omega

/-- A local nine-set with at most two high points cannot contain a seven-contact
outside center under the order-67 floor. -/
theorem rank_twelve_no_eight_noA_width_nine_small_high_local_nine_impossible
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ9 : J.card = 9)
    (hWidth : (J ∩ H).card ≤ 2) (hvNotJ : v ∉ J)
    (hMarked : 7 ≤ bareContacts G J v) : False := by
  have hHighGrade : ∀ x ∈ J ∩ H, bareDegree G x ≤ 10 := by
    intro x hx
    exact rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp (mem_inter.mp hx).2
  have hHighSum : (∑ x ∈ J ∩ H, bareDegree G x) ≤ 10 * (J ∩ H).card := by
    have h := sum_le_sum (s := J ∩ H) hHighGrade
    rw [sum_const, smul_eq_mul] at h
    simpa [Nat.mul_comm] using h
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    have h := sum_le_sum (s := J \ H)
      (fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const, smul_eq_mul] at h
    simpa [Nat.mul_comm] using h
  have hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 55 := by
    have hSplit := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
    change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ J ∩ H, bareDegree G x) = _ at hSplit
    rw [sdiff_inter_self_left] at hSplit
    have hCard : (J \ H).card + (J ∩ H).card = J.card := by
      simpa using card_sdiff_add_card_inter J H
    rw [hJ9] at hCard
    omega
  have hFloor : 52 ≤ effective G J :=
    effective_floor_at_local_nine ctx.fourFree ctx.no14 hJInd hLocal hJ9
  have hRaw := bareDegree_sum_eq_effective_add_excess hJInd
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hEx : 5 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have hOne := single_le_sum (s := univ \ J)
      (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩)
    omega
  omega

/-- A three-high local nine-set whose high-degree sum is at most 26 has raw
degree sum at most 56, so a seven-contact outside center is impossible. -/
theorem rank_twelve_no_eight_noA_width_nine_three_high_sum26_local_nine_impossible
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hJInd : G.IsIndepSet J)
    (hLocal : OrdinaryLocal G J) (hJ9 : J.card = 9)
    (hHighCard : (J ∩ H).card = 3)
    (hHighSum : (∑ x ∈ J ∩ H, bareDegree G x) ≤ 26)
    (hvNotJ : v ∉ J) (hMarked : 7 ≤ bareContacts G J v) : False := by
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 30 := by
    have h := sum_le_sum (s := J \ H)
      (fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const, smul_eq_mul] at h
    have hPart : (J \ H).card + (J ∩ H).card = J.card := by
      simpa using card_sdiff_add_card_inter J H
    rw [hJ9, hHighCard] at hPart
    omega
  have hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 56 := by
    have hSplit := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
    change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ J ∩ H, bareDegree G x) = _ at hSplit
    rw [sdiff_inter_self_left] at hSplit
    omega
  exact rank_twelve_no_eight_noA_width_nine_raw_cap_local_nine_impossible
    ctx hJInd hLocal hJ9 hvNotJ hMarked hRawUpper

/-- The retained-p width-three case with at most one six-spoke grade-nine
high has high-degree sum at most 26 once the other highs have grade seven. -/
theorem rank_twelve_no_eight_noA_width_nine_high_sum26_from_types
    {G : SimpleGraph (Fin 67)} {H J D : Finset (Fin 67)} {p : Fin 67}
    (hSCard : (J ∩ H).card = 3) (hpS : p ∈ J ∩ H)
    (hp10 : bareDegree G p = 10) (hpNotD : p ∉ D)
    (hDCard : ((J ∩ H).filter (fun x => x ∈ D)).card ≤ 1)
    (hDGrade : ∀ x ∈ J ∩ H, x ∈ D → bareDegree G x = 9)
    (hClass : ∀ x ∈ J ∩ H, x = p ∨ x ∈ D ∨ bareDegree G x = 7) :
    (∑ x ∈ J ∩ H, bareDegree G x) ≤ 26 := by
  classical
  let S := J ∩ H
  have hPoint : ∀ x ∈ S,
      bareDegree G x ≤ 7 + (if x = p then 3 else 0) + (if x ∈ D then 2 else 0) := by
    intro x hx
    rcases hClass x hx with rfl | hxD | hx7
    · simp [hp10, hpNotD]
    · have hxNe : x ≠ p := by
        intro he
        subst x
        exact hpNotD hxD
      simp [hxNe, hxD, hDGrade x hx hxD]
    · have hxNe : x ≠ p := by
        intro he
        subst x
        omega
      have hxNotD : x ∉ D := by
        intro hxD
        have hxGrade := hDGrade x hx hxD
        omega
      simp [hxNe, hxNotD, hx7]
  have hPointSum : (∑ x ∈ S, bareDegree G x) ≤
      ∑ x ∈ S, (7 + (if x = p then 3 else 0) + (if x ∈ D then 2 else 0)) :=
    sum_le_sum (s := S) hPoint
  have hpBonus : (∑ x ∈ S, if x = p then 3 else 0) = 3 := by
    rw [sum_ite_eq']
    simp [S, hpS]
  have hDBonus : (∑ x ∈ S, if x ∈ D then 2 else 0) =
      2 * (S.filter (fun x => x ∈ D)).card := by
    rw [← sum_filter, sum_const, smul_eq_mul]
    simp [Nat.mul_comm]
  have hExpand : (∑ x ∈ S,
      (7 + (if x = p then 3 else 0) + (if x ∈ D then 2 else 0))) =
      7 * S.card + 3 + 2 * (S.filter (fun x => x ∈ D)).card := by
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, hpBonus, hDBonus]
    omega
  rw [hExpand] at hPointSum
  have hDCard' : (S.filter (fun x => x ∈ D)).card ≤ 1 := by simpa [S] using hDCard
  have hSCard' : S.card = 3 := by simpa [S] using hSCard
  have hSumS : (∑ x ∈ S, bareDegree G x) ≤ 26 := by
    omega
  simpa [S] using hSumS

theorem rank_twelve_no_eight_noA_local_ten_raw_cap_impossible
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hJInd : G.IsIndepSet J)
    (hLocal : OrdinaryLocal G J) (hJ10 : J.card = 10) (hvNotJ : v ∉ J)
    (hMarked : 6 ≤ bareContacts G J v)
    (hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 66) : False := by
  have hFloor : 63 ≤ effective G J := effective_floor_at_local_ten ctx.fourFree ctx.no14 hJInd hLocal hJ10
  have hRaw := bareDegree_sum_eq_effective_add_excess hJInd
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hEx : 4 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have hOne := single_le_sum (s := univ \ J)
      (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩)
    omega
  omega

theorem rank_twelve_no_eight_noA_local_eleven_raw_cap_impossible
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hJInd : G.IsIndepSet J)
    (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11) (hvNotJ : v ∉ J)
    (hMarked : 5 ≤ bareContacts G J v)
    (hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 76) : False := by
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJInd hLocal hJ11
  have hRaw := bareDegree_sum_eq_effective_add_excess hJInd
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hEx : 3 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have hOne := single_le_sum (s := univ \ J)
      (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩)
    omega
  omega

theorem rank_twelve_no_eight_noA_local_twelve_raw_cap_impossible
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hJInd : G.IsIndepSet J)
    (hLocal : OrdinaryLocal G J) (hJ12 : J.card = 12) (hvNotJ : v ∉ J)
    (hMarked : 4 ≤ bareContacts G J v)
    (hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 85) : False := by
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJInd hLocal hJ12
  have hRaw := bareDegree_sum_eq_effective_add_excess hJInd
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hEx : 2 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have hOne := single_le_sum (s := univ \ J)
      (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩)
    omega
  omega

open Classical in
theorem rank_twelve_no_eight_noA_width_nine_V_local_nine_successor_impossible
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {p v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 3)
    (hWidth : (I ∩ H).card = 9) (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hvZ : v ∈ (I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7))
    (hpv : Bare G p v) (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J)
    (hJ9 : J.card = 9) (hChain : EnlargementChain (ManyHigh.bareRow G v) J 1)
    (hpJ : p ∈ J) (hvNotJ : v ∉ J)
    (hRetained : 6 ≤ bareContacts G (J \ H) v) : False := by
  let X := I ∩ H
  let Z := X.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)
  let D := X.filter (fun x => spokes G H x = 6)
  have hTypes := rank_twelve_no_eight_noA_width_nine_exact_selected_types
    ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10
  have hpNotX : p ∉ X := by
    intro hpX
    have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
    have hSelected := hBudget.2.2 (by simpa [X, hWidth])
    have := hSelected p hpX
    omega
  have hpNotD : p ∉ D := by
    intro hpD
    exact hpNotX (filter_subset _ _ hpD)
  have hB := ManyHigh.bare_row_cut (G := G) (H := H) v
  have hBHigh : (ManyHigh.bareRow G v ∩ H).card = 1 := by
    have hCut := hB.1
    change (ManyHigh.bareRow G v ∩ H).card + spokes G H v = bareDegree G v at hCut
    have hv8 := (mem_filter.mp hvZ).2.1
    have hv7 := (mem_filter.mp hvZ).2.2
    omega
  have hpB : p ∈ ManyHigh.bareRow G v :=
    mem_filter.mpr ⟨mem_univ _, widthNine_bare_symm hpv⟩
  have hpBH : p ∈ ManyHigh.bareRow G v ∩ H := mem_inter.mpr ⟨hpB, hpH⟩
  have hBHighSet : ManyHigh.bareRow G v ∩ H = {p} := by
    have hEq := Finset.card_eq_one.mp hBHigh
    obtain ⟨q, hq⟩ := hEq
    have hqp : q = p := by
      have : p ∈ ({q} : Finset (Fin 67)) := by simpa [← hq] using hpBH
      exact (Finset.mem_singleton.mp this).symm
    simpa [hqp] using hq
  have hLostHigh : ((ManyHigh.bareRow G v ∩ H) \ J).card = 0 := by
    rw [hBHighSet]
    simp [hpJ]
  have hHighWidth : (J ∩ H).card ≤ 3 := by
    have hCount := enlargement_chain_high_count (H := H) hChain
    rw [hBHighSet] at hCount
    simp [hpJ] at hCount
    omega
  have hMarked : 7 ≤ bareContacts G J v :=
    rank_twelve_no_eight_noA_width_nine_retained_p_marks_seven hpJ hpH hpv hRetained
  by_cases hSmall : (J ∩ H).card ≤ 2
  · exact rank_twelve_no_eight_noA_width_nine_small_high_local_nine_impossible
      ctx hH hAlpha hSp hJInd hLocal hJ9 hSmall hvNotJ hMarked
  · have hSCard : (J ∩ H).card = 3 := by omega
    have hClass := rank_twelve_no_eight_noA_width_nine_retained_p_high_classification
      ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10 hJInd hpJ
    have hDGrade : ∀ x ∈ J ∩ H, x ∈ D → bareDegree G x = 9 := by
      intro x hx hxD
      have hxX := filter_subset _ _ hxD
      exact hTypes.2.2.2.2.1 x hxX (mem_filter.mp hxD).2
    let D' := (J ∩ H).filter (fun x => x ∈ D)
    have hD'Card : D'.card ≤ 2 := by
      have hSub : D' ⊆ D := by
        intro x hx
        exact (mem_filter.mp hx).2
      have hDCard : D.card = 2 := by simpa [D, X] using hTypes.2.2.1
      exact (card_le_card hSub).trans_eq hDCard
    by_cases hD'One : D'.card ≤ 1
    · have hClass' : ∀ x ∈ J ∩ H,
          x = p ∨ x ∈ D ∨ bareDegree G x = 7 := by
        simpa [D, X] using hClass
      have hHighSum := rank_twelve_no_eight_noA_width_nine_high_sum26_from_types
        hSCard (by
          have hpMem : p ∈ J ∩ H := mem_inter.mpr ⟨hpJ, hpH⟩
          exact hpMem) hp10 hpNotD hD'One hDGrade hClass'
      exact rank_twelve_no_eight_noA_width_nine_three_high_sum26_local_nine_impossible
        ctx hJInd hLocal hJ9 hSCard hHighSum hvNotJ hMarked
    · have hD'Eq : D'.card = 2 := by omega
      have hD'Sub : D' ⊆ J ∩ H := filter_subset _ _
      have hD'In : D' ⊆ J ∩ H := hD'Sub
      have hpD' : p ∉ D' := by
        intro hpD'
        exact hpNotD (mem_filter.mp hpD').2
      have hInsSub : insert p D' ⊆ J ∩ H := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hxD'
        · exact mem_inter.mpr ⟨hpJ, hpH⟩
        · exact hD'In hxD'
      have hInsCard : (insert p D').card = 3 := by simp [hpD', hD'Eq]
      have hInsEq : insert p D' = J ∩ H :=
        eq_of_subset_of_card_le hInsSub (by rw [hInsCard, hSCard])
      have hD'EqD : D' = D := by
        have hSub : D' ⊆ D := by
          intro x hx
          exact (mem_filter.mp hx).2
        have hDCard : D.card = 2 := by simpa [D, X] using hTypes.2.2.1
        exact eq_of_subset_of_card_le hSub (by rw [hD'Eq, hDCard])
      have hHighSet : J ∩ H = insert p D := by rw [← hInsEq, hD'EqD]
      have hMarked6 : 6 ≤ bareContacts G J v := by omega
      exact rank_twelve_no_eight_noA_width_nine_V_local_nine_selected_D_impossible
        ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10 hvZ hJInd hLocal hJ9
        hHighSet hvNotJ hMarked6


#print axioms rank_twelve_no_eight_noA_width_nine_V_leaf_local_successor_profile
#print axioms rank_twelve_no_eight_noA_width_nine_retained_p_marks_seven
#print axioms rank_twelve_no_eight_noA_width_nine_retained_p_high_classification
#print axioms rank_twelve_no_eight_noA_width_nine_V_local_nine_successor_impossible
#print axioms rank_twelve_no_eight_noA_width_nine_V_local_nine_terminal_impossible
#print axioms rank_twelve_no_eight_noA_width_nine_exact_crossing_geometry
#print axioms rank_twelve_no_eight_noA_width_nine_omitted_grade_and_V_rows
#print axioms rank_twelve_no_eight_noA_width_nine_p_dropped_local_nine_impossible
#print axioms rank_twelve_no_eight_noA_width_nine_V_local_nine_selected_D_impossible
#print axioms rank_twelve_no_eight_noA_width_nine_raw_cap_local_nine_impossible
#print axioms rank_twelve_no_eight_noA_width_nine_small_high_local_nine_impossible
#print axioms rank_twelve_no_eight_noA_width_nine_three_high_sum26_local_nine_impossible
#print axioms rank_twelve_no_eight_noA_local_ten_raw_cap_impossible
#print axioms rank_twelve_no_eight_noA_local_eleven_raw_cap_impossible
#print axioms rank_twelve_no_eight_noA_local_twelve_raw_cap_impossible
#print axioms rank_twelve_no_eight_noA_width_nine_high_sum26_from_types

end Erdos151.Order67
