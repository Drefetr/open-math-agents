import Order67ThirteenHighTwelveOriginalNineSevenAnchors
import Order67ThirteenHighTwelveTwoMarksSaturatedPrivate
import Order67ThirteenHighTwelveNineSevenFourPrivate

/-! Exact saturated row data around a grade-nine (9,7) high with two marks. -/
namespace Erdos151.Order67.AfterIsolation

open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open RankTwelveCrossing (flipBare)
open scoped Classical

/-- A grade-nine (9,7) root with two marks has a saturated order-twelve probe. -/
theorem two_mark_grade_nine_root_row_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter fun z => spokes G H z = 8).card = 2)
    (hCap : ∀ z ∈ H, bareDegree G z ≤ 9)
    (hxH : x ∈ H) (hx9 : bareDegree G x = 9) (hx7 : spokes G H x = 7) :
    ∃ e : Endpoint G H (bareRow G x),
      x ∉ e.J ∧ e.J.card = 12 ∧ e.width = 8 ∧ e.markCount = 2 ∧
      e.deficit = 0 ∧ e.lowExcess = 0 ∧ e.retainedLow x = 4 ∧
      bareRow G x ∩ H ⊆ e.J ∧
      (H.filter fun z => spokes G H z = 8) ⊆ e.J ∧
      ((e.J ∩ H) \ (H.filter fun z => spokes G H z = 8)).card = 6 ∧
      (∀ z ∈ (e.J ∩ H) \ (H.filter fun z => spokes G H z = 8), spokes G H z = 7) ∧
      (∀ y ∈ (H \ e.J).erase x,
        2 ≤ bareContacts G ((e.J ∩ H) \ (H.filter fun z => spokes G H z = 8)) y) ∧
      (∀ l ∈ e.J \ H, bareDegree G l = 5) ∧
      4 ≤ (privateHighLows G H x).card := by
  have hIso (z : Fin 67) (hz : z ∈ H) (hz8 : spokes G H z = 8) : bareContacts G H z = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro l hl
    exact (h.1 z hz hz8).1 l (mem_filter.mp hl).1 (mem_filter.mp hl).2.1
  have hGrade : ∀ z ∈ H, bareDegree G z ≤ 9 + (7 - spokes G H z) := by
    intro z hz
    by_cases hz8 : spokes G H z = 8
    · have hg := marked_grade h z hz hz8
      omega
    · have hg := hCap z hz
      have hs := ctx.spokesCap z hz
      omega
  have hTop : ∀ z ∈ H, bareDegree G z ≤ 10 := by
    intro z hz
    exact (hCap z hz).trans (by decide)
  have hTen : (H.filter fun z => bareDegree G z = 10).card ≤ 2 := by
    have hEmpty : (H.filter fun z => bareDegree G z = 10) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hzH,hz10⟩ := mem_filter.mp hz
      have hcz := hCap z hzH
      omega
    rw [hEmpty]
    decide
  obtain ⟨e,hxJ,hKeep,hCases⟩ := nine_seven_endpoint ctx hH ha hIso (Or.inl hm)
    hGrade hTop hTen hxH hx9 hx7
  have hCase12 : e.J.card = 12 ∧ e.width = 8 ∧ e.markCount = e.marks.card ∧
      e.deficit + 2 + e.lowExcess ≤ e.marks.card := by
    rcases hCases with h11 | h12
    · obtain ⟨hn,hw,hk,hkt⟩ := h11
      have hT : ((e.J ∩ H).filter fun z => bareDegree G z = 10).card = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hzJH,hz10⟩ := mem_filter.mp hz
        have hzH : z ∈ H := (mem_inter.mp hzJH).2
        have hzCap := hCap z hzH
        exact (by omega : bareDegree G z ≠ 10) hz10
      have hCount : e.markCount ≤ 0 := by rw [hT] at hkt; exact hkt
      omega
    · exact h12
  obtain ⟨hn,hw,hk,hSlack⟩ := hCase12
  have hMarks : e.marks.card = 2 := hm
  have hk2 : e.markCount = 2 := by omega
  have hDef : e.deficit = 0 := by omega
  have hEx : e.lowExcess = 0 := by omega
  have hSteps := e.bare_row_bounds.1
  have hRetBound := e.bare_row_bounds.2.2.1
  rw [hx9,hn] at hSteps
  rw [hx7] at hRetBound
  have hL : (e.J \ H).card = 4 := by
    have hp := card_sdiff_add_card_inter e.J H
    change (e.J \ H).card + e.width = e.J.card at hp
    omega
  have hRet : e.retainedLow x = 4 := by
    have hUpper := card_filter_le (e.J \ H) (Bare G x)
    change e.retainedLow x ≤ (e.J \ H).card at hUpper
    omega
  have hPrivate := two_marks_eight_high_support_forces_four_private ctx hH e hn hw (by omega) hxH hRet
  have hPrivateActual := nine_seven_twelve_two_marks_four_private_lows
    ctx hH e hxH hx9 hx7 hxJ hn hw hk2 hDef
  have hM : (H.filter fun z => spokes G H z = 8) ⊆ e.J := by
    have hInter : e.J ∩ (H.filter fun z => spokes G H z = 8) = H.filter fun z => spokes G H z = 8 :=
      eq_of_subset_of_card_le inter_subset_right (by change e.marks.card ≤ e.markCount; omega)
    intro z hz
    exact (mem_inter.mp (hInter.symm ▸ hz)).1
  let S := e.J ∩ H
  let M := H.filter fun z => spokes G H z = 8
  have hMS : M ⊆ S := fun z hz => mem_inter.mpr ⟨hM hz,(mem_filter.mp hz).1⟩
  have hS6 : (S \ M).card = 6 := by
    rw [card_sdiff_of_subset hMS]
    change S.card - M.card = 6
    rw [show S.card = e.width from rfl,hw,hm]
  have hSp (z : Fin 67) (hz : z ∈ S \ M) : spokes G H z = 7 := by
    have hzS := (mem_sdiff.mp hz).1
    have hzH := (mem_inter.mp hzS).2
    have hzNot8 : spokes G H z ≠ 8 := by
      intro hz8
      exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hzH,hz8⟩)
    have hd := single_le_sum (s := S) (f := fun y => 7 - spokes G H y)
      (fun _ _ => Nat.zero_le _) hzS
    change 7 - spokes G H z ≤ e.deficit at hd
    have hs := ctx.spokesCap z hzH
    rw [hDef] at hd
    omega
  have hLAll : (e.J \ H).filter (Bare G x) = e.J \ H :=
    eq_of_subset_of_card_le (filter_subset _ _) (by
      change (e.J \ H).card ≤ e.retainedLow x
      rw [hL,hRet])
  have hRootBare (l : Fin 67) (hl : l ∈ e.J \ H) : Bare G x l :=
    (mem_filter.mp (hLAll.symm ▸ hl)).2
  have hLowPos (l : Fin 67) (hl : l ∈ e.J \ H) : 1 ≤ bareContacts G H l := by
    apply card_pos.mpr
    exact ⟨x,mem_filter.mpr ⟨hxH,flipBare (hRootBare l hl)⟩⟩
  have hBal := e.exact_balance ctx hH
  have hFloor := e.floor_le ctx
  have hFloor84 : 84 ≤ ElevenHighThirteen.effective G e.J := by
    simpa [Endpoint.floor,hn] using hFloor
  change ElevenHighThirteen.effective G e.J + (∑ l ∈ e.J \ H, bareContacts G H l) +
    (∑ l ∈ e.J \ H, (5 - bareDegree G l)) + e.lowExcess +
    (∑ y ∈ H \ e.J, (2 - e.totalContacts y)) + e.deficit =
      5 * e.J.card + 26 + e.markCount at hBal
  have hLowContacts : 4 ≤ (∑ l ∈ e.J \ H, bareContacts G H l) := by
    have hs := sum_le_sum hLowPos
    have hc : (∑ _l ∈ e.J \ H, (1 : Nat)) = 4 := by simp [hL]
    omega
  have hShort : (∑ y ∈ H \ e.J, (2 - e.totalContacts y)) = 0 := by omega
  have hLowContactsEq : (∑ l ∈ e.J \ H, bareContacts G H l) = 4 := by omega
  have hLowDef : (∑ l ∈ e.J \ H, (5 - bareDegree G l)) = 0 := by omega
  have hLowGrade (l : Fin 67) (hl : l ∈ e.J \ H) : bareDegree G l = 5 := by
    have hd := single_le_sum (s := e.J \ H) (f := fun y => 5 - bareDegree G y)
      (fun _ _ => Nat.zero_le _) hl
    change 5 - bareDegree G l ≤ (∑ y ∈ e.J \ H, (5 - bareDegree G y)) at hd
    rw [hLowDef] at hd
    have hLow := ctx.lowGrade l (mem_sdiff.mp hl).2
    omega
  have hLowOne (l : Fin 67) (hl : l ∈ e.J \ H) : bareContacts G H l = 1 := by
    have hSumOne : (∑ _l ∈ e.J \ H, (1 : Nat)) =
        (∑ l ∈ e.J \ H, bareContacts G H l) := by simp [hL,hLowContactsEq]
    have he := (sum_eq_sum_iff_of_le hLowPos).mp hSumOne
    exact (he l hl).symm
  have hNoLowToOmitted (y : Fin 67) (hy : y ∈ (H \ e.J).erase x) :
      bareContacts G (e.J \ H) y = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro l hl
    obtain ⟨hlL,hly⟩ := mem_filter.mp hl
    have hlyBare := flipBare hly
    have hxNeY := (mem_erase.mp hy).1
    have hPair : insert x ({y} : Finset (Fin 67)) ⊆ H.filter (Bare G l) := by
      refine insert_subset ?_ ?_
      · exact mem_filter.mpr ⟨hxH,flipBare (hRootBare l hlL)⟩
      · exact singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_sdiff.mp (mem_erase.mp hy).2).1,hlyBare⟩)
    have hTwo : 2 ≤ bareContacts G H l := by
      have hc := card_le_card hPair
      change (insert x ({y} : Finset (Fin 67))).card ≤ bareContacts G H l at hc
      rw [card_insert_of_notMem (by simpa using hxNeY.symm)] at hc
      simpa using hc
    have heq := hLowOne l hlL
    omega
  have hOmittedHigh (y : Fin 67) (hy : y ∈ (H \ e.J).erase x) :
      2 ≤ bareContacts G S y := by
    have hyO : y ∈ H \ e.J := (mem_erase.mp hy).2
    have hShortOne := single_le_sum (s := H \ e.J) (f := fun v => 2 - e.totalContacts v)
      (fun _ _ => Nat.zero_le _) hyO
    change 2 - e.totalContacts y ≤ (∑ v ∈ H \ e.J, (2 - e.totalContacts v)) at hShortOne
    rw [hShort] at hShortOne
    have hTotal : 2 ≤ e.totalContacts y := by omega
    have hPart := bareContacts_partition (G := G) (I := e.J) (H := H) y
    change bareContacts G (e.J \ H) y + bareContacts G S y = e.totalContacts y at hPart
    have hNoLow : bareContacts G (e.J \ H) y = 0 := hNoLowToOmitted y hy
    rw [hNoLow] at hPart
    omega
  refine ⟨e,hxJ,hn,hw,hk2,hDef,hEx,hRet,hKeep,hM,hS6,?_,?_,hLowGrade,hPrivateActual⟩
  · intro z hz
    exact hSp z hz
  · intro y hy
    have hyH := (mem_sdiff.mp (mem_erase.mp hy).2).1
    have hyS := hOmittedHigh y hy
    have hMarksZero : bareContacts G M y = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hzM,hb⟩ := mem_filter.mp hz
      obtain ⟨hzH,hz8⟩ := mem_filter.mp hzM
      exact (h.1 z hzH hz8).1 y hyH hb.1.symm
    have hPartition := bareContacts_partition (G := G) (I := S) (H := M) y
    have hSM : S ∩ M = M := inter_eq_right.mpr hMS
    rw [hSM,hMarksZero,Nat.add_zero] at hPartition
    change 2 ≤ bareContacts G (S \ M) y
    omega

#print axioms two_mark_grade_nine_root_row_profile

/-- The two-mark saturated row has four selected unmarked grade-nine highs. -/
theorem two_mark_grade_nine_root_four_selected_nines
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter fun z => spokes G H z = 8).card = 2)
    (hCap : ∀ z ∈ H, bareDegree G z ≤ 9)
    (hxH : x ∈ H) (hx9 : bareDegree G x = 9) (hx7 : spokes G H x = 7) :
    ∃ e : Endpoint G H (bareRow G x),
      x ∉ e.J ∧ e.J.card = 12 ∧ e.width = 8 ∧ e.markCount = 2 ∧
      e.deficit = 0 ∧ e.lowExcess = 0 ∧ e.retainedLow x = 4 ∧
      bareRow G x ∩ H ⊆ e.J ∧
      (H.filter fun z => spokes G H z = 8) ⊆ e.J ∧
      ((e.J ∩ H) \ (H.filter fun z => spokes G H z = 8)).card = 6 ∧
      (∀ z ∈ (e.J ∩ H) \ (H.filter fun z => spokes G H z = 8), spokes G H z = 7) ∧
      4 ≤ (((e.J ∩ H) \ (H.filter fun z => spokes G H z = 8)).filter
        (fun z => bareDegree G z = 9)).card := by
  obtain ⟨e,hxJ,hn,hw,hk,hDef,hEx,hRet,hKeep,hM,hS6,hSp,hCols,hLowGrade,hPrivate⟩ :=
    two_mark_grade_nine_root_row_profile ctx hH ha h hm hCap hxH hx9 hx7
  let M := H.filter fun z => spokes G H z = 8
  let S := e.J ∩ H
  let A := S \ M
  let O := H \ e.J
  have hMsub : M ⊆ H := filter_subset _ _
  have hOsub : O ⊆ H := sdiff_subset
  have hOcard : O.card = 5 := by
    have hp := card_sdiff_add_card_inter H e.J
    rw [inter_comm] at hp
    change O.card + e.width = H.card at hp
    omega
  have hRootContacts : bareContacts G H x = 2 := by
    have hs := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) x
    omega
  have hRootA : 2 ≤ bareContacts G A x := by
    have hSub : H.filter (Bare G x) ⊆ A.filter (Bare G x) := by
      intro z hz
      obtain ⟨hzH,hxz⟩ := mem_filter.mp hz
      have hzJ : z ∈ e.J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hxz⟩,hzH⟩)
      have hzM : z ∉ M := by
        intro hzM
        have hz8 := (mem_filter.mp hzM).2
        exact (h.1 z hzH hz8).1 x hxH hxz.1.symm
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨hzJ,hzH⟩,hzM⟩,hxz⟩
    have hLe := card_le_card hSub
    change bareContacts G H x ≤ bareContacts G A x at hLe
    rw [hRootContacts] at hLe
    exact hLe
  have hContacts (y : Fin 67) (hy : y ∈ O) : 2 ≤ bareContacts G A y := by
    by_cases hyx : y = x
    · simpa [hyx] using hRootA
    · have hyErase : y ∈ O.erase x := mem_erase.mpr ⟨hyx,hy⟩
      exact hCols y hyErase
  have hTotalLower : 10 ≤ (∑ y ∈ O, bareContacts G A y) := by
    have hs := sum_le_sum hContacts
    have hc : (∑ _y ∈ O, (2 : Nat)) = 10 := by simp [hOcard]
    omega
  have hCross : (∑ y ∈ O, bareContacts G A y) = ∑ z ∈ A, bareContacts G O z :=
    sum_bareContacts_comm (G := G) O A
  have hCapA (z : Fin 67) (hz : z ∈ A) : bareContacts G O z ≤ 2 := by
    have hzS := (mem_sdiff.mp hz).1
    have hzH := (mem_inter.mp hzS).2
    have hzGrade := hCap z hzH
    have hzSp := hSp z hz
    have hzSplit := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
    have hle : bareContacts G O z ≤ bareContacts G H z :=
      card_le_card (filter_subset_filter _ hOsub)
    omega
  have hSumUpper : (∑ z ∈ A, bareContacts G O z) ≤ 6 +
      ((A.filter fun z => bareContacts G H z = 2).card) := by
    let N := A.filter fun z => bareContacts G H z = 2
    have hTerm (z : Fin 67) (hz : z ∈ A) : bareContacts G O z ≤
        1 + (if z ∈ N then 1 else 0) := by
      have hc := hCapA z hz
      have hzS := (mem_sdiff.mp hz).1
      have hzH := (mem_inter.mp hzS).2
      have hzGrade := hCap z hzH
      have hzSp := hSp z hz
      have hzSplit := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
      have hcH : bareContacts G H z ≤ 2 := by omega
      by_cases htwo : bareContacts G H z = 2
      · have hzN : z ∈ N := mem_filter.mpr ⟨hz,htwo⟩
        simp [hzN]
        omega
      · have hsub : bareContacts G O z ≤ bareContacts G H z :=
          card_le_card (filter_subset_filter _ hOsub)
        change bareContacts G O z ≤ bareContacts G H z at hsub
        simp [N,htwo]
        omega
    have hs := sum_le_sum hTerm
    have hNA : N ⊆ A := filter_subset _ _
    have hAN : A ∩ N = N := inter_eq_right.mpr hNA
    have hIf : (∑ z ∈ A, (if z ∈ N then (1 : Nat) else 0)) = N.card := by
      rw [← sum_filter]
      have hFilter : A.filter (fun z => z ∈ N) = N := by
        ext z
        simp only [mem_filter]
        constructor
        · rintro ⟨hzA,hzN⟩
          exact hzN
        · intro hzN
          exact ⟨hNA hzN,hzN⟩
      rw [hFilter]
      simp
    rw [sum_add_distrib,sum_const,smul_eq_mul,hS6,hIf] at hs
    exact hs
  have hN : 4 ≤ (A.filter fun z => bareContacts G H z = 2).card := by
    rw [hCross] at hTotalLower
    omega
  have hNGrade : A.filter (fun z => bareContacts G H z = 2) ⊆
      A.filter (fun z => bareDegree G z = 9) := by
    intro z hz
    obtain ⟨hzA,hc⟩ := mem_filter.mp hz
    have hs := hSp z hzA
    have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
    exact mem_filter.mpr ⟨hzA,by omega⟩
  have hGradeCount : 4 ≤ (A.filter fun z => bareDegree G z = 9).card :=
    hN.trans (card_le_card hNGrade)
  exact ⟨e,hxJ,hn,hw,hk,hDef,hEx,hRet,hKeep,hM,hS6,hSp,hGradeCount⟩

#print axioms two_mark_grade_nine_root_four_selected_nines

/-- Original-graph version under the two-mark, grade-nine ceiling. -/
theorem rank_twelve_original_two_mark_grade_nine_root_row_profile
    {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13)
    (hn : ∀ T, Safe G T → T.card ≤ 13) (ha : G.indepNum = 12)
    (hm : (((univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)).filter
      (fun z => spokes G ((univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)) z = 8)).card = 2)
    (hCap : ∀ z ∈ (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z),
      bareDegree G z ≤ 9)
    {x : Fin 67} (hxH : x ∈ (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z))
    (hx9 : bareDegree G x = 9)
    (hx7 : spokes G ((univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)) x = 7) :
    ∃ e : Endpoint G ((univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z))
        (bareRow G x),
      x ∉ e.J ∧ e.J.card = 12 ∧ e.width = 8 ∧ e.markCount = 2 ∧
      e.deficit = 0 ∧ e.lowExcess = 0 ∧ e.retainedLow x = 4 ∧
      bareRow G x ∩ ((univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)) ⊆ e.J ∧
      ((univ : Finset (Fin 67)).filter fun z =>
        6 ≤ bareDegree G z ∧
          spokes G ((univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)) z = 8) ⊆ e.J ∧
      4 ≤ (((e.J ∩ (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)) \
        ((univ : Finset (Fin 67)).filter fun z =>
          6 ≤ bareDegree G z ∧
            spokes G ((univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)) z = 8)).filter
          (fun z => bareDegree G z = 9)).card := by
  let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
  have hH : H.card = 13 := hc
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hLarge
    exact hv (mem_filter.mpr ⟨mem_univ _,hLarge⟩)
  have ctx : ManyHigh.Context G H :=
    ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have hmH : (H.filter fun z => spokes G H z = 8).card = 2 := hm
  have hPositive : 1 ≤ (H.filter fun z => spokes G H z = 8).card := by rw [hmH]; decide
  have h : Conclusion G H := original_graph_after_isolation hG hc hn ha hPositive
  obtain ⟨e,hxJ,hn,hw,hk,hDef,hEx,hRet,hKeep,hM,hS6,hSp,hN⟩ :=
    two_mark_grade_nine_root_four_selected_nines ctx hH ha h hmH hCap hxH hx9 hx7
  have hN' : 4 ≤ (((e.J ∩ H) \
      (H.filter fun z => spokes G H z = 8)).filter fun z => bareDegree G z = 9).card := hN
  have hN'' : 4 ≤ (((e.J ∩ ((univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z)) \
      (((univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z).filter fun z =>
        spokes G ((univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z) z = 8)).filter
        fun z => bareDegree G z = 9).card := by
    simpa [H, filter_filter, and_assoc, and_left_comm, and_comm] using hN'
  refine ⟨e,hxJ,hn,hw,hk,hDef,hEx,hRet,hKeep,?_,?_⟩
  · simpa [H,filter_filter,and_assoc,and_left_comm,and_comm] using hM
  · simpa [H,filter_filter,and_assoc,and_left_comm,and_comm] using hN

#print axioms rank_twelve_original_two_mark_grade_nine_root_row_profile
end Erdos151.Order67.AfterIsolation
