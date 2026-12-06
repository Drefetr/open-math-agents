import Order67TwelveHighTwelveSmallEightGrades
import Order67AtMostFiveHighCommon

/-! The isolated endgame for one to five eight-spoke highs at independence twelve. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective bare_grade_spoke_split step_high_bound
  bare_chain_retained_spoke_count retained_center_contact)
open ManyHigh (bareRow bare_row_cut markedShortage)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem reverse_bare {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨v, hvy, hvx⟩ => h.2 ⟨v, hvx, hvy⟩⟩

private structure SmallEightGrades (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) : Prop where
  iso : EightSpokesIsolated G H
  seven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8
  grade : ∀ v ∈ H, bareDegree G v ≤ 11
  eleven : ∀ v ∈ H, bareDegree G v = 11 → (eightSpokeHighs G H).card ≤ 2 ∧ spokes G H v ≤ 3
  ten : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ (if (eightSpokeHighs G H).card = 5 then 4 else 5)

open Classical in
private theorem Context.small_isolated_budget (c : Context G H) (hIso : EightSpokesIsolated G H)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hu : u ∈ H \ I) :
    effective G I + bareContacts G (I \ H) u + spokeDeficitSeven G H I +
      2 * (eightSpokeHighs G H).card +
      (∑ w ∈ ((H \ I).erase u) \ eightSpokeHighs G H, (2 - bareContacts G (I ∩ H) w)) ≤
      5 * I.card + 24 + 3 * (I ∩ eightSpokeHighs G H).card + (if u ∈ eightSpokeHighs G H then 2 else 0) := by
  let A := eightSpokeHighs G H
  let U := (H \ I).erase u
  let f (w : Fin 67) := 2 - bareContacts G (I ∩ H) w
  have hZero (w : Fin 67) (hw : w ∈ U ∩ A) : f w = 2 := by
    have hEmpty : (I ∩ H).filter (Bare G w) = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv =>
      hIso w (mem_inter.mp hw).2 v (mem_inter.mp (mem_filter.mp hv).1).2 (mem_filter.mp hv).2.1
    simp [f, bareContacts, hEmpty]
  have hSum : (∑ w ∈ U ∩ A, f w) = 2 * (U ∩ A).card := by
    rw [sum_congr rfl hZero, sum_const, smul_eq_mul, Nat.mul_comm]
  have hSplit := sum_sdiff (f := f) (show U ∩ A ⊆ U from inter_subset_left)
  rw [sdiff_inter_self_left, hSum] at hSplit
  have hEq : U ∩ A = (A \ I).erase u := by
    ext w
    simp only [U, mem_inter, mem_sdiff, mem_erase]
    exact ⟨fun ⟨⟨hne, _, hwI⟩, hwA⟩ => ⟨hne, hwA, hwI⟩,
      fun ⟨hne, hwA, hwI⟩ => ⟨⟨hne, eight_spoke_highs_subset hwA, hwI⟩, hwA⟩⟩
  have hCut := card_sdiff_add_card_inter A I
  rw [inter_comm A I] at hCut
  have hBudget := c.refined_marked_budget_with_shortage hI hu
  change _ ≤ 5 * I.card + 24 + (I ∩ A).card at hBudget
  change (∑ w ∈ U \ A, f w) + 2 * (U ∩ A).card = markedShortage G H I u at hSplit
  change _ ≤ 5 * I.card + 24 + 3 * (I ∩ A).card + (if u ∈ A then 2 else 0)
  change effective G I + bareContacts G (I \ H) u + spokeDeficitSeven G H I + 2 * A.card +
    (∑ w ∈ U \ A, f w) ≤ _
  by_cases huA : u ∈ A
  · have hOmit := card_erase_add_one (mem_sdiff.mpr ⟨huA, (mem_sdiff.mp hu).2⟩ : u ∈ A \ I)
    rw [← hEq] at hOmit
    rw [if_pos huA]
    omega
  · have hOmit : u ∉ A \ I := fun h => huA (mem_sdiff.mp h).1
    rw [hEq, erase_eq_of_notMem hOmit] at hSplit
    rw [if_neg huA]
    omega

open Classical in
private theorem SmallEightGrades.bump_le_loss (c : Context G H) (g : SmallEightGrades G H)
    {v : Fin 67} (hv : v ∈ H) : bareDegree G v - 8 ≤ 7 - spokes G H v := by
  by_cases hv8 : spokes G H v = 8
  · have := isolated_eight_bare_grade g.iso (mem_filter.mpr ⟨hv, hv8⟩)
    omega
  have hCap := c.many.spokesCap v hv
  have hGrade := g.grade v hv
  by_cases h11 : bareDegree G v = 11
  · have := (g.eleven v hv h11).2
    omega
  by_cases h10 : bareDegree G v = 10
  · have hTen := g.ten v hv h10
    split at hTen <;> omega
  by_cases h7 : spokes G H v = 7
  · have := g.seven v hv h7
    omega
  · omega

open Classical in
private theorem Context.small_isolated_raw (c : Context G H) (g : SmallEightGrades G H) (I : Finset (Fin 67)) :
    (∑ v ∈ I, bareDegree G v) ≤ 5 * I.card + 3 * (I ∩ H).card + spokeDeficitSeven G H I := by
  have hEach (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 8 + (7 - spokes G H v) := by
    have := SmallEightGrades.bump_le_loss c g (mem_inter.mp hv).2
    omega
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hSum
  change _ ≤ (I ∩ H).card * 8 + spokeDeficitSeven G H I at hSum
  have hRaw := c.many.raw_partition_bound I
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
private theorem Context.grade_ten_spokes_le_four_with_two_eights (c : Context G H) (g : SmallEightGrades G H)
    (hAlpha : G.indepNum = 12) (ha : 1 ≤ (eightSpokeHighs G H).card)
    (hTwo : (eightSpokeHighs G H).card ≤ 2) {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 10) :
    spokes G H u ≤ 4 := by
  by_contra! hMore
  have hTen := g.ten u hu hb
  have hNoFive : (eightSpokeHighs G H).card ≠ 5 := by omega
  rw [if_neg hNoFive] at hTen
  have hs : spokes G H u = 5 := by omega
  have huA : u ∉ eightSpokeHighs G H := fun h => by have := isolated_eight_bare_grade g.iso h; omega
  let B := bareRow G u
  have hB10 : B.card = 10 := (bare_row_card u).trans hb
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements (bare_row_independent (G := G) u)
  change EnlargementChain B I m at hChain
  obtain ⟨hSize, hLost, _⟩ := enlargement_chain_bounds hChain
  have hMax := hI.card_le_indepNum.trans_eq hAlpha
  have hCenter : m < bareDegree G u := by omega
  obtain ⟨huI, hKeep⟩ := bare_chain_retained_spoke_count (H := H) hI hChain hCenter
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have hAll := (retained_center_contact hOld hI hChain (by omega : m < B.card)).2
  have hSplit := (bare_row_cut (G := G) (H := H) u).1
  change (B ∩ H).card + spokes G H u = bareDegree G u at hSplit
  have hGain := enlargement_chain_high_count (H := H) hChain
  have hMark := c.isolated_nonmark_budget g.iso hI (mem_sdiff.mpr ⟨hu, huI⟩) huA
  have hK : (I ∩ eightSpokeHighs G H).card ≤ (eightSpokeHighs G H).card := card_le_card inter_subset_right
  have hRaw := c.small_isolated_raw g I
  have hExcess := centered_raw_bound hI huI
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hRanks : I.card = 10 ∨ I.card = 11 ∨ I.card = 12 := by omega
  rcases hRanks with hI10 | hI11 | hI12
  · have hSub : B ⊆ I := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    have hEq := eq_of_subset_of_card_le hSub (by omega)
    have hZero : (I ∩ eightSpokeHighs G H).card = 0 := by
      rw [← hEq, card_eq_zero]
      exact eq_empty_iff_forall_notMem.mpr fun v hv =>
        g.iso v (mem_inter.mp hv).2 u hu (hOld v (mem_inter.mp hv).1).1.symm
    simp [ElevenHighThirteen.rankFloor, hI10] at hFloor
    omega
  · simp [ElevenHighThirteen.rankFloor, hI11] at hFloor
    omega
  · simp [ElevenHighThirteen.rankFloor, hI12] at hFloor
    omega

open Classical in
private theorem Context.grade_eleven_spokes_le_two_with_small_eights (c : Context G H)
    (g : SmallEightGrades G H) (hAlpha : G.indepNum = 12) (ha : 1 ≤ (eightSpokeHighs G H).card)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 11) : spokes G H u ≤ 2 := by
  by_contra! hMore
  obtain ⟨hTwo, hLimit⟩ := g.eleven u hu hb
  have hs : spokes G H u = 3 := by omega
  let A := eightSpokeHighs G H
  let B := bareRow G u
  change 1 ≤ A.card at ha
  change A.card ≤ 2 at hTwo
  have huA : u ∉ A := fun h => by have := isolated_eight_bare_grade g.iso h; omega
  have hB11 : B.card = 11 := (bare_row_card u).trans hb
  have hB8 : (B ∩ H).card = 8 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
    omega
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have hNoIso (v : Fin 67) (hv : v ∈ A) : v ∉ B := fun h => g.iso v hv u hu (hOld v h).1.symm
  have hOutside : ∃ w ∈ H \ A, w ≠ u ∧ w ∉ B := by
    by_contra! hNo
    have hSub : H \ A ⊆ insert u (B ∩ H) := by
      intro v hv
      by_cases he : v = u
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hNo v hv he, (mem_sdiff.mp hv).1⟩)
    have hCount := (card_le_card hSub).trans (card_insert_le _ _)
    rw [card_sdiff_of_subset (show A ⊆ H from eight_spoke_highs_subset), c.twelve, hB8] at hCount
    omega
  obtain ⟨w, hw, hwu, hwB⟩ := hOutside
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements (bare_row_independent (G := G) u)
  change EnlargementChain B I m at hChain
  obtain ⟨hSize, _, hGain⟩ := enlargement_chain_bounds hChain
  have hMax := hI.card_le_indepNum.trans_eq hAlpha
  obtain ⟨huI, hKeep⟩ := bare_chain_retained_spoke_count (H := H) hI hChain (by omega : m < bareDegree G u)
  let K := I ∩ A
  have hKSub : K ⊆ I \ B := fun v hv => mem_sdiff.mpr
    ⟨(mem_inter.mp hv).1, hNoIso v (mem_inter.mp hv).2⟩
  have hK := (card_le_card hKSub).trans hGain
  have hKa : K.card ≤ A.card := card_le_card inter_subset_right
  have hMark := c.small_isolated_budget g.iso hI (mem_sdiff.mpr ⟨hu, huI⟩)
  let U := ((H \ I).erase u) \ A
  change effective G I + bareContacts G (I \ H) u + spokeDeficitSeven G H I + 2 * A.card +
    (∑ v ∈ U, (2 - bareContacts G (I ∩ H) v)) ≤ 5 * I.card + 24 + 3 * K.card +
      (if u ∈ A then 2 else 0) at hMark
  rw [if_neg huA, add_zero] at hMark
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hTight : spokeDeficitSeven G H I = 0 ∧ (I \ B).card ≤ K.card := by
    have hRanks : I.card = 11 ∨ I.card = 12 := by omega
    rcases hRanks with hI11 | hI12
    · simp [ElevenHighThirteen.rankFloor, hI11] at hFloor
      omega
    · simp [ElevenHighThirteen.rankFloor, hI12] at hFloor
      omega
  have hNew := eq_of_subset_of_card_le hKSub hTight.2
  have hChosen (v : Fin 67) (hv : v ∈ I ∩ H) (hvA : v ∉ A) : v ∈ B := by
    by_contra hvB
    have hV : v ∈ I \ B := mem_sdiff.mpr ⟨(mem_inter.mp hv).1, hvB⟩
    rw [← hNew] at hV
    exact hvA (mem_inter.mp hV).2
  have hwU : w ∈ U := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwu,
    mem_sdiff.mpr ⟨(mem_sdiff.mp hw).1, fun hwI => hwB (hChosen w
      (mem_inter.mpr ⟨hwI, (mem_sdiff.mp hw).1⟩) (mem_sdiff.mp hw).2)⟩⟩, (mem_sdiff.mp hw).2⟩
  have hwZero : (I ∩ H).filter (Bare G w) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hvS, hwv⟩ := mem_filter.mp hv
    have hvH := (mem_inter.mp hvS).2
    have hvA : v ∉ A := fun h => g.iso v h w (mem_sdiff.mp hw).1 hwv.1.symm
    have hvB := hChosen v hvS hvA
    have hLoss := single_le_sum (s := I ∩ H) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) hvS
    change 7 - spokes G H v ≤ spokeDeficitSeven G H I at hLoss
    have hSpoke := c.many.spokesCap v hvH
    have hNot : spokes G H v ≠ 8 := fun h => hvA (mem_filter.mpr ⟨hvH, h⟩)
    have h7 : spokes G H v = 7 := by omega
    have h8 := g.seven v hvH h7
    have hBoth := bare_grade_spoke_split (G := G) (H := H) v
    change bareDegree G v = spokes G H v + (H.filter (Bare G v)).card at hBoth
    have hOne : (H.filter (Bare G v)).card ≤ 1 := by omega
    exact hwu (card_le_one.mp hOne w (mem_filter.mpr ⟨(mem_sdiff.mp hw).1, reverse_bare hwv⟩)
      u (mem_filter.mpr ⟨hu, reverse_bare (hOld v hvB)⟩))
  have hShort := single_le_sum (s := U) (f := fun v => 2 - bareContacts G (I ∩ H) v)
    (fun _ _ => Nat.zero_le _) hwU
  rw [show bareContacts G (I ∩ H) w = 0 by simp [bareContacts, hwZero]] at hShort
  have hRanks : I.card = 11 ∨ I.card = 12 := by omega
  rcases hRanks with hI11 | hI12
  · simp [ElevenHighThirteen.rankFloor, hI11] at hFloor
    omega
  · simp [ElevenHighThirteen.rankFloor, hI12] at hFloor
    omega

open Classical in
private theorem Context.small_isolated_grade_sums (c : Context G H) (g : SmallEightGrades G H)
    (hAlpha : G.indepNum = 12) (ha : 1 ≤ (eightSpokeHighs G H).card) (I : Finset (Fin 67)) :
    let A := eightSpokeHighs G H
    let D := (I ∩ H) \ A
    let e := ∑ v ∈ D, (bareDegree G v - 8)
    (∑ v ∈ I, bareDegree G v) ≤ 5 * I.card + 3 * (I ∩ H).card + e ∧
      e ≤ spokeDeficitSeven G H I ∧ e ≤ 3 * D.card ∧
      (3 ≤ A.card → e ≤ 2 * D.card) ∧
      ((A.card ≤ 2 ∨ A.card = 5) → 2 * e ≤ spokeDeficitSeven G H I + D.card) := by
  let A := eightSpokeHighs G H
  let S := I ∩ H
  let K := I ∩ A
  let D := S \ A
  let e := ∑ v ∈ D, (bareDegree G v - 8)
  have hK : K ⊆ S := inter_subset_inter Subset.rfl eight_spoke_highs_subset
  have hEq : S \ K = D := by
    ext v
    simp only [S, K, D, mem_sdiff, mem_inter]
    tauto
  have hLow := c.many.raw_partition_bound I
  have hPart := card_sdiff_add_card_inter I H
  have hPartHigh := card_sdiff_add_card_eq_card hK
  rw [hEq] at hPartHigh
  have hK8 : (∑ v ∈ K, bareDegree G v) = 8 * K.card := by
    calc
      _ = ∑ _v ∈ K, (8 : Nat) := sum_congr rfl (fun v hv => isolated_eight_bare_grade g.iso (mem_inter.mp hv).2)
      _ = _ := by simp [Nat.mul_comm]
  have hD8 : (∑ v ∈ D, bareDegree G v) ≤ 8 * D.card + e := by
    calc
      _ ≤ ∑ v ∈ D, (8 + (bareDegree G v - 8)) := sum_le_sum (fun _ _ => by omega)
      _ = _ := by simp [e, sum_add_distrib, Nat.mul_comm]
  have hGradeSplit := sum_sdiff (f := bareDegree G) hK
  rw [hEq, hK8] at hGradeSplit
  have hLoss : (∑ v ∈ D, (7 - spokes G H v)) ≤ spokeDeficitSeven G H I :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
  have hDH (v : Fin 67) (hv : v ∈ D) : v ∈ H := (mem_inter.mp (mem_sdiff.mp hv).1).2
  have hE : e ≤ spokeDeficitSeven G H I :=
    (sum_le_sum (s := D) (fun v hv => SmallEightGrades.bump_le_loss c g (hDH v hv))).trans hLoss
  have hGeneral : e ≤ 3 * D.card := by
    have hEach (v : Fin 67) (hv : v ∈ D) : bareDegree G v - 8 ≤ 3 := by have := g.grade v (hDH v hv); omega
    simpa [e, Nat.mul_comm] using sum_le_sum hEach
  change _ ≤ 5 * I.card + 3 * S.card + e ∧ e ≤ spokeDeficitSeven G H I ∧ e ≤ 3 * D.card ∧
    (3 ≤ A.card → e ≤ 2 * D.card) ∧
    ((A.card ≤ 2 ∨ A.card = 5) → 2 * e ≤ spokeDeficitSeven G H I + D.card)
  change (I \ H).card + S.card = I.card at hPart
  change _ ≤ 5 * (I \ H).card + ∑ v ∈ S, bareDegree G v at hLow
  refine ⟨by omega, hE, hGeneral, ?_, ?_⟩
  · intro hAtLeastThree
    have hEach (v : Fin 67) (hv : v ∈ D) : bareDegree G v - 8 ≤ 2 := by
      have hvH := hDH v hv
      have hGrade := g.grade v hvH
      by_contra! hLarge
      have hTwo := (g.eleven v hvH (by omega)).1
      change A.card ≤ 2 at hTwo
      omega
    simpa [e, Nat.mul_comm] using sum_le_sum hEach
  · intro hBand
    have hPay (v : Fin 67) (hv : v ∈ D) : 2 * (bareDegree G v - 8) ≤ (7 - spokes G H v) + 1 := by
      have hvH := hDH v hv
      have hGrade := g.grade v hvH
      have hBump := SmallEightGrades.bump_le_loss c g hvH
      by_cases h11 : bareDegree G v = 11
      · have hSpoke := c.grade_eleven_spokes_le_two_with_small_eights g hAlpha ha hvH h11
        omega
      by_cases h10 : bareDegree G v = 10
      · rcases hBand with hTwo | hFive
        · have hSpoke := c.grade_ten_spokes_le_four_with_two_eights g hAlpha ha hTwo hvH h10
          omega
        · have hSpoke := g.ten v hvH h10
          rw [if_pos hFive] at hSpoke
          omega
      · omega
    have hPaySum := sum_le_sum hPay
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hPaySum
    change 2 * e ≤ _ at hPaySum
    omega

open Classical in
private theorem Context.no_small_isolated_twelve (c : Context G H) (g : SmallEightGrades G H)
    (hAlpha : G.indepNum = 12) (hFew : (eightSpokeHighs G H).card ≤ 5)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ eightSpokeHighs G H) (hI : G.IsIndepSet I)
    (hSize : I.card = 12) (hWidth : (I ∩ H).card ≤ 8) (hKeep : 4 ≤ bareContacts G (I \ H) u) : False := by
  have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hMark := c.small_isolated_budget g.iso hI (mem_sdiff.mpr ⟨eight_spoke_highs_subset hu, huI⟩)
  rw [if_pos hu] at hMark
  have hK := (isolated_cut_counts hu huI).2.2
  have hLocal := ordinary_local_of_maximum_independent hI (hSize.trans hAlpha.symm)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  simp [ElevenHighThirteen.rankFloor, hSize] at hFloor
  have hRaw := c.small_isolated_raw g I
  have hCenter := effective_add_center_excess_le_raw (H := H) hI huI
  omega

open Classical in
private theorem Context.no_small_isolated_eleven (c : Context G H) (g : SmallEightGrades G H)
    (hAlpha : G.indepNum = 12) (hFew : (eightSpokeHighs G H).card ≤ 5)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ eightSpokeHighs G H) (hI : G.IsIndepSet I)
    (hSize : I.card = 11) (hWidth : (I ∩ H).card ≤ 6) (hKeep : 5 ≤ bareContacts G (I \ H) u) : False := by
  have hLocal : OrdinaryLocal G I := by
    by_contra hNo
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNo
    have hJSize := hStep.size
    have hJWidth := step_high_bound (H := H) hStep
    have hJKeep := low_contacts_drop_at_most_one (H := H) u hStep
    exact c.no_small_isolated_twelve g hAlpha hFew hu hJ (by omega) (by omega) (by omega)
  have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hMark := c.small_isolated_budget g.iso hI (mem_sdiff.mpr ⟨eight_spoke_highs_subset hu, huI⟩)
  rw [if_pos hu] at hMark
  have hK := (isolated_cut_counts hu huI).2.2
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  simp [ElevenHighThirteen.rankFloor, hSize] at hFloor
  have hCenter := effective_add_center_excess_le_raw (H := H) hI huI
  have hRaw := c.small_isolated_raw g I
  have hFive : (eightSpokeHighs G H).card = 5 := by omega
  obtain ⟨hRaw', _, _, _, hPay⟩ := c.small_isolated_grade_sums g hAlpha (by omega) I
  have hPay' := hPay (Or.inr hFive)
  have hCut := card_sdiff_add_card_eq_card
    (show I ∩ eightSpokeHighs G H ⊆ I ∩ H from inter_subset_inter Subset.rfl eight_spoke_highs_subset)
  rw [show (I ∩ H) \ (I ∩ eightSpokeHighs G H) = (I ∩ H) \ eightSpokeHighs G H by
    ext v; simp only [mem_sdiff, mem_inter]; tauto] at hCut
  omega

open Classical in
private theorem Context.no_small_isolated_ten (c : Context G H) (g : SmallEightGrades G H)
    (hAlpha : G.indepNum = 12) (hFew : (eightSpokeHighs G H).card ≤ 5)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ eightSpokeHighs G H) (hI : G.IsIndepSet I)
    (hSize : I.card = 10) (hWidth : (I ∩ H).card ≤ 4) (hKeep : 6 ≤ bareContacts G (I \ H) u) : False := by
  have hLocal : OrdinaryLocal G I := by
    by_contra hNo
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNo
    have hJSize := hStep.size
    have hJWidth := step_high_bound (H := H) hStep
    have hJKeep := low_contacts_drop_at_most_one (H := H) u hStep
    exact c.no_small_isolated_eleven g hAlpha hFew hu hJ (by omega) (by omega) (by omega)
  have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hMark := c.small_isolated_budget g.iso hI (mem_sdiff.mpr ⟨eight_spoke_highs_subset hu, huI⟩)
  rw [if_pos hu] at hMark
  have hK := (isolated_cut_counts hu huI).2.2
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  simp [ElevenHighThirteen.rankFloor, hSize] at hFloor
  have hCenter := effective_add_center_excess_le_raw (H := H) hI huI
  obtain ⟨hRaw, hE, hGeneral, hAtLeastThree, hPay⟩ := c.small_isolated_grade_sums g hAlpha (by omega) I
  have hCut := card_sdiff_add_card_eq_card
    (show I ∩ eightSpokeHighs G H ⊆ I ∩ H from inter_subset_inter Subset.rfl eight_spoke_highs_subset)
  rw [show (I ∩ H) \ (I ∩ eightSpokeHighs G H) = (I ∩ H) \ eightSpokeHighs G H by
    ext v; simp only [mem_sdiff, mem_inter]; tauto] at hCut
  by_cases hTwo : (eightSpokeHighs G H).card ≤ 2
  · have hPay' := hPay (Or.inl hTwo)
    omega
  · have hTwos := hAtLeastThree (by omega)
    omega

open Classical in
private theorem Context.small_isolated_nine_rigidity (c : Context G H) (g : SmallEightGrades G H)
    (hAlpha : G.indepNum = 12) (hFew : (eightSpokeHighs G H).card ≤ 5)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ eightSpokeHighs G H) (hI : G.IsIndepSet I)
    (hSize : I.card = 9) (hWidth : (I ∩ H).card ≤ 2) (hKeep : 7 ≤ bareContacts G (I \ H) u) :
    (I ∩ H).card = 2 ∧ ∀ v ∈ I ∩ H, bareDegree G v = 11 := by
  have hLocal : OrdinaryLocal G I := by
    by_contra hNo
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNo
    have hJSize := hStep.size
    have hJWidth := step_high_bound (H := H) hStep
    have hJKeep := low_contacts_drop_at_most_one (H := H) u hStep
    exact c.no_small_isolated_ten g hAlpha hFew hu hJ (by omega) (by omega) (by omega)
  have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hCenter := effective_add_center_excess_le_raw (H := H) hI huI
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  simp [ElevenHighThirteen.rankFloor, hSize] at hFloor
  have hCap := independent_bare_sum_high_low_cap c.many.lowGrade (I := I) (r := 11)
    (fun v hv => g.grade v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  have hTwo : (I ∩ H).card = 2 := by omega
  refine ⟨hTwo, ?_⟩
  intro v hv
  by_contra hNot
  have hGrade := g.grade v (mem_inter.mp hv).2
  have hRaw := c.many.raw_partition_bound I
  have hOthers := sum_le_sum (s := (I ∩ H).erase v) (g := fun _ => 11)
    (fun w hw => g.grade w (mem_inter.mp (mem_of_mem_erase hw)).2)
  rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hTwo] at hOthers
  have hSum := sum_erase_add (I ∩ H) (bareDegree G) hv
  omega

open Classical in
private theorem Context.small_isolated_eleven_class_le_three (c : Context G H) (g : SmallEightGrades G H)
    (ha : 1 ≤ (eightSpokeHighs G H).card) :
    (H.filter fun v => bareDegree G v = 11).card ≤ 3 := by
  let A := eightSpokeHighs G H
  let T := H.filter fun v => bareDegree G v = 11
  change 1 ≤ A.card at ha
  have hEight (v : Fin 67) (hv : v ∈ T) : 8 ≤ (H.filter (Bare G v)).card := by
    obtain ⟨hvH, hv11⟩ := mem_filter.mp hv
    have hs := (g.eleven v hvH hv11).2
    have hSplit := bare_grade_spoke_split (G := G) (H := H) v
    change bareDegree G v = spokes G H v + (H.filter (Bare G v)).card at hSplit
    omega
  have hNoEdge (v w : Fin 67) (hv : v ∈ T) (hw : w ∈ T) : ¬ Bare G v w := by
    intro hEdge
    have hDis : Disjoint (H.filter (Bare G v)) (H.filter (Bare G w)) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact hEdge.2 ⟨x, (mem_filter.mp hx).2.1.symm, (mem_filter.mp hy).2.1.symm⟩
    have hSize := card_le_card (union_subset (filter_subset (Bare G v) H) (filter_subset (Bare G w) H))
    rw [card_union_of_disjoint hDis, c.twelve] at hSize
    have := hEight v hv
    have := hEight w hw
    omega
  change T.card ≤ 3
  by_cases hEmpty : T = ∅
  · simp [hEmpty]
  · obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr hEmpty
    have hSub : H.filter (Bare G v) ⊆ H \ (A ∪ T) := by
      intro w hw
      obtain ⟨hwH, hBare⟩ := mem_filter.mp hw
      exact mem_sdiff.mpr ⟨hwH, fun h => (mem_union.mp h).elim
        (fun hwA => g.iso w hwA v (mem_filter.mp hv).1 hBare.1.symm)
        (fun hwT => hNoEdge v w hv hwT hBare)⟩
    have hAT : Disjoint A T := by
      apply Finset.disjoint_left.mpr
      intro w hwA hwT
      have hGrade := isolated_eight_bare_grade g.iso hwA
      have hEleven := (mem_filter.mp hwT).2
      omega
    have hCount := card_le_card hSub
    rw [card_sdiff_of_subset (union_subset eight_spoke_highs_subset (filter_subset _ _)),
      card_union_of_disjoint hAT, c.twelve] at hCount
    have := hEight v hv
    omega

open Classical in
private theorem private_holders_with_exceptions {C T : Finset (Fin 67)} (hK4 : G.CliqueFree 4)
    (hCliques : ∀ a ∈ C, ∀ x y, OrdinaryPrivateAt G C a x → OrdinaryPrivateAt G C a y →
      x ∉ T → y ∉ T → x ≠ y → G.Adj x y) :
    ((univ \ C).filter (fun x => (C.filter (G.Adj x)).card = 1)).card ≤ 2 * C.card + T.card := by
  let F := (univ \ C).filter fun x => (C.filter (G.Adj x)).card = 1
  let W := (univ \ C) \ T
  have hCap (a : Fin 67) (ha : a ∈ C) : (AtMostFiveHigh.fiber G C W a).card ≤ 2 := by
    apply AtMostFiveHigh.fiber_card_le_two hK4
    intro x hx y hy hne
    have hxW := (mem_filter.mp hx).1
    have hyW := (mem_filter.mp hy).1
    exact hCliques a ha x y
      (AtMostFiveHigh.fiber_private hx (mem_sdiff.mp (mem_sdiff.mp hxW).1).2)
      (AtMostFiveHigh.fiber_private hy (mem_sdiff.mp (mem_sdiff.mp hyW).1).2)
      (mem_sdiff.mp hxW).2 (mem_sdiff.mp hyW).2 hne
  have hTotal := sum_le_sum hCap
  rw [AtMostFiveHigh.sum_fiber_sizes, sum_const, smul_eq_mul] at hTotal
  have hEq : AtMostFiveHigh.oneContact G C W = F \ T := by
    ext v
    simp only [AtMostFiveHigh.oneContact, AtMostFiveHigh.ordinaryContacts, W, F, mem_sdiff, mem_filter]
    tauto
  rw [hEq] at hTotal
  have hPart := card_sdiff_add_card_inter F T
  have hExceptions : (F ∩ T).card ≤ T.card := card_le_card inter_subset_right
  change F.card ≤ 2 * C.card + T.card
  omega

open Classical in
theorem Context.impossible_of_small_isolated_eight_spoke_class (c : Context G H)
    (hAlpha : G.indepNum = 12) (hFew : (eightSpokeHighs G H).card ≤ 5)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    {u : Fin 67} (hu : u ∈ eightSpokeHighs G H) : False := by
  have ha : 1 ≤ (eightSpokeHighs G H).card := card_pos.mpr ⟨u, hu⟩
  have hIso := c.small_eights_isolated hAlpha hFew
  let g : SmallEightGrades G H := ⟨hIso, hSeven,
    fun _ hv => c.twelve_grade_le_eleven_of_isolate hIso hAlpha ha hv,
    fun _ hv hb => c.twelve_grade_eleven_shape_of_isolate hIso hAlpha ha hv hb,
    fun _ hv hb => c.twelve_grade_ten_spokes_bound_of_small_eights hIso hAlpha ha hFew hv hb⟩
  let C := (lows H).filter (Bare G u)
  let T := H.filter fun v => bareDegree G v = 11
  have hT : T.card ≤ 3 := c.small_isolated_eleven_class_le_three g ha
  have hC8 : C.card = 8 := (mem_filter.mp hu).2
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hLow (v : Fin 67) (hv : v ∈ C) : v ∉ H := (mem_sdiff.mp (mem_filter.mp hv).1).2
  have hBare (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  have hRetain {B J : Finset (Fin 67)} (hBC : B ⊆ C) (hBJ : B ⊆ J) :
      B.card ≤ bareContacts G (J \ H) u := card_le_card (show B ⊆ (J \ H).filter (Bare G u) from
        fun v hv => mem_filter.mpr ⟨mem_sdiff.mpr ⟨hBJ hv, hLow v (hBC hv)⟩, hBare v (hBC hv)⟩)
  have hDom (x : Fin 67) (hx : x ∉ C) : ∃ a ∈ C, G.Adj x a := by
    by_contra! hMiss
    let J := insert x C
    have hJ : G.IsIndepSet J := indep_insert_of_misses hC hMiss
    have hJ9 : J.card = 9 := by change (insert x C).card = 9; rw [card_insert_of_notMem hx, hC8]
    have hOne : J ∩ H ⊆ {x} := fun v hv => mem_singleton.mpr
      ((mem_insert.mp (mem_inter.mp hv).1).resolve_right (fun h => hLow v h (mem_inter.mp hv).2))
    have hWidth : (J ∩ H).card ≤ 1 := by simpa using card_le_card hOne
    have hKeep := hRetain (B := C) (J := J) Subset.rfl (fun _ hv => mem_insert_of_mem hv)
    have := (c.small_isolated_nine_rigidity g hAlpha hFew hu hJ hJ9 (by omega) (by omega)).1
    omega
  have hCliques (a : Fin 67) (ha : a ∈ C) (x y : Fin 67)
      (hx : OrdinaryPrivateAt G C a x) (hy : OrdinaryPrivateAt G C a y)
      (hxT : x ∉ T) (_ : y ∉ T) (hne : x ≠ y) : G.Adj x y := by
    by_contra hMiss
    let B := C.erase a
    let J := insert x (insert y B)
    have hB : G.IsIndepSet B := hC.mono (coe_subset.mpr (erase_subset _ _))
    have hY : G.IsIndepSet (insert y B : Finset (Fin 67)) :=
      indep_insert_of_misses hB fun v hv => hy.2.2 v (mem_erase.mp hv).2 (mem_erase.mp hv).1
    have hJ : G.IsIndepSet J := indep_insert_of_misses hY fun v hv => by
      rcases mem_insert.mp hv with rfl | h
      · exact hMiss
      · exact hx.2.2 v (mem_erase.mp h).2 (mem_erase.mp h).1
    have hB7 : B.card = 7 := by change (C.erase a).card = 7; rw [card_erase_of_mem ha, hC8]
    have hyB : y ∉ B := fun h => hy.1 (erase_subset _ _ h)
    have hxY : x ∉ insert y B := fun h => (mem_insert.mp h).elim hne (fun h => hx.1 (erase_subset _ _ h))
    have hJ9 : J.card = 9 := by
      change (insert x (insert y B)).card = 9
      rw [card_insert_of_notMem hxY, card_insert_of_notMem hyB, hB7]
    have hKeep : B.card ≤ bareContacts G (J \ H) u :=
      hRetain (J := J) (erase_subset a C) (fun _ hv => mem_insert_of_mem (mem_insert_of_mem hv))
    have hPair : J ∩ H ⊆ {x, y} := by
      intro v hv
      obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvJ with h | h
      · exact mem_insert.mpr (Or.inl h)
      · rcases mem_insert.mp h with h | h
        · exact mem_insert.mpr (Or.inr (mem_singleton.mpr h))
        · exact (hLow v (erase_subset _ _ h) hvH).elim
    have hWidth : (J ∩ H).card ≤ 2 := by simpa [hne] using card_le_card hPair
    obtain ⟨hSize, hGrades⟩ := c.small_isolated_nine_rigidity g hAlpha hFew hu hJ hJ9 hWidth (by omega)
    have hxH : x ∈ H := by
      by_contra hNot
      have hOne : J ∩ H ⊆ {y} := by
        intro v hv
        exact (mem_insert.mp (hPair hv)).resolve_left fun h => hNot (h ▸ (mem_inter.mp hv).2)
      have hCard : (J ∩ H).card ≤ 1 := by simpa using card_le_card hOne
      omega
    exact hxT (mem_filter.mpr ⟨hxH, hGrades x (mem_inter.mpr ⟨mem_insert_self _ _, hxH⟩)⟩)
  have huC : u ∉ C := fun h => G.irrefl (hBare u h).1
  have hCount := dominating_eight_private_holders hC8 hC huC hDom (fun v hv => (hBare v hv).1)
    (fun v _ => c.degree_le_thirteen v)
  have hCap := private_holders_with_exceptions (T := T) c.many.fourFree hCliques
  omega

#print axioms Context.impossible_of_small_isolated_eight_spoke_class

end Erdos151.Order67.TwelveHighUpper
