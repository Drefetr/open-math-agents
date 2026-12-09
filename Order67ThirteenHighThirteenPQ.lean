import Order67ThirteenHighThirteenInitial
import Order67ThirteenHighThirteenGrades
import Order67TwelveHighUpperEightTen
import Order67RetainedBudget

/-!
# Thirteen highs at independence thirteen: terminals for `(b,c) = (10,8)` and `(11,7)`

Let `P` denote `(b,c) = (10,8)` and `Q` denote `(b,c) = (11,7)`.  At `H.card = 13`
and `G.indepNum ≤ 13`:

* any twelve-set about an omitted hub `u ∈ H` with `r ≥ 6` retained low bare
  spokes and `t ≤ 6` selected highs is `OrdinaryLocal` and has
  `spokeDeficit(I) + markedShortage(I, u) + bareRemainingExcess(I, u) ≤ 2 + t - r`;
* a hub `s ∈ P` has an order-twelve local terminal `I` with `t = 6`, `r = 6`,
  `spokeDeficit(I) ≤ 2`, retaining both high bare spokes of `s`, and yielding at
  least `4 + spokeDeficit(I)` exclusive low bare spokes of `s`;
* a hub `s ∈ Q` has an order-twelve local terminal `I` with `t = 6`, `r = 6`,
  `spokeDeficit(I) = 2`, retaining all four high bare spokes of `s`, selecting
  four vertices of `P` and two vertices of `Q`, and yielding six exclusive low
  bare spokes of `s`;
* the exclusive-low capacity bound `F - |X ∩ I| ≤ 5 * (13 - t)` for a maximum
  thirteen-set `I` then forces `Q = ∅`.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective step_high_bound
  retained_center_contact)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  omitted_of_positive_low_contacts low_contacts_drop_at_most_one eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem reverse_bare_pq {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨v, hvy, hvx⟩ => h.2 ⟨v, hvx, hvy⟩⟩

open Classical in
/-- The set of `(b,c) = (11,7)` highs. -/
noncomputable def sevenElevenHighs (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) :
    Finset (Fin 67) := H.filter fun v => spokes G H v = 7 ∧ bareDegree G v = 11

open Classical in
/-- At thirteen highs, a maximum thirteen-set omitting a high `u` with high
width at most eight retains at most four low bare spokes of `u`. -/
theorem thirteen_retained_lows_le_four_of_width_eight
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI13 : I.card = 13) (hu : u ∈ H \ I)
    (hWidth : (I ∩ H).card ≤ 8) :
    bareContacts G (I \ H) u ≤ 4 := by
  let c : Erdos151.Order67.ManyHigh.Context G H := ⟨hG, hNo14, by omega, hLow, hSpokes⟩
  have hFloor : 95 ≤ effective G I := effective_floor_at_independent_thirteen hNo14 hI hI13
  have hMark := c.marked_budget hI hu
  change effective G I + bareContacts G (I \ H) u + spokeDeficit G H I +
    markedShortage G H I u ≤ 5 * I.card + 2 * H.card + (I ∩ H).card at hMark
  omega

#print axioms thirteen_retained_lows_le_four_of_width_eight

open Classical in
/-- Any independent twelve-set retaining at least six low bare spokes of a high
`u` and selecting at most six highs is `OrdinaryLocal` and satisfies the
retained-cap bound `spokeDeficit + markedShortage + bareRemainingExcess ≤ 2 + t - r`. -/
theorem twelve_local_and_budget_of_width_six_retaining_six
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card ≤ 6) (hRetain : 6 ≤ bareContacts G (I \ H) u) :
    OrdinaryLocal G I ∧
      spokeDeficit G H I + markedShortage G H I u + bareRemainingExcess G H I u +
        bareContacts G (I \ H) u ≤ 2 + (I ∩ H).card := by
  have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ13 : J.card = 13 := hStep.size.trans (by rw [hI12])
    have hDrop := low_contacts_drop_at_most_one (H := H) u hStep
    have hJWidth := step_high_bound (H := H) hStep
    have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
    have hCap := thirteen_retained_lows_le_four_of_width_eight hG hNo14 hH hLow hSpokes
      hJ hJ13 (mem_sdiff.mpr ⟨hu, huJ⟩) (by omega)
    omega
  have hFloor : 84 ≤ effective G I :=
    effective_floor_at_local_twelve hG hNo14 hI hLocal hI12
  have hBudget := bare_terminal_remaining_excess_cap hI hu huI
    (fun v hv => hLow v (mem_sdiff.mp hv).2)
    (fun v hv => hSpokes v (mem_inter.mp hv).2) hFloor
  change 84 + bareContacts G (I \ H) u + spokeDeficit G H I +
    markedShortage G H I u + bareRemainingExcess G H I u ≤
      5 * I.card + (I ∩ H).card + 2 * H.card at hBudget
  have hSharp : spokeDeficit G H I + markedShortage G H I u + bareRemainingExcess G H I u +
      bareContacts G (I \ H) u ≤ 2 + (I ∩ H).card := by omega
  exact ⟨hLocal, hSharp⟩

#print axioms twelve_local_and_budget_of_width_six_retaining_six

open Classical in
/-- Under `H.card = 13` and `G.indepNum ≤ 13`, the raw bare-degree sum of any set
`I` is at most `5 * |I| + 5 * |I ∩ H| + spokeDeficit(I)`. -/
theorem raw_deficit_budget_thirteen
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum ≤ 13)
    (I : Finset (Fin 67)) :
    (∑ v ∈ I, bareDegree G v) ≤ 5 * I.card + 5 * (I ∩ H).card + spokeDeficit G H I := by
  let c : Erdos151.Order67.ManyHigh.Context G H := ⟨hG, hNo14, by omega, hLow, hSpokes⟩
  have hEach (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 10 + (8 - spokes G H v) := by
    have := c.grade_add_spokes_le_eighteen hAlpha (mem_inter.mp hv).2
    omega
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hSum
  change _ ≤ (I ∩ H).card * 10 + spokeDeficit G H I at hSum
  have hRaw := c.raw_partition_bound I
  have hPart := card_sdiff_add_card_inter I H
  omega

#print axioms raw_deficit_budget_thirteen

open Classical in
/-- No local eleven-set obtained in one enlargement step from the bare row of a
`(10,8)` high `u` can occur at thirteen highs. -/
theorem no_local_eleven_after_eight_ten_row
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum ≤ 13)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hu10 : bareDegree G u = 10)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) (hLocal : OrdinaryLocal G I)
    (hStep : OrdinaryEnlargementStep G (bareRow G u) I) : False := by
  let c : Erdos151.Order67.ManyHigh.Context G H := ⟨hG, hNo14, by omega, hLow, hSpokes⟩
  have hChain : EnlargementChain (bareRow G u) I 1 := .step hStep.size hStep.lost (.refl I)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven hG hNo14 hI hLocal hI11
  obtain ⟨hMark, hRaw⟩ := c.bare_chain_budgets (I := I) hu hI hChain (by omega)
  change effective G I + (spokes G H u - 1) + spokeDeficit G H I +
    markedShortage G H I u ≤ 5 * I.card + 2 * H.card + (I ∩ H).card at hMark
  change effective G I + (bareDegree G u - 1 - 2) ≤ ∑ v ∈ I, bareDegree G v at hRaw
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (bareRow G u ∩ H).card + spokes G H u = bareDegree G u at hCut
  have hWidth := step_high_bound (H := H) hStep
  have hCap := raw_deficit_budget_thirteen hG hNo14 hH hLow hSpokes hAlpha I
  omega

#print axioms no_local_eleven_after_eight_ten_row

open Classical in
/-- In a twelve-set `I` omitting `u`, at least
`bareContacts G (I \ H) u - (markedShortage G H I u + bareRemainingExcess G H I u)`
retained low bare spokes of `u` are exclusive to `u` among all highs. -/
theorem exclusive_lows_ge_of_retained_minus_capacity
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) :
    bareContacts G (I \ H) u - (markedShortage G H I u + bareRemainingExcess G H I u) ≤
      (exclusiveLows G H u).card := by
  let R := bareRetainedLows G H I u
  let B := R \ exclusiveLows G H u
  have hR : R.card = bareContacts G (I \ H) u := rfl
  have hTotal := sum_bareContacts_retained_le_shortage_add_remaining_excess (M := H)
    (m := u) hI (Subset.rfl : H ⊆ H)
  change (∑ w ∈ H.erase u, bareContacts G R w) ≤ markedShortage G H I u + _ at hTotal
  rw [sum_bareContacts_comm (H.erase u) R] at hTotal
  have hBad (x : Fin 67) (hx : x ∈ B) : 1 ≤ bareContacts G (H.erase u) x := by
    obtain ⟨hxR, hxE⟩ := mem_sdiff.mp hx
    obtain ⟨hxLow, hux⟩ := mem_filter.mp hxR
    by_contra! hNone
    have hOnly (w : Fin 67) (hwH : w ∈ H) (hwx : Bare G w x) : w = u := by
      by_contra hne
      have hPos : 0 < bareContacts G (H.erase u) x :=
        card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hwH⟩, reverse_bare_pq hwx⟩⟩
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

#print axioms exclusive_lows_ge_of_retained_minus_capacity

open Classical in
/-- Structure of the order-twelve terminal at a `(b,c) = (10,8)` high at thirteen highs. -/
structure EightTenThirteenTerminal (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67))
    (u : Fin 67) (I : Finset (Fin 67)) : Prop where
  independent : G.IsIndepSet I
  localRow : OrdinaryLocal G I
  size : I.card = 12
  width : (I ∩ H).card = 6
  retain : bareContacts G (I \ H) u = 6
  oldHighs : H.filter (Bare G u) ⊆ I ∩ H
  budget : spokeDeficit G H I + markedShortage G H I u + bareRemainingExcess G H I u ≤ 2
  highSum : 60 ≤ ∑ v ∈ I ∩ H, bareDegree G v
  exclusiveCount : 4 + spokeDeficit G H I ≤ (exclusiveLows G H u).card

open Classical in
/-- Every `(10,8)` high `u` at thirteen highs has an `EightTenThirteenTerminal`. -/
theorem eight_ten_thirteen_terminal
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum ≤ 13)
    {u : Fin 67} (hu : u ∈ eightTenHighs G H) :
    ∃ I, EightTenThirteenTerminal G H u I := by
  let c : Erdos151.Order67.ManyHigh.Context G H := ⟨hG, hNo14, by omega, hLow, hSpokes⟩
  obtain ⟨huH, hu8, hu10⟩ := mem_filter.mp hu
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB10 : B.card = 10 := (bare_row_card u).trans hu10
  have hBWidth : (B ∩ H).card = 2 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = _ at hCut
    omega
  have hBPart := card_sdiff_add_card_inter B H
  have hBQ : bareContacts G (B \ H) u = 8 := by
    have hOld (v : Fin 67) (hv : v ∈ B \ H) : Bare G u v := (mem_filter.mp (mem_sdiff.mp hv).1).2
    change ((B \ H).filter (Bare G u)).card = _
    rw [filter_eq_self.mpr hOld]
    omega
  have hBNo : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hFloor : 63 ≤ effective G B := effective_floor_at_local_ten hG hNo14 hB hLocal hB10
    have hRaw := (c.bare_chain_budgets (I := B) huH hB (.refl B) (by omega)).2
    have hCap := independent_bare_sum_high_low_cap hLow (I := B) (r := 13)
      (fun v _ => (bare_degree_le_independence_number G v).trans hAlpha)
    omega
  obtain ⟨J, hJ, hBJ⟩ := exists_ordinary_enlargement_step hB hBNo
  have hJ11 : J.card = 11 := hBJ.size.trans (by rw [hB10])
  have hJNo : ¬ OrdinaryLocal G J := fun hLocal =>
    no_local_eleven_after_eight_ten_row hG hNo14 hH hLow hSpokes hAlpha huH hu8 hu10 hJ hJ11 hLocal hBJ
  obtain ⟨I, hI, hJI⟩ := exists_ordinary_enlargement_step hJ hJNo
  have hI12 : I.card = 12 := hJI.size.trans (by rw [hJ11])
  have hChain : EnlargementChain (bareRow G u) I 2 :=
    .step hBJ.size hBJ.lost (.step hJI.size hJI.lost (.refl I))
  have hGain := enlargement_chain_high_count (H := H) hChain
  change (I ∩ H).card + ((B ∩ H) \ I).card ≤ (B ∩ H).card + 2 * 2 at hGain
  have hJKeep := low_contacts_drop_at_most_one (H := H) u hBJ
  have hIKeep := low_contacts_drop_at_most_one (H := H) u hJI
  have hQ : 6 ≤ bareContacts G (I \ H) u := by omega
  obtain ⟨hLocal, hBudget⟩ := twelve_local_and_budget_of_width_six_retaining_six
    hG hNo14 hH hLow hSpokes huH hI hI12 (by omega) hQ
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve hG hNo14 hI hLocal hI12
  have hRawFloor := (c.bare_chain_budgets huH hI hChain (by omega)).2
  have hCap := raw_deficit_budget_thirteen hG hNo14 hH hLow hSpokes hAlpha I
  change effective G I + (bareDegree G u - 2 - 2) ≤ ∑ v ∈ I, bareDegree G v at hRawFloor
  have hWidth : (I ∩ H).card = 6 := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hQLe : bareContacts G (I \ H) u ≤ (I \ H).card := card_le_card (filter_subset _ _)
  have hRetain6 : bareContacts G (I \ H) u = 6 := by omega
  have hBud2 : spokeDeficit G H I + markedShortage G H I u + bareRemainingExcess G H I u ≤ 2 := by omega
  have hOldHigh : H.filter (Bare G u) ⊆ I ∩ H := by
    have hLost : ((B ∩ H) \ I).card = 0 := by omega
    have hKeep := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost)
    intro v hv
    obtain ⟨hvH, huv⟩ := mem_filter.mp hv
    exact mem_inter.mpr ⟨hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v, huv⟩, hvH⟩), hvH⟩
  have hHighSum : 60 ≤ ∑ v ∈ I ∩ H, bareDegree G v := by
    have hRawPart := c.raw_partition_bound I
    omega
  have hExcl := exclusive_lows_ge_of_retained_minus_capacity (H := H) (I := I) (u := u) hI
  refine ⟨I, hI, hLocal, hI12, hWidth, hRetain6, hOldHigh, hBud2, hHighSum, by omega⟩

#print axioms eight_ten_thirteen_terminal

open Classical in
/-- Structure of the order-twelve terminal at a `(b,c) = (11,7)` high at thirteen highs. -/
structure SevenElevenThirteenTerminal (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67))
    (u : Fin 67) (I : Finset (Fin 67)) : Prop where
  independent : G.IsIndepSet I
  localRow : OrdinaryLocal G I
  size : I.card = 12
  width : (I ∩ H).card = 6
  retain : bareContacts G (I \ H) u = 6
  oldHighs : H.filter (Bare G u) ⊆ I ∩ H
  types : I ∩ H ⊆ eightTenHighs G H ∪ sevenElevenHighs G H
  countP : (I ∩ eightTenHighs G H).card = 4
  countQ : (I ∩ sevenElevenHighs G H).card = 2
  shortageZero : markedShortage G H I u = 0
  exclusiveCount : 6 ≤ (exclusiveLows G H u).card

open Classical in
/-- Every `(11,7)` high `u` at thirteen highs has a `SevenElevenThirteenTerminal`. -/
theorem seven_eleven_thirteen_terminal
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum ≤ 13)
    {u : Fin 67} (hu : u ∈ sevenElevenHighs G H) :
    ∃ I, SevenElevenThirteenTerminal G H u I := by
  let c : Erdos151.Order67.ManyHigh.Context G H := ⟨hG, hNo14, by omega, hLow, hSpokes⟩
  obtain ⟨huH, hu7, hu11⟩ := mem_filter.mp hu
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB11 : B.card = 11 := (bare_row_card u).trans hu11
  have hBWidth : (B ∩ H).card = 4 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = _ at hCut
    omega
  have hBPart := card_sdiff_add_card_inter B H
  have hBQ : bareContacts G (B \ H) u = 7 := by
    have hOld (v : Fin 67) (hv : v ∈ B \ H) : Bare G u v := (mem_filter.mp (mem_sdiff.mp hv).1).2
    change ((B \ H).filter (Bare G u)).card = _
    rw [filter_eq_self.mpr hOld]
    omega
  have hBNo : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hFloor : 74 ≤ effective G B := effective_floor_at_local_eleven hG hNo14 hB hLocal hB11
    obtain ⟨hMark, hRaw⟩ := c.bare_chain_budgets (I := B) huH hB (.refl B) (by omega)
    change effective G B + (spokes G H u - 0) + spokeDeficit G H B +
      markedShortage G H B u ≤ 5 * B.card + 2 * H.card + (B ∩ H).card at hMark
    change effective G B + (bareDegree G u - 0 - 2) ≤ ∑ v ∈ B, bareDegree G v at hRaw
    have hCap := raw_deficit_budget_thirteen hG hNo14 hH hLow hSpokes hAlpha B
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hB hBNo
  have hI12 : I.card = 12 := hStep.size.trans (by rw [hB11])
  have hChain : EnlargementChain (bareRow G u) I 1 := .step hStep.size hStep.lost (.refl I)
  have hGain := enlargement_chain_high_count (H := H) hChain
  change (I ∩ H).card + ((B ∩ H) \ I).card ≤ (B ∩ H).card + 2 * 1 at hGain
  have hIKeep := low_contacts_drop_at_most_one (H := H) u hStep
  have hQ : 6 ≤ bareContacts G (I \ H) u := by omega
  obtain ⟨hLocal, hBudget⟩ := twelve_local_and_budget_of_width_six_retaining_six
    hG hNo14 hH hLow hSpokes huH hI hI12 (by omega) hQ
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve hG hNo14 hI hLocal hI12
  have hRawFloor := (c.bare_chain_budgets huH hI hChain (by omega)).2
  change effective G I + (bareDegree G u - 1 - 2) ≤ ∑ v ∈ I, bareDegree G v at hRawFloor
  have hCap := raw_deficit_budget_thirteen hG hNo14 hH hLow hSpokes hAlpha I
  have hWidth : (I ∩ H).card = 6 := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hQLe : bareContacts G (I \ H) u ≤ (I \ H).card := card_le_card (filter_subset _ _)
  have hRetain6 : bareContacts G (I \ H) u = 6 := by omega
  have hDelta2 : spokeDeficit G H I = 2 := by omega
  have hShort0 : markedShortage G H I u = 0 := by omega
  have hRem0 : bareRemainingExcess G H I u = 0 := by omega
  have hOldHigh : H.filter (Bare G u) ⊆ I ∩ H := by
    have hLost : ((B ∩ H) \ I).card = 0 := by omega
    have hKeep := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost)
    intro v hv
    obtain ⟨hvH, huv⟩ := mem_filter.mp hv
    exact mem_inter.mpr ⟨hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v, huv⟩, hvH⟩), hvH⟩
  have hRawPart := c.raw_partition_bound I
  change (∑ v ∈ I, bareDegree G v) ≤ 5 * (I \ H).card + ∑ v ∈ I ∩ H, bareDegree G v at hRawPart
  have hHighSum62 : 62 ≤ ∑ v ∈ I ∩ H, bareDegree G v := by omega
  -- Every v in I ∩ H satisfies bareDegree v <= 10 + (8 - spokes v), and the sum of RHS is 60 + Δ = 62!
  have hEach (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 10 + (8 - spokes G H v) := by
    have := c.grade_add_spokes_le_eighteen hAlpha (mem_inter.mp hv).2
    omega
  have hSumRhs : (∑ v ∈ I ∩ H, (10 + (8 - spokes G H v))) = 62 := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, hWidth]
    change 6 * 10 + spokeDeficit G H I = 62
    omega
  have hExact (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v = 10 + (8 - spokes G H v) := by
    apply le_antisymm (hEach v hv)
    by_contra! hLt
    have hStrict := sum_lt_sum (s := I ∩ H) hEach ⟨v, hv, hLt⟩
    rw [hSumRhs] at hStrict
    omega
  have hTypes : I ∩ H ⊆ eightTenHighs G H ∪ sevenElevenHighs G H := by
    intro v hv
    have hvH := (mem_inter.mp hv).2
    have hEx := hExact v hv
    have hSp := hSpokes v hvH
    have hDefLe : 8 - spokes G H v ≤ 2 := by
      have hOne := single_le_sum (s := I ∩ H) (f := fun w => 8 - spokes G H w)
        (fun _ _ => Nat.zero_le _) hv
      change 8 - spokes G H v ≤ spokeDeficit G H I at hOne
      omega
    have hNot12 : bareDegree G v ≠ 12 := by
      intro h12
      have := thirteen_thirteen_grade_twelve_spokes_le_five hG hNo14 hH hLow hSpokes hAlpha hvH h12
      omega
    have hCases : spokes G H v = 8 ∨ spokes G H v = 7 := by omega
    rcases hCases with h8 | h7
    · exact mem_union_left _ (mem_filter.mpr ⟨hvH, h8, by omega⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hvH, h7, by omega⟩)
  have hDisjPQ : Disjoint (I ∩ eightTenHighs G H) (I ∩ sevenElevenHighs G H) := by
    apply Finset.disjoint_left.mpr
    intro v hvP hvQ
    have h8 := (mem_filter.mp (mem_inter.mp hvP).2).2.1
    have h7 := (mem_filter.mp (mem_inter.mp hvQ).2).2.1
    omega
  have hUnionPQ : (I ∩ eightTenHighs G H) ∪ (I ∩ sevenElevenHighs G H) = I ∩ H := by
    ext v
    constructor
    · intro hv
      rcases mem_union.mp hv with hv | hv
      · exact mem_inter.mpr ⟨(mem_inter.mp hv).1, (mem_filter.mp (mem_inter.mp hv).2).1⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp hv).1, (mem_filter.mp (mem_inter.mp hv).2).1⟩
    · intro hv
      rcases mem_union.mp (hTypes hv) with hvP | hvQ
      · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hv).1, hvP⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hv).1, hvQ⟩)
  have hCardPQ : (I ∩ eightTenHighs G H).card + (I ∩ sevenElevenHighs G H).card = 6 := by
    rw [← card_union_of_disjoint hDisjPQ, hUnionPQ, hWidth]
  have hQEqDelta : (I ∩ sevenElevenHighs G H).card = spokeDeficit G H I := by
    unfold spokeDeficit
    rw [← hUnionPQ, sum_union hDisjPQ]
    have hP0 : (∑ v ∈ I ∩ eightTenHighs G H, (8 - spokes G H v)) = 0 :=
      sum_eq_zero fun v hv => by
        have h8 := (mem_filter.mp (mem_inter.mp hv).2).2.1
        omega
    have hQ1 : (∑ v ∈ I ∩ sevenElevenHighs G H, (8 - spokes G H v)) =
        (I ∩ sevenElevenHighs G H).card := by
      have hEach1 (v : Fin 67) (hv : v ∈ I ∩ sevenElevenHighs G H) : 8 - spokes G H v = 1 := by
        have h7 := (mem_filter.mp (mem_inter.mp hv).2).2.1
        omega
      rw [sum_congr rfl hEach1, sum_const, smul_eq_mul, mul_one]
    omega
  have hExcl := exclusive_lows_ge_of_retained_minus_capacity (H := H) (I := I) (u := u) hI
  refine ⟨I, hI, hLocal, hI12, hWidth, hRetain6, hOldHigh, hTypes, by omega, by omega, hShort0, by omega⟩

#print axioms seven_eleven_thirteen_terminal

end Erdos151.Order67.ThirteenHighThirteen
