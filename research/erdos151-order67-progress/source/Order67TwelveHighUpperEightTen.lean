import Order67TwelveHighUpperInitial
import Order67HighTerminals

/-! The saturated twelve-row excludes grade ten at eight low spokes. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective step_high_bound retained_center_contact)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
noncomputable def eightTenHighs (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) :
    Finset (Fin 67) := H.filter fun v => spokes G H v = 8 ∧ bareDegree G v = 10

open Classical in
noncomputable def exclusiveLows (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (u : Fin 67) :
    Finset (Fin 67) := (lows H).filter fun x => Bare G u x ∧ ∀ v ∈ H, Bare G v x → v = u

open Classical in
theorem Context.no_eleven_width_three_retaining_eight (c : Context G H)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H) (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card ≤ 3) (hRetain : 8 ≤ bareContacts G (I \ H) u) : False := by
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ12 : J.card = 12 := hStep.size.trans (by rw [hI11])
    have hJWidth := step_high_bound (H := H) hStep
    have hKeep := low_contacts_drop_at_most_one (H := H) u hStep
    exact c.no_twelve_width_five_retaining_seven hu hJ hJ12 (by omega) (by omega)
  exact c.no_local_eleven_width_four_retaining_seven hu hI hI11 hLocal (by omega) (by omega)

open Classical in
theorem Context.eight_ten_pure (c : Context G H) {u : Fin 67} (hu : u ∈ eightTenHighs G H) :
    ∀ v, G.Adj u v → Bare G u v := by
  obtain ⟨huH, hu8, hu10⟩ := mem_filter.mp hu
  intro v huv
  by_contra hNot
  let B := bareRow G u
  let I := insert v B
  have hvB : v ∉ B := fun h => hNot (mem_filter.mp h).2
  have hB : G.IsIndepSet B := bare_row_independent u
  have hI : G.IsIndepSet I := indep_insert_of_misses hB (fun x hx hvx =>
    (mem_filter.mp hx).2.2 ⟨v, huv.symm, hvx⟩)
  have hB10 : B.card = 10 := (bare_row_card u).trans hu10
  have hI11 : I.card = 11 := by rw [show I = insert v B from rfl, card_insert_of_notMem hvB, hB10]
  have hWidth : (B ∩ H).card = 2 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = _ at hCut
    omega
  have hISub : I ∩ H ⊆ insert v (B ∩ H) := by
    intro x hx
    obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
    rcases mem_insert.mp hxI with rfl | hxB
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_inter.mpr ⟨hxB, hxH⟩)
  have hIWidth := (card_le_card hISub).trans (card_insert_le _ _)
  have hLow : (B \ H).card = 8 := by have := card_sdiff_add_card_inter B H; omega
  have hLowSub : B \ H ⊆ (I \ H).filter (Bare G u) := fun x hx =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩,
      (mem_filter.mp (mem_sdiff.mp hx).1).2⟩
  have hKeep := card_le_card hLowSub
  change (B \ H).card ≤ bareContacts G (I \ H) u at hKeep
  exact c.no_eleven_width_three_retaining_eight huH hI hI11 (by omega) (by omega)

open Classical in
structure EightTenTerminal (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67))
    (u : Fin 67) (I : Finset (Fin 67)) : Prop where
  independent : G.IsIndepSet I
  size : I.card = 12
  width : (I ∩ H).card = 6
  types : I ∩ H ⊆ eightTenHighs G H
  oldHighs : H.filter (Bare G u) ⊆ I ∩ H
  exclusive : I \ H ⊆ exclusiveLows G H u

open Classical in
theorem Context.eight_ten_terminal (c : Context G H) {u : Fin 67} (hu : u ∈ eightTenHighs G H) :
    ∃ I, EightTenTerminal G H u I := by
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
    have hFloor : 63 ≤ effective G B :=
      effective_floor_at_local_ten c.many.fourFree c.many.no14 hB hLocal hB10
    have hRaw := (c.many.bare_chain_budgets (I := B) huH hB (.refl B) (by omega)).2
    have hCap := independent_bare_sum_high_low_cap c.many.lowGrade (I := B) (r := 13)
      (fun v _ => (bare_degree_le_independence_number G v).trans c.alpha)
    omega
  obtain ⟨J, hJ, hBJ⟩ := exists_ordinary_enlargement_step hB hBNo
  have hJ11 : J.card = 11 := hBJ.size.trans (by rw [hB10])
  have hJWidth := step_high_bound (H := H) hBJ
  have hJKeep := low_contacts_drop_at_most_one (H := H) u hBJ
  have hJNo : ¬ OrdinaryLocal G J := fun hLocal =>
    c.no_local_eleven_width_four_retaining_seven huH hJ hJ11 hLocal (by omega) (by omega)
  obtain ⟨I, hI, hJI⟩ := exists_ordinary_enlargement_step hJ hJNo
  have hI12 : I.card = 12 := hJI.size.trans (by rw [hJ11])
  have hIWidth := step_high_bound (H := H) hJI
  have hIKeep := low_contacts_drop_at_most_one (H := H) u hJI
  have hQ : 6 ≤ bareContacts G (I \ H) u := by omega
  have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨K, hK, hIK⟩ := exists_ordinary_enlargement_step hI hNot
    have hK13 : K.card = 13 := hIK.size.trans (by rw [hI12])
    have hKWidth := step_high_bound (H := H) hIK
    have hKKeep := low_contacts_drop_at_most_one (H := H) u hIK
    have huK := omitted_of_positive_low_contacts hK (by omega : 0 < bareContacts G (K \ H) u)
    have hFloor : 95 ≤ effective G K := effective_floor_at_independent_thirteen c.many.no14 hK hK13
    have hMark := c.marked_budget hK (mem_sdiff.mpr ⟨huH, huK⟩)
    omega
  have hFloor : 84 ≤ effective G I :=
    effective_floor_at_local_twelve c.many.fourFree c.many.no14 hI hLocal hI12
  have hMark := c.marked_budget hI (mem_sdiff.mpr ⟨huH, huI⟩)
  have hWidth : (I ∩ H).card = 6 := by omega
  have hD : spokeDeficit G H I = 0 := by omega
  have hShort : markedShortage G H I u = 0 := by omega
  have hLow : (I \ H).card = 6 := by have := card_sdiff_add_card_inter I H; omega
  have hSpoke (v : Fin 67) (hv : v ∈ I ∩ H) : spokes G H v = 8 := by
    have hOne := single_le_sum (s := I ∩ H) (f := fun v => 8 - spokes G H v)
      (fun _ _ => Nat.zero_le _) hv
    change _ ≤ spokeDeficit G H I at hOne
    have hCap := c.many.spokesCap v (mem_inter.mp hv).2
    omega
  have hGrade (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 10 :=
    c.many.eight_spoke_grade_le_ten c.alpha (mem_inter.mp hv).2 (hSpoke v hv)
  have hRawCap := independent_bare_sum_high_low_cap c.many.lowGrade (I := I) (r := 10) hGrade
  have hChain : EnlargementChain (bareRow G u) I 2 :=
    .step hBJ.size hBJ.lost (.step hJI.size hJI.lost (.refl I))
  have hRawFloor := (c.many.bare_chain_budgets huH hI hChain (by omega)).2
  have hTypes : I ∩ H ⊆ eightTenHighs G H := by
    intro v hv
    refine mem_filter.mpr ⟨(mem_inter.mp hv).2, hSpoke v hv, ?_⟩
    by_contra hNe
    have hSum := sum_lt_sum (s := I ∩ H) hGrade ⟨v, hv, lt_of_le_of_ne (hGrade v hv) hNe⟩
    rw [sum_const, smul_eq_mul, hWidth] at hSum
    have hSplit := c.many.raw_partition_bound I
    omega
  have hOldHigh : H.filter (Bare G u) ⊆ I ∩ H := by
    have hGain := enlargement_chain_high_count (H := H) hChain
    change (I ∩ H).card + ((B ∩ H) \ I).card ≤ (B ∩ H).card + 2 * 2 at hGain
    have hLost : ((B ∩ H) \ I).card = 0 := by omega
    have hKeep := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost)
    intro v hv
    obtain ⟨hvH, huv⟩ := mem_filter.mp hv
    exact mem_inter.mpr ⟨hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v, huv⟩, hvH⟩), hvH⟩
  have hOld (v : Fin 67) (hv : v ∈ bareRow G u) : Bare G u v := (mem_filter.mp hv).2
  obtain ⟨_, hFull⟩ := retained_center_contact hOld hI hChain (by
    change 2 < bareDegree G u
    omega)
  rw [bare_row_card] at hFull
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hOne := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  have hE : (∑ v ∈ univ \ I, (bareContacts G I v - 2)) = bareContacts G I u - 2 := by omega
  have hSelectedLow : (I \ H).filter (Bare G u) = I \ H := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    change (I \ H).card ≤ bareContacts G (I \ H) u
    omega
  have hOmitted : (H \ I).erase u = H \ insert u I := by
    ext v
    simp only [mem_erase, mem_sdiff, mem_insert, not_or]
    tauto
  have hShort' : (∑ v ∈ H \ insert u I, (2 - bareContacts G (I ∩ H) v)) = 0 := by
    simpa only [markedShortage, hOmitted] using hShort
  refine ⟨I, hI, hI12, hWidth, hTypes, hOldHigh, ?_⟩
  intro x hx
  have hxOld : x ∈ (I \ H).filter (Bare G u) := by rwa [hSelectedLow]
  have hux : Bare G u x := (mem_filter.mp hxOld).2
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩, hux, ?_⟩
  intro v hvH hvx
  by_contra hne
  have hvI : v ∉ I := fun h => hI h (mem_sdiff.mp hx).1 hvx.1.ne hvx.1
  have hvO : v ∈ H \ insert u I := mem_sdiff.mpr ⟨hvH, by simp [hne, hvI]⟩
  have hZero := (bareContacts_eq_two_of_concentrated_excess_and_no_shortage huI hvO hE hShort').2
  have hPos : 0 < bareContacts G (I \ H) v := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hvx⟩⟩
  omega

open Classical in
theorem Context.eight_spoke_grade_le_nine (c : Context G H) {u : Fin 67} (hu : u ∈ H)
    (hu8 : spokes G H u = 8) : bareDegree G u ≤ 9 := by
  by_contra! hBig
  have hu10 : bareDegree G u = 10 := by
    have := c.many.eight_spoke_grade_le_ten c.alpha hu hu8
    omega
  let P := eightTenHighs G H
  have huP : u ∈ P := mem_filter.mpr ⟨hu, hu8, hu10⟩
  have hPH : P ⊆ H := filter_subset _ _
  obtain ⟨I, hI⟩ := c.eight_ten_terminal huP
  have hRegular (v : Fin 67) (hv : v ∈ P) : (P.filter (Bare G v)).card = 2 := by
    obtain ⟨J, hJ⟩ := c.eight_ten_terminal hv
    have hOld := hJ.oldHighs.trans hJ.types
    have hEqual : P.filter (Bare G v) = H.filter (Bare G v) := by
      ext x
      simp only [mem_filter]
      exact ⟨fun h => ⟨hPH h.1, h.2⟩, fun h => ⟨hOld (mem_filter.mpr h), h.2⟩⟩
    rw [hEqual]
    obtain ⟨_, hv8, hv10⟩ := mem_filter.mp hv
    obtain ⟨hSum, hWidth⟩ := bare_row_cut (G := G) (H := H) v
    change _ = (H.filter (Bare G v)).card at hWidth
    omega
  have hHalf := twice_card_le_of_independent_in_bare_two_regular hI.types
    (fun v hv w hw hvw => hI.independent (mem_inter.mp hv).1 (mem_inter.mp hw).1 hvw.1.ne hvw.1)
    hRegular
  change 2 * (I ∩ H).card ≤ P.card at hHalf
  have hSize := hI.width
  have hAll : P = H := eq_of_subset_of_card_le hPH (by rw [c.twelve]; omega)
  have hLowSix (v : Fin 67) (hv : v ∈ H) : 6 ≤ (exclusiveLows G H v).card := by
    obtain ⟨J, hJ⟩ := c.eight_ten_terminal (hAll.symm ▸ hv)
    have hPart := card_sdiff_add_card_inter J H
    have hLe := card_le_card hJ.exclusive
    have hJ12 := hJ.size
    have hWidth := hJ.width
    omega
  have hDisjoint : (H : Set (Fin 67)).PairwiseDisjoint (exclusiveLows G H) := by
    intro v hv w hw hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hne ((mem_filter.mp hy).2.2 v hv (mem_filter.mp hx).2.1)
  have hSub : H.biUnion (exclusiveLows G H) ⊆ lows H := by
    intro x hx
    obtain ⟨v, _, hxv⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hxv).1
  have hCount := card_le_card hSub
  rw [card_biUnion hDisjoint] at hCount
  have hSum := sum_le_sum (s := H) hLowSix
  rw [sum_const, smul_eq_mul, c.twelve] at hSum
  have hLow : (lows H).card = 55 := by simp [lows, card_sdiff, c.twelve]
  omega

theorem eight_spoke_grade_le_nine (hFourFree : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hHigh : H.card = 12)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hAlpha : G.indepNum ≤ 13) {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) :
    bareDegree G u ≤ 9 :=
  (⟨⟨hFourFree, hNo14, by omega, hLow, hSpokes⟩, hHigh, hAlpha⟩ : Context G H).eight_spoke_grade_le_nine hu hu8

#print axioms Context.eight_ten_terminal
#print axioms eight_spoke_grade_le_nine

end Erdos151.Order67.TwelveHighUpper
