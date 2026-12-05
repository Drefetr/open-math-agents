import Order67ManyHighUpperGrades

/-! Initial upper-rank restrictions for the twelve-high branch. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective step_high_bound)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

structure Context (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) where
  many : ManyHigh.Context G H
  twelve : H.card = 12
  alpha : G.indepNum ≤ 13

theorem bare_row_card (u : Fin 67) : (bareRow G u).card = bareDegree G u := rfl

open Classical in
theorem bare_row_independent (u : Fin 67) : G.IsIndepSet (bareRow G u) :=
  bareNeighbors_independent G univ u

open Classical in
theorem omitted_of_positive_low_contacts {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hPos : 0 < bareContacts G (I \ H) u) : u ∉ I := by
  intro hu
  change 0 < ((I \ H).filter (Bare G u)).card at hPos
  obtain ⟨v, hv⟩ := card_pos.mp hPos
  obtain ⟨hvL, huv⟩ := mem_filter.mp hv
  exact hI hu (mem_sdiff.mp hvL).1 huv.1.ne huv.1

open Classical in
theorem low_contacts_drop_at_most_one {I J : Finset (Fin 67)} (u : Fin 67)
    (hStep : OrdinaryEnlargementStep G I J) :
    bareContacts G (I \ H) u - 1 ≤ bareContacts G (J \ H) u := by
  let C := (I \ H).filter (Bare G u)
  have hOld : C \ J ⊆ I \ J := fun v hv =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hv).1).1).1, (mem_sdiff.mp hv).2⟩
  have hLost := (card_le_card hOld).trans hStep.lost
  have hCut := card_sdiff_add_card_inter C J
  have hNew : C ∩ J ⊆ (J \ H).filter (Bare G u) := fun v hv =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hv).2,
      (mem_sdiff.mp (mem_filter.mp (mem_inter.mp hv).1).1).2⟩, (mem_filter.mp (mem_inter.mp hv).1).2⟩
  have hLe := card_le_card hNew
  change (C ∩ J).card ≤ bareContacts G (J \ H) u at hLe
  change C.card - 1 ≤ bareContacts G (J \ H) u
  omega

open Classical in
theorem Context.marked_budget (c : Context G H) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hu : u ∈ H \ I) :
    effective G I + bareContacts G (I \ H) u + spokeDeficit G H I + markedShortage G H I u ≤
      5 * I.card + 24 + (I ∩ H).card := by
  simpa only [c.twelve] using c.many.marked_budget hI hu

open Classical in
theorem Context.raw_deficit_budget (c : Context G H) (I : Finset (Fin 67)) :
    (∑ v ∈ I, bareDegree G v) ≤ 5 * I.card + 5 * (I ∩ H).card + spokeDeficit G H I := by
  have hEach (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 10 + (8 - spokes G H v) := by
    have := c.many.grade_add_spokes_le_eighteen c.alpha (mem_inter.mp hv).2
    omega
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hSum
  change _ ≤ (I ∩ H).card * 10 + spokeDeficit G H I at hSum
  have hRaw := c.many.raw_partition_bound I
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem Context.thirteen_has_six_eight_spokes (c : Context G H) {I : Finset (Fin 67)}
    (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    6 ≤ ((I ∩ H).filter (fun v => spokes G H v = 8)).card := by
  have hWidth := (c.many.thirteen_high_width_and_eight_spokes c.alpha hI hI13).2
  rw [c.twelve] at hWidth
  omega

open Classical in
theorem Context.thirteen_retained_lows_le_five (c : Context G H) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI13 : I.card = 13) (hu : u ∈ H \ I) :
    bareContacts G (I \ H) u ≤ 5 := by
  have hFloor : 95 ≤ effective G I := effective_floor_at_independent_thirteen c.many.no14 hI hI13
  have hMark := c.marked_budget hI hu
  have hPos : 0 < (H \ I).card := card_pos.mpr ⟨u, hu⟩
  have hHigh := card_sdiff_add_card_inter H I
  rw [inter_comm H I, c.twelve] at hHigh
  omega

open Classical in
theorem Context.grade_thirteen_spokes_le_three (c : Context G H) {u : Fin 67} (hu : u ∈ H)
    (hu13 : bareDegree G u = 13) : spokes G H u ≤ 3 := by
  let I := bareRow G u
  have hI : G.IsIndepSet I := bare_row_independent u
  have hI13 : I.card = 13 := (bare_row_card u).trans hu13
  have hFloor : 95 ≤ effective G I := effective_floor_at_independent_thirteen c.many.no14 hI hI13
  have hMark := (c.many.bare_chain_budgets (I := I) hu hI (.refl I) (by omega)).1
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (I ∩ H).card + spokes G H u = _ at hCut
  rw [c.twelve] at hMark
  omega

open Classical in
theorem Context.grade_twelve_spokes_le_five (c : Context G H) {u : Fin 67} (hu : u ∈ H)
    (hu12 : bareDegree G u = 12) : spokes G H u ≤ 5 := by
  by_contra! hLarge
  have hSix : spokes G H u = 6 := by
    have := c.many.grade_twelve_spokes_le_six c.alpha hu hu12
    omega
  let I := bareRow G u
  have hI : G.IsIndepSet I := bare_row_independent u
  have hI12 : I.card = 12 := (bare_row_card u).trans hu12
  have hWidth : (I ∩ H).card = 6 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (I ∩ H).card + spokes G H u = _ at hCut
    omega
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ13 : J.card = 13 := hStep.size.trans (by rw [hI12])
    have hChain : EnlargementChain (bareRow G u) J 1 := .step hStep.size hStep.lost (.refl J)
    have hMark := (c.many.bare_chain_budgets hu hJ hChain (by omega)).1
    have hJWidth := step_high_bound (H := H) hStep
    have hFloor : 95 ≤ effective G J := effective_floor_at_independent_thirteen c.many.no14 hJ hJ13
    rw [c.twelve] at hMark
    omega
  have hFloor : 84 ≤ effective G I :=
    effective_floor_at_local_twelve c.many.fourFree c.many.no14 hI hLocal hI12
  obtain ⟨hMark, hRaw⟩ := c.many.bare_chain_budgets (I := I) hu hI (.refl I) (by omega)
  rw [c.twelve] at hMark
  have hZero : spokeDeficit G H I = 0 := by omega
  have hCap (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 10 := by
    have hOne := single_le_sum (s := I ∩ H) (f := fun v => 8 - spokes G H v)
      (fun _ _ => Nat.zero_le _) hv
    change _ ≤ spokeDeficit G H I at hOne
    have hvH := (mem_inter.mp hv).2
    have hv8 := c.many.spokesCap v hvH
    exact c.many.eight_spoke_grade_le_ten c.alpha hvH (by omega)
  have hBound := independent_bare_sum_high_low_cap c.many.lowGrade (I := I) hCap
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem Context.no_twelve_width_five_retaining_seven (c : Context G H)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H) (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card ≤ 5) (hRetain : 7 ≤ bareContacts G (I \ H) u) : False := by
  have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ13 : J.card = 13 := hStep.size.trans (by rw [hI12])
    have hDrop := low_contacts_drop_at_most_one (H := H) u hStep
    have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
    have hCap := c.thirteen_retained_lows_le_five hJ hJ13 (mem_sdiff.mpr ⟨hu, huJ⟩)
    omega
  have hFloor : 84 ≤ effective G I :=
    effective_floor_at_local_twelve c.many.fourFree c.many.no14 hI hLocal hI12
  have hMark := c.marked_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
  omega

open Classical in
theorem Context.no_local_eleven_width_four_retaining_seven (c : Context G H)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H) (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hLocal : OrdinaryLocal G I) (hWidth : (I ∩ H).card ≤ 4)
    (hRetain : 7 ≤ bareContacts G (I \ H) u) : False := by
  have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hFloor : 74 ≤ effective G I :=
    effective_floor_at_local_eleven c.many.fourFree c.many.no14 hI hLocal hI11
  have hMark := c.marked_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
  have hCap := c.raw_deficit_budget I
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hQ : bareContacts G (I \ H) u ≤ bareContacts G I u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hCharge := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  omega

open Classical in
theorem upper_grade_spoke_bounds (hFourFree : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hHigh : H.card = 12)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hAlpha : G.indepNum ≤ 13) :
    (∀ v ∈ H, bareDegree G v = 13 → spokes G H v ≤ 3) ∧
      (∀ v ∈ H, bareDegree G v = 12 → spokes G H v ≤ 5) := by
  let c : Context G H := ⟨⟨hFourFree, hNo14, by omega, hLow, hSpokes⟩, hHigh, hAlpha⟩
  exact ⟨fun _ hv => c.grade_thirteen_spokes_le_three hv, fun _ hv => c.grade_twelve_spokes_le_five hv⟩

#print axioms upper_grade_spoke_bounds
#print axioms Context.thirteen_has_six_eight_spokes
#print axioms Context.no_local_eleven_width_four_retaining_seven

end Erdos151.Order67.TwelveHighUpper
