import Order67TwelveHighUpperGradeTen
import Order67DominatingEightPrivate

/-! The ordinary isolation of the large eight-spoke class and the isolated-row cap. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective rankFloor retained_center_contact low_chain_high_bound)
open ManyHigh (markedShortage)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

def EightSpokesIsolated (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) : Prop :=
    ∀ v ∈ eightSpokeHighs G H, ∀ w ∈ H, ¬ G.Adj v w

open Classical in
theorem Context.degree_le_thirteen (c : Context G H) (v : Fin 67) : G.degree v ≤ 13 := by
  simpa using c.many.no14 (G.neighborFinset v)
    (Erdos151.Pack_Clique151Pivot_good_neighborhood G c.many.fourFree v)

open Classical in
theorem Context.local_rank_floor (c : Context G H) {I : Finset (Fin 67)}
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hMin : 9 ≤ I.card) (hMax : I.card ≤ 13) :
    rankFloor I.card ≤ effective G I := by
  have hCases : I.card = 9 ∨ I.card = 10 ∨ I.card = 11 ∨ I.card = 12 ∨ I.card = 13 := by omega
  rcases hCases with h | h | h | h | h
  · simpa [rankFloor, h] using effective_floor_at_local_nine c.many.fourFree c.many.no14 hI hLocal h
  · simpa [rankFloor, h] using effective_floor_at_local_ten c.many.fourFree c.many.no14 hI hLocal h
  · simpa [rankFloor, h] using effective_floor_at_local_eleven c.many.fourFree c.many.no14 hI hLocal h
  · simpa [rankFloor, h] using effective_floor_at_local_twelve c.many.fourFree c.many.no14 hI hLocal h
  · simpa [rankFloor, h] using effective_floor_at_independent_thirteen c.many.no14 hI h

open Classical in
theorem Context.retained_twelve_from_high_edge (c : Context G H) (hSix : 6 ≤ (eightSpokeHighs G H).card)
    {u v : Fin 67} (hu : u ∈ eightSpokeHighs G H) (hv : v ∈ H) (huv : G.Adj u v) :
    ∃ I, RetainedTwelve G H u v I := by
  obtain ⟨huH, hu8⟩ := mem_filter.mp hu
  exact c.retained_twelve_from_missing_high hSix huH hv hu8 fun x hx hvx =>
    (mem_filter.mp hx).2.2 ⟨v, huv.symm, hvx⟩

open Classical in
private theorem Context.nine_eights_retained_twelve_types (c : Context G H)
    (hNine : 9 ≤ (eightSpokeHighs G H).card) {I : Finset (Fin 67)} {u v : Fin 67}
    (hu : u ∈ eightSpokeHighs G H) (hI : RetainedTwelve G H u v I) : I ∩ H ⊆ eightSpokeHighs G H := by
  have hQ := hI.retain
  have huI := omitted_of_positive_low_contacts hI.independent (by omega : 0 < bareContacts G (I \ H) u)
  have hSize := hI.size
  have hWidth := hI.width
  have hFloor : 84 ≤ effective G I :=
    effective_floor_at_local_twelve c.many.fourFree c.many.no14 hI.independent hI.localRow hSize
  have hRef := c.refined_marked_budget hI.independent (mem_sdiff.mpr ⟨eight_spoke_highs_subset hu, huI⟩)
  rw [if_pos hu] at hRef
  have hSub : I ∩ eightSpokeHighs G H ⊆ I ∩ H := inter_subset_inter Subset.rfl eight_spoke_highs_subset
  have hEq := eq_of_subset_of_card_le hSub (by omega)
  rw [← hEq]
  exact inter_subset_right

open Classical in
theorem Context.nine_or_more_eights_isolated (c : Context G H)
    (hNine : 9 ≤ (eightSpokeHighs G H).card) : EightSpokesIsolated G H := by
  have hSix : 6 ≤ (eightSpokeHighs G H).card := by omega
  have hNoCross (u : Fin 67) (hu : u ∈ eightSpokeHighs G H) (v : Fin 67) (hv : v ∈ H)
      (huv : G.Adj u v) : v ∈ eightSpokeHighs G H := by
    obtain ⟨I, hI⟩ := c.retained_twelve_from_high_edge hSix hu hv huv
    exact c.nine_eights_retained_twelve_types hNine hu hI (mem_inter.mpr ⟨hI.includes, hv⟩)
  intro u hu v hv huv
  obtain ⟨I, hI⟩ := c.retained_twelve_from_high_edge hSix hu hv huv
  let W := (H \ I).erase u
  have hTypes := c.nine_eights_retained_twelve_types hNine hu hI
  have hQ := hI.retain
  have huI := omitted_of_positive_low_contacts hI.independent (by omega : 0 < bareContacts G (I \ H) u)
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨eight_spoke_highs_subset hu, huI⟩
  have hMark := c.marked_budget hI.independent huOut
  have hFloor : 84 ≤ effective G I :=
    effective_floor_at_local_twelve c.many.fourFree c.many.no14 hI.independent hI.localRow hI.size
  have hW4 : W.card = 4 := by
    have hCount := card_sdiff_add_card_inter H I
    rw [inter_comm H I, c.twelve, hI.width] at hCount
    change ((H \ I).erase u).card = 4
    rw [card_erase_of_mem huOut]
    omega
  have hOne (w : Fin 67) (hw : w ∈ W) : 1 ≤ 2 - bareContacts G (I ∩ H) w := by
    have hwH := (mem_sdiff.mp (mem_of_mem_erase hw)).1
    by_cases hwA : w ∈ eightSpokeHighs G H
    · have hSub : bareContacts G (I ∩ H) w ≤ bareContacts G H w :=
        card_le_card (filter_subset_filter _ inter_subset_right)
      have := c.eight_spoke_high_bare_contacts_le_one hwA
      omega
    · have hNone : (I ∩ H).filter (Bare G w) = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
        hwA (hNoCross x (hTypes (mem_filter.mp hx).1) w hwH (mem_filter.mp hx).2.1.symm)
      change 1 ≤ 2 - ((I ∩ H).filter (Bare G w)).card
      rw [hNone, card_empty]
      omega
  have hSum := sum_le_sum hOne
  rw [sum_const, smul_eq_mul, hW4] at hSum
  change _ ≤ markedShortage G H I u at hSum
  have hSize := hI.size
  have hWidth := hI.width
  omega

open Classical in
theorem isolated_cut_counts {I : Finset (Fin 67)} {u : Fin 67}
    (hu : u ∈ eightSpokeHighs G H) (huI : u ∉ I) :
    (I ∩ eightSpokeHighs G H).card + (I ∩ (H \ eightSpokeHighs G H)).card = (I ∩ H).card ∧
    ((H \ I) \ eightSpokeHighs G H).card + (I ∩ (H \ eightSpokeHighs G H)).card =
      H.card - (eightSpokeHighs G H).card ∧
    (I ∩ eightSpokeHighs G H).card + 1 ≤ (eightSpokeHighs G H).card := by
  let A := eightSpokeHighs G H
  have hAH : A ⊆ H := eight_spoke_highs_subset
  have hUnion : (I ∩ A) ∪ (I ∩ (H \ A)) = I ∩ H := by
    ext v
    simp only [mem_union, mem_inter, mem_sdiff]
    have h := fun hv : v ∈ A => hAH hv
    tauto
  have hDis : Disjoint (I ∩ A) (I ∩ (H \ A)) :=
    disjoint_left.mpr fun _ hv hw => (mem_sdiff.mp (mem_inter.mp hw).2).2 (mem_inter.mp hv).2
  have hPartition := card_union_of_disjoint hDis
  rw [hUnion] at hPartition
  have hOut : (H \ I) \ A = (H \ A) \ I := by
    ext v
    simp only [mem_sdiff]
    tauto
  have hOther := card_sdiff_add_card_inter (H \ A) I
  rw [← hOut, inter_comm (H \ A) I, card_sdiff_of_subset hAH] at hOther
  have hChosen : I ∩ A ⊆ A.erase u := fun v hv =>
    mem_erase.mpr ⟨fun h => huI (h ▸ (mem_inter.mp hv).1), (mem_inter.mp hv).2⟩
  have hK := card_le_card hChosen
  have huA : u ∈ A := hu
  rw [card_erase_of_mem huA] at hK
  have hPos : 0 < A.card := card_pos.mpr ⟨u, huA⟩
  refine ⟨hPartition.symm, hOther, ?_⟩
  change (I ∩ A).card + 1 ≤ A.card
  omega

open Classical in
theorem Context.isolated_marked_budget (c : Context G H) (hIso : EightSpokesIsolated G H)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) {u : Fin 67} (hu : u ∈ eightSpokeHighs G H) (huI : u ∉ I) :
    let A := eightSpokeHighs G H
    let K := I ∩ A
    let D := I ∩ (H \ A)
    let Y := (H \ I) \ A
    effective G I + bareContacts G (I \ H) u + spokeDeficitSeven G H I ≤
      5 * I.card + 3 * K.card + 2 * D.card + 2 + Y.card * min 2 D.card := by
  dsimp only
  let A := eightSpokeHighs G H
  let K := I ∩ A
  let D := I ∩ (H \ A)
  let Y := (H \ I) \ A
  let U := (H \ I).erase u
  let S := I ∩ H
  change effective G I + bareContacts G (I \ H) u + spokeDeficitSeven G H I ≤
    5 * I.card + 3 * K.card + 2 * D.card + 2 + Y.card * min 2 D.card
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨eight_spoke_highs_subset hu, huI⟩
  have hYU : Y ⊆ U := fun v hv =>
    mem_erase.mpr ⟨fun h => (mem_sdiff.mp hv).2 (h.symm ▸ hu), (mem_sdiff.mp hv).1⟩
  have hOnlyD (w : Fin 67) (hw : w ∈ H) : bareContacts G S w ≤ D.card := by
    apply card_le_card
    intro v hv
    obtain ⟨hvS, hwv⟩ := mem_filter.mp hv
    obtain ⟨hvI, hvH⟩ := mem_inter.mp hvS
    exact mem_inter.mpr ⟨hvI, mem_sdiff.mpr ⟨hvH, fun hvA => hIso v hvA w hw hwv.1.symm⟩⟩
  have hEightZero (w : Fin 67) (hw : w ∈ U \ Y) : bareContacts G S w = 0 := by
    obtain ⟨hwU, hwY⟩ := mem_sdiff.mp hw
    have hwO : w ∈ H \ I := mem_of_mem_erase hwU
    have hwA : w ∈ A := by by_contra h; exact hwY (mem_sdiff.mpr ⟨hwO, h⟩)
    change (S.filter (Bare G w)).card = 0
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun v hv hvBare => hIso w hwA v (mem_inter.mp hv).2 hvBare.1
  have hZero : (∑ v ∈ U \ Y, min 2 (bareContacts G S v)) = 0 :=
    sum_eq_zero fun v hv => by simp [hEightZero v hv]
  have hSplit := sum_sdiff (f := fun v => min 2 (bareContacts G S v)) hYU
  rw [hZero, zero_add] at hSplit
  have hCross : (∑ v ∈ U, min 2 (bareContacts G S v)) ≤ Y.card * min 2 D.card := by
    rw [← hSplit]
    calc
      _ ≤ ∑ _v ∈ Y, min 2 D.card := sum_le_sum fun v hv =>
        min_le_min_left _ (hOnlyD v (mem_sdiff.mp (mem_sdiff.mp hv).1).1)
      _ = _ := by simp
  have hBalance : markedShortage G H I u + (∑ v ∈ U, min 2 (bareContacts G S v)) = 2 * U.card := by
    change (∑ v ∈ U, (2 - bareContacts G S v)) + _ = _
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ U, (2 : ℕ) := sum_congr rfl fun v _ => by omega
      _ = _ := by simp [Nat.mul_comm]
  have hUCount := card_erase_add_one huOut
  change U.card + 1 = (H \ I).card at hUCount
  have hHCount := card_sdiff_add_card_inter H I
  rw [inter_comm H I, c.twelve] at hHCount
  change (H \ I).card + S.card = 12 at hHCount
  have hPart := (isolated_cut_counts hu huI).1
  change K.card + D.card = S.card at hPart
  have hMarked := c.refined_marked_budget_with_shortage hI huOut
  change _ ≤ 5 * I.card + 24 + K.card at hMarked
  omega

private theorem other_high_crossing_cap_three {s y : ℕ} (h : y + s ≤ 3) :
    2 * s + y * min 2 s ≤ 3 * s + 1 := by
  have hSmall : s ≤ 3 := by omega
  interval_cases s <;> simp <;> omega

private theorem other_high_crossing_cap_three_of_no_bonus {s y : ℕ} (h : y + s ≤ 3)
    (hNo : s ≠ 1 ∨ y ≠ 2) : 2 * s + y * min 2 s ≤ 3 * s := by
  have hSmall : s ≤ 3 := by omega
  interval_cases s <;> simp_all <;> omega

open Classical in
theorem Context.impossible_of_nine_or_more_eights (c : Context G H)
    (hNine : 9 ≤ (eightSpokeHighs G H).card) : False := by
  let A := eightSpokeHighs G H
  change 9 ≤ A.card at hNine
  have hIso := c.nine_or_more_eights_isolated hNine
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨huH, hu8⟩ := mem_filter.mp hu
  let C := (lows H).filter (Bare G u)
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hC8 : C.card = 8 := hu8
  have hCL : C ⊆ lows H := filter_subset _ _
  have huC : u ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 huH
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  have hNoC := common_neighbor_eight_not_ordinary_local c.many.fourFree hC8 hC huC
    (fun v hv => (hOld v hv).1) (fun v _ => c.degree_le_thirteen v)
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hC
  obtain ⟨hSize, hLost, _⟩ := enlargement_chain_bounds hChain
  have hMax := hI.card_le_indepNum.trans c.alpha
  have hMin : 9 ≤ I.card := by
    by_contra! hSmall
    have hLost0 : (C \ I).card = 0 := by omega
    have hSub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost0)
    have hEq := eq_of_subset_of_card_le hSub (by omega)
    exact hNoC (hEq.symm ▸ hLocal)
  obtain ⟨huI, _⟩ := retained_center_contact hOld hI hChain (by omega)
  have hKeep : C ∩ I ⊆ (I \ H).filter (Bare G u) := fun v hv =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hv).2,
      (mem_sdiff.mp (hCL (mem_inter.mp hv).1)).2⟩, hOld v (mem_inter.mp hv).1⟩
  have hQ : 8 - m ≤ bareContacts G (I \ H) u := by
    have hCut := card_sdiff_add_card_inter C I
    have hCount := card_le_card hKeep
    change (C ∩ I).card ≤ bareContacts G (I \ H) u at hCount
    omega
  have hWidth := low_chain_high_bound hCL hChain
  have hCap := c.isolated_marked_budget hIso hI hu huI
  obtain ⟨hPart, hOther, hOmit⟩ := isolated_cut_counts hu huI
  let k := (I ∩ A).card
  let s := (I ∩ (H \ A)).card
  let y := ((H \ I) \ A).card
  change k + s = (I ∩ H).card at hPart
  change y + s = H.card - A.card at hOther
  change k + 1 ≤ A.card at hOmit
  change effective G I + bareContacts G (I \ H) u + spokeDeficitSeven G H I ≤
    5 * I.card + 3 * k + 2 * s + 2 + y * min 2 s at hCap
  rw [c.twelve] at hOther
  have hThree : y + s ≤ 3 := by omega
  have hCross := other_high_crossing_cap_three hThree
  have hFloor := c.local_rank_floor hI hLocal hMin hMax
  have hCases : I.card = 9 ∨ I.card = 10 ∨ I.card = 11 ∨ I.card = 12 ∨ I.card = 13 := by omega
  rcases hCases with h | h | h | h | h
  · simp [rankFloor, h] at hFloor
    omega
  · simp [rankFloor, h] at hFloor
    omega
  · simp [rankFloor, h] at hFloor
    omega
  · simp [rankFloor, h] at hFloor
    omega
  · simp [rankFloor, h] at hFloor
    by_cases hBonus : s = 1 ∧ y = 2
    · omega
    · have hSharper := other_high_crossing_cap_three_of_no_bonus hThree (by tauto : s ≠ 1 ∨ y ≠ 2)
      omega

#print axioms Context.impossible_of_nine_or_more_eights

end Erdos151.Order67.TwelveHighUpper
