import Order67ThirteenHighThirteenPEmptyBounds

/-! The maximum-set budget with low excess and omitted eight-spoke highs. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)

open Classical in
theorem noP_maximum_low_excess_budget
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    let U := H.filter fun y => spokes G H y = 8
    let δ := ∑ x ∈ I ∩ H, (7 - spokes G H x)
    let E := ∑ y ∈ lows H, (bareContacts G I y - 2)
    4 + U.card + δ + E ≤ 2 * (I ∩ U).card := by
  dsimp only
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  let Y := H \ I
  let L := lows H
  let e (y : Fin 67) := bareContacts G I y - 2
  have hFloor := effective_floor_at_independent_thirteen hNo14 hI hI13
  have hBudget := thirteen_high_eight_spoke_excess_budget hI hI13 hH
    (fun x hx => hLow x (mem_sdiff.mp hx).2)
    (fun x hx => hSpokes x (mem_inter.mp hx).2) hFloor
  change 4 + (∑ x ∈ S, (7 - spokes G H x)) + (∑ y ∈ Y, (2 - bareContacts G S y)) +
    ((∑ y ∈ univ \ I, e y) - ∑ y ∈ Y, (bareContacts G S y - 2)) ≤
      (S.filter fun x => spokes G H x = 8).card at hBudget
  have hSelected : S.filter (fun x => spokes G H x = 8) = I ∩ U := by
    ext x
    simp only [S, U, mem_filter, mem_inter]
    tauto
  rw [hSelected] at hBudget
  have hUsub : U \ I ⊆ Y := fun x hx =>
    mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hx).1).1, (mem_sdiff.mp hx).2⟩
  have hShort (y : Fin 67) (hy : y ∈ U \ I) : 1 ≤ 2 - bareContacts G S y := by
    obtain ⟨hyH, hy8⟩ := mem_filter.mp (mem_sdiff.mp hy).1
    have hOne := noP_eight_spoke_high_contacts_le_one hG hNo14 hH hLow hSpokes hAlpha hP hyH hy8
    have hMono : bareContacts G S y ≤ bareContacts G H y :=
      card_le_card (filter_subset_filter _ inter_subset_right)
    omega
  have hShortSum := sum_le_sum hShort
  rw [sum_const, smul_eq_mul, mul_one] at hShortSum
  have hShortFull := sum_le_sum_of_subset_of_nonneg hUsub
    (f := fun y => 2 - bareContacts G S y) (fun _ _ _ => Nat.zero_le _)
  have hHighEx : (∑ y ∈ Y, (bareContacts G S y - 2)) ≤ ∑ y ∈ Y, e y := by
    apply sum_le_sum
    intro y _
    apply Nat.sub_le_sub_right
    exact card_le_card (filter_subset_filter _ inter_subset_left)
  have hLowEx : (∑ y ∈ L \ I, e y) = ∑ y ∈ L, e y := by
    have hSum := sum_sdiff (f := e) (show L ∩ I ⊆ L from inter_subset_left)
    rw [sdiff_inter_self_left] at hSum
    have hZero : ∑ y ∈ L ∩ I, e y = 0 := by
      apply sum_eq_zero
      intro y hy
      have hyI := (mem_inter.mp hy).2
      have hEmpty : I.filter (Bare G y) = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
        obtain ⟨hxI, hyx⟩ := mem_filter.mp hx
        exact hI hyI hxI hyx.1.ne hyx.1
      simp [e, bareContacts, hEmpty]
    simpa [hZero] using hSum
  have hPart : (univ \ I : Finset (Fin 67)) = (L \ I) ∪ Y := by
    ext y
    simp only [L, Y, mem_union, mem_sdiff, mem_univ, true_and]
    tauto
  have hDis : Disjoint (L \ I) Y := disjoint_left.mpr fun _ hy hz =>
    (mem_sdiff.mp (mem_sdiff.mp hy).1).2 (mem_sdiff.mp hz).1
  rw [hPart, sum_union hDis, hLowEx] at hBudget
  have hUC := card_sdiff_add_card_inter U I
  rw [inter_comm U I] at hUC
  change 4 + U.card + (∑ x ∈ S, (7 - spokes G H x)) + (∑ y ∈ L, e y) ≤
    2 * (I ∩ U).card
  omega

#print axioms noP_maximum_low_excess_budget

open Classical in
theorem maximum_raw_sum_ge_ninety_five_add_low_excess
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    95 + (∑ y ∈ lows H, (bareContacts G I y - 2)) ≤ ∑ x ∈ I, bareDegree G x := by
  let e (y : Fin 67) := bareContacts G I y - 2
  let L := lows H
  have hZero : ∑ y ∈ L ∩ I, e y = 0 := by
    apply sum_eq_zero
    intro y hy
    have hyI := (mem_inter.mp hy).2
    have hEmpty : I.filter (Bare G y) = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      obtain ⟨hxI, hyx⟩ := mem_filter.mp hx
      exact hI hyI hxI hyx.1.ne hyx.1
    simp [e, bareContacts, hEmpty]
  have hLowEx := sum_sdiff (f := e) (show L ∩ I ⊆ L from inter_subset_left)
  rw [sdiff_inter_self_left, hZero, add_zero] at hLowEx
  have hSubset : L \ I ⊆ univ \ I := sdiff_subset_sdiff_left I (subset_univ _)
  have hCap := sum_le_sum_of_subset_of_nonneg hSubset (f := e)
    (fun _ _ _ => Nat.zero_le _)
  rw [hLowEx] at hCap
  have hFloor := effective_floor_at_independent_thirteen hNo14 hI hI13
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) =
    (∑ y ∈ univ \ I, min (bareContacts G I y) 2) + ∑ y ∈ univ \ I, e y at hRaw
  change 95 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2 at hFloor
  change 95 + (∑ y ∈ L, e y) ≤ ∑ x ∈ I, bareDegree G x
  omega

#print axioms maximum_raw_sum_ge_ninety_five_add_low_excess

open Classical in
theorem low_excess_le_remaining_at_high
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (huH : u ∈ H) :
    (∑ y ∈ lows H, (bareContacts G I y - 2)) ≤ bareRemainingExcess G H I u := by
  let L := lows H
  let Y := (H \ I).erase u
  let e (y : Fin 67) := bareContacts G I y - 2
  have hZero : ∑ y ∈ L ∩ I, e y = 0 := by
    apply sum_eq_zero
    intro y hy
    have hyI := (mem_inter.mp hy).2
    have hEmpty : I.filter (Bare G y) = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      obtain ⟨hxI,hyx⟩ := mem_filter.mp hx
      exact hI hyI hxI hyx.1.ne hyx.1
    simp [e,bareContacts,hEmpty]
  have hLow := sum_sdiff (f := e) (show L ∩ I ⊆ L from inter_subset_left)
  rw [sdiff_inter_self_left,hZero,add_zero] at hLow
  have hPartition : (univ \ I).erase u = (L \ I) ∪ Y := by
    ext x
    simp only [L,Y,mem_erase,mem_sdiff,mem_union,mem_univ,true_and]
    constructor
    · intro ⟨hxu,hxI⟩
      by_cases hxH : x ∈ H
      · exact Or.inr ⟨hxu,hxH,hxI⟩
      · exact Or.inl ⟨hxH,hxI⟩
    · rintro (⟨hxH,hxI⟩ | ⟨hxu,_,hxI⟩)
      · exact ⟨fun he => hxH (he.symm ▸ huH),hxI⟩
      · exact ⟨hxu,hxI⟩
  have hDis : Disjoint (L \ I) Y := Finset.disjoint_left.mpr fun x hx hy =>
    (mem_sdiff.mp (mem_sdiff.mp hx).1).2 (mem_sdiff.mp (mem_erase.mp hy).2).1
  have hHighEx : (∑ y ∈ Y, (bareContacts G (I ∩ H) y - 2)) ≤ ∑ y ∈ Y, e y := by
    apply sum_le_sum
    intro y _
    exact Nat.sub_le_sub_right (card_le_card (filter_subset_filter _ inter_subset_left)) _
  change (∑ y ∈ L, e y) ≤ (∑ y ∈ (univ \ I).erase u, e y) -
    ∑ y ∈ Y, (bareContacts G (I ∩ H) y - 2)
  rw [hPartition,sum_union hDis,hLow]
  omega

#print axioms low_excess_le_remaining_at_high

end Erdos151.Order67.ThirteenHighThirteen
