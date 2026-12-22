import Order67ThirteenHighElevenSmallEightTerminal
import Order67ThirteenHighElevenNarrowTen

/-! The lone eight-spoke high has no ordinary high edges. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective lows)

open Classical in
theorem rank_eleven_one_eight_high_isolation
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) :
    ∀ u ∈ isolates G H, ∀ v ∈ H, ¬G.Adj u v := by
  intro u hu v hvH huv
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  have hMiss : ∀ x ∈ (lows H).filter (Bare G u), ¬G.Adj v x := fun x hx hvx =>
    (mem_filter.mp hx).2.2 ⟨v,huv.symm,hvx⟩
  classical
  let C := (lows H).filter (Bare G u)
  let I := insert v C
  have hC8 : C.card = 8 := hu8
  have hC : G.IsIndepSet C := by simpa [C] using bareNeighbors_independent G (lows H) u
  have hCLow (x : Fin 67) (hx : x ∈ C) : x ∉ H := (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hvC : v ∉ C := fun h => hCLow v h hvH
  have hI : G.IsIndepSet I := indep_insert_of_misses hC hMiss
  have hI9 : I.card = 9 := by dsimp [I]; rw [card_insert_of_notMem hvC, hC8]
  have hWidth : (I ∩ H).card = 1 := by
    have hEq : I ∩ H = {v} := by
      ext x
      simp only [I, mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hx | hx, hxH⟩
        · exact hx
        · exact (hCLow x hx hxH).elim
      · intro hx
        subst x
        exact ⟨Or.inl rfl, hvH⟩
    rw [hEq, card_singleton]
  have hRet : 8 ≤ bareContacts G (I \ H) u := by
    have hSub : C ⊆ (I \ H).filter (Bare G u) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem hx, hCLow x hx⟩, (mem_filter.mp hx).2⟩
    have hc := card_le_card hSub
    change 8 ≤ ((I \ H).filter (Bare G u)).card
    omega
  have hNot : ¬ OrdinaryLocal G I := by
    intro hLocal
    have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
    have hHigh := sum_le_sum (s := I ∩ H) (fun x hx =>
      (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha))
    rw [sum_const, smul_eq_mul, hWidth] at hHigh
    have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const, smul_eq_mul] at hLow
    have hCards := card_sdiff_add_card_inter I H
    have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
    rw [sdiff_inter_self_left] at hPart
    omega
  obtain ⟨K, hK, hStep1⟩ := exists_ordinary_enlargement_step hI hNot
  have hK10 : K.card = 10 := by rw [hStep1.size, hI9]
  have hDrop1 := TwelveHighUpper.low_contacts_drop_at_most_one (H := H) u hStep1
  have hChain1 : EnlargementChain I K 1 := .step hStep1.size hStep1.lost (.refl K)
  have hKWidth := enlargement_chain_high_count (H := H) hChain1
  have hKRet : 7 ≤ bareContacts G (K \ H) u := by omega
  have hKLocal : OrdinaryLocal G K := by
    by_contra hNot
    obtain ⟨J,hJ,hStep2⟩ := exists_ordinary_enlargement_step hK hNot
    have hJ11 : J.card = 11 := by rw [hStep2.size,hK10]
    have hDrop2 := TwelveHighUpper.low_contacts_drop_at_most_one (H := H) u hStep2
    have hChain2 : EnlargementChain I J 2 := .step hStep1.size hStep1.lost (.step hStep2.size hStep2.lost (.refl J))
    have hJWidth := enlargement_chain_high_count (H := H) hChain2
    exact rank_eleven_small_eights_no_narrow_maximum c hH hAlpha (by omega) hu hJ hJ11
      (by omega) (by omega)
  obtain ⟨hk3,hu7,hAll11⟩ := rank_eleven_narrow_local_ten_saturated c hAlpha hK hK10 hKLocal
    (by omega) hKRet
  have hKeep := (enlargement_chain_of_full_high_gain (H := H) hChain1 (by omega :
    (K ∩ H).card = (I ∩ H).card + 2 * 1)).1
  have hvK := hKeep (mem_inter.mpr ⟨mem_insert_self v C,hvH⟩)
  have hvB := rank_eleven_grade_eleven_pure hAlpha (hAll11 v (mem_inter.mpr ⟨hvK,hvH⟩)) u huv.symm
  have huvB : Bare G u v := ⟨huv,fun ⟨w,hwu,hwv⟩ => hvB.2 ⟨w,hwv,hwu⟩⟩
  have hSub : insert v ((K \ H).filter (Bare G u)) ⊆ K.filter (Bare G u) :=
    insert_subset (mem_filter.mpr ⟨hvK,huvB⟩) (filter_subset_filter _ sdiff_subset)
  have hh := card_le_card hSub
  rw [card_insert_of_notMem (fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hvH)] at hh
  change bareContacts G (K \ H) u + 1 ≤ bareContacts G K u at hh
  omega

#print axioms rank_eleven_one_eight_high_isolation
end Erdos151.Order67
