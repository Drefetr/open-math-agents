import Order67NormalForm
import Order67ThirteenHighElevenOneHolderGeometry
import Order67MixedNonbareHolderSlots
import Order67DominatingEightPrivate

/-! Seven highs have a nonbare ordinary low edge under the one-isolate grade bounds. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_contact low_holder_seen ordinaryContacts oneContact sum_fiber_sizes
  induced_local_of_no_enlargement)
open ElevenHighThirteen (lows spokes)

open Classical in
theorem rank_eleven_one_eight_seven_nonbare_low_holders
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hu : u ∈ isolates G H)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hSp : ∀ x ∈ H, bareDegree G x = 10 → spokes G H x ≤ 5) :
    7 ≤ ((H.erase u).filter fun x => ∃ y ∉ H, G.Adj x y ∧ ¬ Bare G x y).card := by
  let C := (lows H).filter (Bare G u)
  let W := lows H \ C
  let P := fiber G C W
  let Q := fiber G C H
  let R := fun a => (Q a).filter fun x => ¬ Bare G x a
  let E := (H.erase u).filter fun x => ∃ y ∉ H, G.Adj x y ∧ ¬ Bare G x y
  have huH := isolates_subset hu
  have hC8 : C.card = 8 := (mem_filter.mp hu).2
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC := bareNeighbors_independent G (lows H) u
  have hCenter : ∀ x ∈ C, G.Adj u x := fun x hx => (mem_filter.mp hx).2.1
  have huC : u ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 huH
  obtain ⟨hNoLow,hMeet,hNoTriple⟩ := rank_eleven_one_eight_holder_geometry
    c hH hAlpha hOne hu hGrade hSp
  obtain ⟨hDomLow,hClique⟩ := induced_local_of_no_enlargement hC hCL hNoLow
  have hSlot (a : Fin 67) (ha : a ∈ C) : 5 * ((P a).card + (Q a).card) ≤ 10 + 3 * (R a).card := by
    apply mixed_nonbare_holder_slots c.fourFree (hClique a ha) _ (hNoTriple a ha)
    intro x hx y hy
    exact low_holder_seen hC hCL hC8 ha hx hy (hMeet x (mem_filter.mp hx).1)
  have hDom (x : Fin 67) (hx : x ∉ C) : ∃ a ∈ C, G.Adj x a := by
    have hPos : 0 < ordinaryContacts G C x := by
      by_cases hxH : x ∈ H
      · exact hMeet x hxH C hCL hC hC8 (by rw [inter_self,hC8]; decide)
      · exact hDomLow x (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hxH⟩,hx⟩)
    obtain ⟨a,ha⟩ := card_pos.mp hPos
    exact ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have hNoSafe : ¬ ∃ I : Finset (Fin 67), 14 ≤ I.card ∧ Safe G I :=
    fun ⟨I,hI,hSafe⟩ => by have := c.no14 I hSafe; omega
  have hPrivate := dominating_eight_private_holders hC8 hC huC hDom hCenter
    (fun x _ => degree_le_thirteen_of_no_safe_fourteen c.fourFree hNoSafe x)
  have hCover : oneContact G C (univ \ C) ⊆ oneContact G C W ∪ oneContact G C H := by
    intro x hx
    obtain ⟨hxOut,hxOne⟩ := mem_filter.mp hx
    by_cases hxH : x ∈ H
    · exact mem_union_right _ (mem_filter.mpr ⟨hxH,hxOne⟩)
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hxH⟩,(mem_sdiff.mp hxOut).2⟩,hxOne⟩)
  change 20 ≤ (oneContact G C (univ \ C)).card at hPrivate
  have hTotal := hPrivate.trans ((card_le_card hCover).trans (card_union_le _ _))
  rw [←sum_fiber_sizes,←sum_fiber_sizes] at hTotal
  change 20 ≤ (∑ a ∈ C, (P a).card) + ∑ a ∈ C, (Q a).card at hTotal
  have hRoot : C.filter (G.Adj u) = C := filter_eq_self.mpr hCenter
  have hR (a : Fin 67) (ha : a ∈ C) : R a ⊆ fiber G C E a := by
    intro x hx
    obtain ⟨hxQ,hxNot⟩ := mem_filter.mp hx
    obtain ⟨hxH,hxRow⟩ := mem_filter.mp hxQ
    have hxu : x ≠ u := by
      intro he
      subst x
      rw [hRoot] at hxRow
      have hh := congrArg card hxRow
      rw [hC8,card_singleton] at hh
      omega
    have haL := (mem_sdiff.mp (hCL ha)).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨hxu,hxH⟩,
      ⟨a,haL,(fiber_contact hxQ).2,hxNot⟩⟩,hxRow⟩
  have hRBound := sum_le_sum (s := C) (fun a ha => card_le_card (hR a ha))
  rw [sum_fiber_sizes] at hRBound
  have he := (card_le_card (filter_subset _ _ : oneContact G C E ⊆ E))
  change (oneContact G C E).card ≤ E.card at he
  have hSum := sum_le_sum (s := C) hSlot
  rw [sum_add_distrib,sum_const,smul_eq_mul,hC8,←mul_sum,←mul_sum,sum_add_distrib] at hSum
  change 7 ≤ E.card
  omega

#print axioms rank_eleven_one_eight_seven_nonbare_low_holders
end Erdos151.Order67
