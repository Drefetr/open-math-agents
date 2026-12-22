import Order67ThirteenHighTwelveRegularTwoOwnerLowCount
import Order67ThirteenHighTwelveThreeMarkRepeatsTwoCommon

/-! Private and two-owner lows force five repeated marked incidences. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open RankTwelveCrossing (flipBare)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem three_marks_five_repeated_low_incidences
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7) :
    5 ≤ ∑ l ∈ lows H, (bareContacts G (H.filter fun z => spokes G H z = 8) l - 1) := by
  let M := H.filter fun z => spokes G H z = 8
  let U := H \ M
  let E := U.filter fun x => (highBarePrivateFiber G H x).card = 3
  let P := U.biUnion (highBarePrivateFiber G H)
  let W := unmarkedTwoOwnerLows G H
  let L := lows H
  let N := L.filter fun l => bareContacts G M l ≠ 0
  have hM : M.card = 3 := hm
  have hMsub : M ⊆ H := filter_subset _ _
  have hU : U.card = 10 := by
    change (H \ M).card = 10
    rw [card_sdiff_of_subset hMsub,hH,hM]
  have hL : L.card = 54 := by
    change ((univ : Finset (Fin 67)) \ H).card = 54
    rw [card_sdiff_of_subset (subset_univ H),card_univ,Fintype.card_fin,hH]
  have hEsub : E ⊆ U := filter_subset _ _
  have hEcard : E.card ≤ 10 := (card_le_card hEsub).trans_eq hU
  have hPrivate (x : Fin 67) (hx : x ∈ U) : 3 ≤ (highBarePrivateFiber G H x).card := by
    have hxH := (mem_sdiff.mp hx).1
    have hxM := (mem_sdiff.mp hx).2
    have hx8 : spokes G H x ≠ 8 := fun hh => hxM (mem_filter.mpr ⟨hxH,hh⟩)
    exact regular_root_three_private_lows ctx hH hAlpha h hm hRows hxH hx8
  have hThree (x : Fin 67) (hx : x ∈ E) : 3 ≤ (highBarePrivateFiber G H x).card :=
    hPrivate x (hEsub hx)
  have hFour (x : Fin 67) (hx : x ∈ U \ E) : 4 ≤ (highBarePrivateFiber G H x).card := by
    have hxU := (mem_sdiff.mp hx).1
    have hxE := (mem_sdiff.mp hx).2
    have h3 := hPrivate x hxU
    have hn : (highBarePrivateFiber G H x).card ≠ 3 := fun he => hxE (mem_filter.mpr ⟨hxU,he⟩)
    omega
  have hPdis : ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      Disjoint (highBarePrivateFiber G H x) (highBarePrivateFiber G H y) := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro l hlx hly
    obtain ⟨_,_,hUnique⟩ := mem_filter.mp hlx
    obtain ⟨_,hyBare,_⟩ := mem_filter.mp hly
    exact hxy (hUnique y (mem_sdiff.mp hy).1 hyBare).symm
  have hPcard : P.card = ∑ x ∈ U, (highBarePrivateFiber G H x).card := by
    change (U.biUnion (highBarePrivateFiber G H)).card = _
    rw [card_biUnion hPdis]
  have hFourSum := sum_le_sum hFour
  have hThreeSum := sum_le_sum hThree
  have hUE : (U \ E).card + E.card = U.card := by
    have hh := card_sdiff_add_card_inter U E
    rw [inter_eq_right.mpr hEsub] at hh
    exact hh
  have hSplit : (∑ x ∈ U \ E, (highBarePrivateFiber G H x).card) +
      (∑ x ∈ E, (highBarePrivateFiber G H x).card) =
      ∑ x ∈ U, (highBarePrivateFiber G H x).card := sum_sdiff hEsub
  simp only [sum_const,smul_eq_mul,mul_comm] at hFourSum hThreeSum
  have hPbound : 40 ≤ P.card + E.card := by omega
  have hWbound : E.card ≤ 2 * W.card := regular_exact_three_two_owner_count ctx hH hAlpha h hm hRows
  have hPsub : P ⊆ L := by
    intro l hl
    obtain ⟨x,hx,hxl⟩ := mem_biUnion.mp hl
    exact (mem_filter.mp hxl).1
  have hWsub : W ⊆ L := filter_subset _ _
  have hPone (l : Fin 67) (hl : l ∈ P) : bareContacts G H l = 1 := by
    obtain ⟨x,hx,hxl⟩ := mem_biUnion.mp hl
    obtain ⟨_,hxBare,hUnique⟩ := mem_filter.mp hxl
    have hEq : H.filter (Bare G l) = {x} := by
      ext z
      simp only [mem_filter,mem_singleton]
      constructor
      · intro hz
        exact hUnique z hz.1 (flipBare hz.2)
      · intro hz
        subst z
        exact ⟨(mem_sdiff.mp hx).1,flipBare hxBare⟩
    change (H.filter (Bare G l)).card = 1
    rw [hEq,card_singleton]
  have hPzero (l : Fin 67) (hl : l ∈ P) : bareContacts G M l = 0 := by
    obtain ⟨x,hx,hxl⟩ := mem_biUnion.mp hl
    obtain ⟨_,_,hUnique⟩ := mem_filter.mp hxl
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hzM := (mem_filter.mp hz).1
    have hzl := (mem_filter.mp hz).2
    have hzx : z = x := hUnique z (hMsub hzM) (flipBare hzl)
    exact (mem_sdiff.mp hx).2 (hzx ▸ hzM)
  have hPW : Disjoint P W := Finset.disjoint_left.mpr (by
    intro l hlP hlW
    have hp := hPone l hlP
    have hw := (mem_filter.mp hlW).2.1
    omega)
  have hQN : Disjoint (P ∪ W) N := Finset.disjoint_left.mpr (by
    intro l hlQ hlN
    have hn := (mem_filter.mp hlN).2
    rcases mem_union.mp hlQ with hlP | hlW
    · exact hn (hPzero l hlP)
    · exact hn ((mem_filter.mp hlW).2.2))
  have hQsub : P ∪ W ∪ N ⊆ L := union_subset (union_subset hPsub hWsub) (filter_subset _ _)
  have hSlots := card_le_card hQsub
  rw [card_union_of_disjoint hQN,card_union_of_disjoint hPW] at hSlots
  have hNbound : N.card ≤ 19 := by omega
  have hMarkRow (x : Fin 67) (hx : x ∈ M) : (L.filter (Bare G x)).card = 8 := (mem_filter.mp hx).2
  have hTotal : (∑ l ∈ L, bareContacts G M l) = 24 := by
    rw [sum_bareContacts_comm L M]
    calc
      _ = ∑ _x ∈ M, (8 : Nat) := sum_congr rfl hMarkRow
      _ = 24 := by simp [hM]
  have hEach (l : Fin 67) (_ : l ∈ L) :
      bareContacts G M l = (if bareContacts G M l ≠ 0 then 1 else 0) + (bareContacts G M l - 1) := by
    by_cases hl : bareContacts G M l = 0 <;> simp [hl] <;> omega
  have hTotalSplit : (∑ l ∈ L, bareContacts G M l) =
      N.card + ∑ l ∈ L, (bareContacts G M l - 1) := by
    rw [sum_congr rfl hEach,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one]
  change 5 ≤ ∑ l ∈ L, (bareContacts G M l - 1)
  omega

#print axioms three_marks_five_repeated_low_incidences
end Erdos151.Order67.AfterIsolation
