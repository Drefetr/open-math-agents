import Order67ThirteenHighTwelveRegularExactThreePairLow

/-! Exactly-three private owners force at least half as many two-owner lows. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open RankTwelveCrossing (flipBare)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

noncomputable def unmarkedTwoOwnerLows (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) : Finset (Fin 67) :=
  (lows H).filter fun l => bareContacts G H l = 2 ∧
    bareContacts G (H.filter (fun z => spokes G H z = 8)) l = 0

theorem regular_exact_three_two_owner_count
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7) :
    let U := H \ H.filter (fun z => spokes G H z = 8)
    let E := U.filter fun x => (highBarePrivateFiber G H x).card = 3
    E.card ≤ 2 * (unmarkedTwoOwnerLows G H).card := by
  let M := H.filter fun z => spokes G H z = 8
  let U := H \ M
  let E := U.filter fun x => (highBarePrivateFiber G H x).card = 3
  let W := unmarkedTwoOwnerLows G H
  have hEsub : E ⊆ H := (filter_subset _ _).trans sdiff_subset
  have hDemand (x : Fin 67) (hx : x ∈ E) : 1 ≤ bareContacts G W x := by
    have hxU := (mem_filter.mp hx).1
    have hxH := (mem_sdiff.mp hxU).1
    have hxM := (mem_sdiff.mp hxU).2
    have hx8 : spokes G H x ≠ 8 := fun hh => hxM (mem_filter.mpr ⟨hxH,hh⟩)
    obtain ⟨l,hlLow,y,hyH,hyx,hy8,hxBare,hyBare,hOnly,e,_,_,_,_,_⟩ :=
      regular_exact_three_pair_low ctx hH hAlpha h hm hRows hxH hx8 (mem_filter.mp hx).2
    have hHfilter : H.filter (Bare G l) = {x,y} := by
      ext z
      simp only [mem_filter,mem_insert,mem_singleton]
      constructor
      · intro hz
        exact hOnly z hz.1 (flipBare hz.2)
      · intro hz
        rcases hz with rfl | rfl
        · exact ⟨hxH,flipBare hxBare⟩
        · exact ⟨hyH,flipBare hyBare⟩
    have hTwo : bareContacts G H l = 2 := by
      change (H.filter (Bare G l)).card = 2
      rw [hHfilter]
      simp [Ne.symm hyx]
    have hMzero : bareContacts G M l = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hzM := (mem_filter.mp hz).1
      have hzl := (mem_filter.mp hz).2
      have hzH := (mem_filter.mp hzM).1
      have hz8 := (mem_filter.mp hzM).2
      rcases hOnly z hzH (flipBare hzl) with hzx | hzy
      · exact hx8 (hzx ▸ hz8)
      · exact hy8 (hzy ▸ hz8)
    have hlW : l ∈ W := mem_filter.mpr ⟨hlLow,hTwo,hMzero⟩
    exact card_pos.mpr ⟨l,mem_filter.mpr ⟨hlW,hxBare⟩⟩
  have hEach (l : Fin 67) (hl : l ∈ W) : bareContacts G E l ≤ 2 := by
    have hh : bareContacts G E l ≤ bareContacts G H l :=
      card_le_card (filter_subset_filter (Bare G l) hEsub)
    have hTwo := (mem_filter.mp hl).2.1
    omega
  have hDem := sum_le_sum hDemand
  have hSum : (∑ _x ∈ E, (1 : Nat)) = E.card := by simp
  rw [hSum,sum_bareContacts_comm] at hDem
  have hCap := sum_le_sum hEach
  have hTotal : (∑ _l ∈ W, (2 : Nat)) = 2*W.card := by simp [mul_comm]
  rw [hTotal] at hCap
  change E.card ≤ 2 * W.card
  omega

#print axioms regular_exact_three_two_owner_count
end Erdos151.Order67.AfterIsolation
