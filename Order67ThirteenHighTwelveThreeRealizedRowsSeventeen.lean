import Order67ThirteenHighTwelveThreeFourBareRowsLowIncidence
import Order67ThirteenHighTwelveRegularRootPrivateLowFiber

/-! Three realized four-rows and two other private fibers give seventeen lows. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (lows)
open RankTwelveCrossing (flipBare)
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

theorem three_realized_rows_seventeen (H S D X : Finset (Fin 67))
    (hH : H.card = 13) (hSsub : S ⊆ H) (hS : S.card = 8)
    (hDzero : D = (lows H).filter (fun l => bareContacts G S l = 0))
    (hXsub : X ⊆ H \ S) (hX : X.card = 3)
    (hRows : ∀ x ∈ X, (D.filter (Bare G x)).card = 4)
    (hOff : ∀ x ∈ X, (∑ y ∈ (H \ S).erase x,
      bareContacts G (D.filter (Bare G x)) y) ≤ 1)
    (hPrivate : ∀ y ∈ (H \ S) \ X, 3 ≤ (highBarePrivateFiber G H y).card) :
    17 ≤ D.card := by
  let R := H \ S
  let Y := R \ X
  let U := X.biUnion (fun x => D.filter (Bare G x))
  let V := Y.biUnion (highBarePrivateFiber G H)
  have hR : R.card = 5 := by
    change (H \ S).card = 5
    rw [card_sdiff_of_subset hSsub,hH,hS]
  have hY : Y.card = 2 := by
    change (R \ X).card = 2
    rw [card_sdiff_of_subset hXsub,hR,hX]
  have hUsub : U ⊆ D := by
    intro l hl
    obtain ⟨x,hx,hxl⟩ := mem_biUnion.mp hl
    exact (mem_filter.mp hxl).1
  have hEq (x : Fin 67) (hx : x ∈ X) : U.filter (Bare G x) = D.filter (Bare G x) := by
    apply Subset.antisymm (filter_subset_filter _ hUsub)
    intro l hl
    have hlU : l ∈ U := mem_biUnion.mpr ⟨x,hx,hl⟩
    exact mem_filter.mpr ⟨hlU,(mem_filter.mp hl).2⟩
  have hRowsU (x : Fin 67) (hx : x ∈ X) : bareContacts G U x = 4 := by
    change (U.filter (Bare G x)).card = 4
    rw [hEq x hx]
    exact hRows x hx
  have hOffU (x : Fin 67) (hx : x ∈ X) :
      (∑ y ∈ X.erase x, bareContacts G (U.filter (Bare G x)) y) ≤ 1 := by
    rw [hEq x hx]
    have hSub : X.erase x ⊆ R.erase x := erase_subset_erase _ hXsub
    exact (sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _)).trans (hOff x hx)
  have hUcard : 11 ≤ U.card := three_four_bare_rows_low_incidence_card X U hX hRowsU hOffU
  have hPrivSub (y : Fin 67) (hy : y ∈ Y) : highBarePrivateFiber G H y ⊆ D := by
    intro l hl
    obtain ⟨hlLow,hyBare,hUnique⟩ := mem_filter.mp hl
    have hz : bareContacts G S l = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hzS := (mem_filter.mp hz).1
      have hlBare := (mem_filter.mp hz).2
      have hzy : z = y := hUnique z (hSsub hzS) (flipBare hlBare)
      exact (mem_sdiff.mp (mem_sdiff.mp hy).1).2 (hzy ▸ hzS)
    rw [hDzero]
    exact mem_filter.mpr ⟨hlLow,hz⟩
  have hPrivDis : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y →
      Disjoint (highBarePrivateFiber G H x) (highBarePrivateFiber G H y) := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro l hlx hly
    obtain ⟨_,_,hUnique⟩ := mem_filter.mp hlx
    obtain ⟨_,hyBare,_⟩ := mem_filter.mp hly
    exact hxy (hUnique y (mem_sdiff.mp (mem_sdiff.mp hy).1).1 hyBare).symm
  have hVsub : V ⊆ D := by
    intro l hl
    obtain ⟨y,hy,hyl⟩ := mem_biUnion.mp hl
    exact hPrivSub y hy hyl
  have hVcard : 6 ≤ V.card := by
    change 6 ≤ (Y.biUnion (highBarePrivateFiber G H)).card
    rw [card_biUnion hPrivDis]
    have hh := sum_le_sum hPrivate
    have hs : (∑ _y ∈ Y, (3 : Nat)) = 6 := by simp [hY]
    rw [hs] at hh
    exact hh
  have hUVdis : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro l hlU hlV
    obtain ⟨x,hx,hxl⟩ := mem_biUnion.mp hlU
    obtain ⟨y,hy,hyl⟩ := mem_biUnion.mp hlV
    obtain ⟨_,_,hUnique⟩ := mem_filter.mp hyl
    have hxy : x = y := hUnique x (mem_sdiff.mp (hXsub hx)).1 (mem_filter.mp hxl).2
    exact (mem_sdiff.mp hy).2 (hxy ▸ hx)
  have hUnionSub : U ∪ V ⊆ D := union_subset hUsub hVsub
  have hh := card_le_card hUnionSub
  rw [card_union_of_disjoint hUVdis] at hh
  omega

#print axioms three_realized_rows_seventeen
end Erdos151.Order67.AfterIsolation
