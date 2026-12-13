import Order67ThirteenHighTwelveRegularRootPrivateLowFiber

/-! A four-row and the other four private fibers give sixteen common lows. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (lows)
open RankTwelveCrossing (flipBare)
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

theorem one_realized_row_at_least_sixteen (H S D : Finset (Fin 67)) (x : Fin 67)
    (hH : H.card = 13) (hSsub : S ⊆ H) (hS : S.card = 8)
    (hDzero : D = (lows H).filter (fun l => bareContacts G S l = 0))
    (hx : x ∈ H \ S) (hRow : 4 ≤ (D.filter (Bare G x)).card)
    (hPrivate : ∀ y ∈ (H \ S).erase x, 3 ≤ (highBarePrivateFiber G H y).card) :
    16 ≤ D.card := by
  let R := H \ S
  let Y := R.erase x
  let E := D.filter (Bare G x)
  let V := Y.biUnion (highBarePrivateFiber G H)
  have hR : R.card = 5 := by
    change (H \ S).card = 5
    rw [card_sdiff_of_subset hSsub,hH,hS]
  have hY : Y.card = 4 := by
    change (R.erase x).card = 4
    rw [card_erase_of_mem hx,hR]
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
      exact (mem_sdiff.mp (mem_erase.mp hy).2).2 (hzy ▸ hzS)
    rw [hDzero]
    exact mem_filter.mpr ⟨hlLow,hz⟩
  have hPrivDis : ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b →
      Disjoint (highBarePrivateFiber G H a) (highBarePrivateFiber G H b) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro l hla hlb
    obtain ⟨_,_,hUnique⟩ := mem_filter.mp hla
    obtain ⟨_,hbBare,_⟩ := mem_filter.mp hlb
    exact hab (hUnique b (mem_sdiff.mp (mem_erase.mp hb).2).1 hbBare).symm
  have hVsub : V ⊆ D := by
    intro l hl
    obtain ⟨y,hy,hyl⟩ := mem_biUnion.mp hl
    exact hPrivSub y hy hyl
  have hVcard : 12 ≤ V.card := by
    change 12 ≤ (Y.biUnion (highBarePrivateFiber G H)).card
    rw [card_biUnion hPrivDis]
    have hh := sum_le_sum hPrivate
    have hs : (∑ _y ∈ Y, (3 : Nat)) = 12 := by simp [hY]
    rw [hs] at hh
    exact hh
  have hEVdis : Disjoint E V := by
    apply Finset.disjoint_left.mpr
    intro l hlE hlV
    obtain ⟨y,hy,hyl⟩ := mem_biUnion.mp hlV
    obtain ⟨_,_,hUnique⟩ := mem_filter.mp hyl
    have hxy : x = y := hUnique x (mem_sdiff.mp hx).1 (mem_filter.mp hlE).2
    exact (mem_erase.mp hy).1 hxy.symm
  have hUnionSub : E ∪ V ⊆ D := union_subset (filter_subset _ _) hVsub
  have hh := card_le_card hUnionSub
  rw [card_union_of_disjoint hEVdis] at hh
  change 4 ≤ E.card at hRow
  omega

#print axioms one_realized_row_at_least_sixteen
end Erdos151.Order67.AfterIsolation
