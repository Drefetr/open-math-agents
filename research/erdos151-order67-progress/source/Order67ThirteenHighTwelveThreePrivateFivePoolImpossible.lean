import Order67ThirteenHighTwelvePoolFifteen
import Order67ThirteenHighTwelveRegularRootPrivateLowFiber

/-! Three five-low private fibres and one further bare low exceed a missed pool. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (lows)
open scoped Classical

theorem three_private_fives_and_extra_missed_low_impossible
    {G : SimpleGraph (Fin 67)} {H S A : Finset (Fin 67)} {x : Fin 67}
    (hG : G.CliqueFree 4) (hn : ∀ T, Safe G T → T.card ≤ 13) (ha : G.indepNum ≤ 12)
    (hSH : S ⊆ H) (hSind : G.IsIndepSet S) (hS8 : S.card = 8)
    (hPure : ∀ y ∈ S, ∀ l ∈ lows H, G.Adj y l → Bare G y l)
    (hA : A ⊆ H \ S) (hA3 : A.card = 3)
    (hPrivate : ∀ y ∈ A, 5 ≤ (highBarePrivateFiber G H y).card)
    (hxH : x ∈ H) (hxA : x ∉ A) :
    let D := (lows H).filter fun l => ∀ y ∈ S, ¬ G.Adj y l
    (∃ l ∈ D, Bare G x l) → False := by
  intro D hExtra
  let V := A.biUnion (highBarePrivateFiber G H)
  let E := D.filter (Bare G x)
  have hSub (y : Fin 67) (hy : y ∈ A) : highBarePrivateFiber G H y ⊆ D := by
    intro l hl
    obtain ⟨hlLow,_,hUnique⟩ := mem_filter.mp hl
    refine mem_filter.mpr ⟨hlLow,?_⟩
    intro z hz hzl
    have hzBare := hPure z hz l hlLow hzl
    have hzEq : z = y := hUnique z (hSH hz) hzBare
    exact (mem_sdiff.mp (hA hy)).2 (hzEq ▸ hz)
  have hFibDis : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (highBarePrivateFiber G H a) (highBarePrivateFiber G H b) := by
    intro a ha' b hb' hab
    apply Finset.disjoint_left.mpr
    intro l hla hlb
    obtain ⟨_,_,hUnique⟩ := mem_filter.mp hla
    obtain ⟨_,hbBare,_⟩ := mem_filter.mp hlb
    exact hab (hUnique b (mem_sdiff.mp (hA hb')).1 hbBare).symm
  have hVsub : V ⊆ D := by
    intro l hl
    obtain ⟨y,hy,hyl⟩ := mem_biUnion.mp hl
    exact hSub y hy hyl
  have hV15 : 15 ≤ V.card := by
    change 15 ≤ (A.biUnion (highBarePrivateFiber G H)).card
    rw [card_biUnion hFibDis]
    have hh := sum_le_sum hPrivate
    have hs : (∑ _y ∈ A, (5 : Nat)) = 15 := by simp [hA3]
    rw [hs] at hh
    exact hh
  have hEpos : 1 ≤ E.card := by
    obtain ⟨l,hl,hBare⟩ := hExtra
    exact card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,hBare⟩⟩
  have hDisEV : Disjoint E V := Finset.disjoint_left.mpr (by
    intro l hlE hlV
    obtain ⟨y,hy,hyl⟩ := mem_biUnion.mp hlV
    obtain ⟨_,_,hUnique⟩ := mem_filter.mp hyl
    have hxy : x = y := hUnique x hxH (mem_filter.mp hlE).2
    exact hxA (hxy.symm ▸ hy))
  have h16 : 16 ≤ D.card := by
    have hh := card_le_card (union_subset (filter_subset _ _) hVsub : E ∪ V ⊆ D)
    rw [card_union_of_disjoint hDisEV] at hh
    omega
  have hDis : Disjoint S D := Finset.disjoint_left.mpr (by
    intro z hzS hzD
    exact (mem_sdiff.mp (mem_filter.mp hzD).1).2 (hSH hzS))
  have hOrd : ∀ y ∈ S, ∀ l ∈ D, ¬ G.Adj y l := by
    intro y hy l hl
    exact (mem_filter.mp hl).2 y hy
  have h15 := Reservoir.anticomplete_eight_pool_bound_fifteen hG hn ha hSind hS8 hDis hOrd
  omega

#print axioms three_private_fives_and_extra_missed_low_impossible
end Erdos151.Order67.AfterIsolation
