import Order67ThirteenHighTwelvePrivatePoolBound
import Order67PrivateGroups

/-! Bounds for the lows missed by every ordinary edge from an independent support. -/
namespace Erdos151.Order67.Reservoir
open Finset SimpleGraph
open scoped Classical

theorem anticomplete_pool_bound {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree 4) (hn : ∀ T, Safe G T → T.card ≤ 13) (ha : G.indepNum ≤ 12)
    {S D : Finset (Fin n)} (hI : G.IsIndepSet S) (hd : Disjoint S D)
    (hx : ∀ v ∈ S, ∀ z ∈ D, ¬ G.Adj v z) :
    let a := 12-S.card
    2*D.card ≤ a*a + 4*a + 1 := by
  intro a
  have hSc := hI.card_le_indepNum.trans ha
  apply pool_bound (a := a) hG
  · intro T hT hi
    have hUnion : G.IsIndepSet (↑(S ∪ T : Finset (Fin n)) : Set (Fin n)) := by
      intro x hx' y hy hne he
      rcases mem_union.mp hx' with hxs | hxt <;> rcases mem_union.mp hy with hys | hyt
      · exact hI hxs hys hne he
      · exact hx x hxs y (hT hyt) he
      · exact hx y hys x (hT hxt) he.symm
      · exact hi hxt hyt hne he
    have h := hUnion.card_le_indepNum.trans ha
    rw [card_union_of_disjoint (hd.mono_right hT)] at h
    dsimp [a]
    omega
  · intro T hT hs
    have h := hn _ (safe_union_of_anticomplete (safe_of_isIndepSet hI) hs
      (fun v hv z hz => hx v hv z (hT hz)))
    rw [card_union_of_disjoint (hd.mono_right hT)] at h
    dsimp [a]
    omega

theorem large_high_support_low_domination {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hn : ∀ T, Safe G T → T.card ≤ 13) (ha : G.indepNum ≤ 12)
    {S H : Finset (Fin 67)} (hH : H.card = 13) (hSH : S ⊆ H) (hI : G.IsIndepSet S) :
    let hit := (univ \ H).filter (fun z => ∃ v ∈ S, G.Adj v z)
    (S.card = 8 → 38 ≤ hit.card) ∧ (S.card = 9 → 43 ≤ hit.card) ∧
    (S.card = 10 → 48 ≤ hit.card) ∧ (S.card = 11 → 51 ≤ hit.card) := by
  classical
  intro hit
  let L : Finset (Fin 67) := univ \ H
  let D := L \ hit
  have hd : Disjoint S D := disjoint_left.mpr (fun z hz hD =>
    (mem_sdiff.mp (mem_sdiff.mp hD).1).2 (hSH hz))
  have hx (v : Fin 67) (hv : v ∈ S) (z : Fin 67) (hz : z ∈ D) (he : G.Adj v z) : False :=
    (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,v,hv,he⟩)
  have h := anticomplete_pool_bound hG hn ha hI hd hx
  have hL : L.card = 54 := by simp [L,card_sdiff_of_subset (subset_univ H),hH]
  have hSplit : D.card + hit.card = 54 := by
    change (L \ hit).card + hit.card = 54
    rw [card_sdiff_of_subset (show hit ⊆ L from filter_subset _ _)]
    have hh := card_le_card (show hit ⊆ L from filter_subset _ _)
    omega
  refine ⟨?_,?_,?_,?_⟩ <;> intro hs <;> simp [hs] at h <;> omega

#print axioms anticomplete_pool_bound
#print axioms large_high_support_low_domination
end Erdos151.Order67.Reservoir
