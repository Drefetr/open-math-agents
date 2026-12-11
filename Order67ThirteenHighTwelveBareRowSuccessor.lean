import Order67ThirteenHighTwelveNoPLargeSpokes

/-! An actual local successor of a bare row keeps the corresponding contact bounds. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
theorem rank_twelve_bare_row_local_successor_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (v : Fin 67) :
    ∃ J : Finset (Fin 67), ∃ m : ℕ,
      G.IsIndepSet J ∧ OrdinaryLocal G J ∧ EnlargementChain (bareRow G v) J m ∧
      J.card = bareDegree G v + m ∧
      (J ∩ H).card ≤ bareDegree G v - spokes G H v + 2 * m ∧
      spokes G H v ≤ bareContacts G (J \ H) v + m ∧
      bareDegree G v ≤ bareContacts G J v + m := by
  let A := bareRow G v
  let L := A \ H
  have hA : A.card = bareDegree G v := bare_row_card v
  have hL : L.card = spokes G H v := by
    have he : L = (lows H).filter (Bare G v) := by ext x; simp [L,A,bareRow,lows,and_comm]
    rw [he]
    rfl
  obtain ⟨J,m,hJ,hLocal,h⟩ := exists_ordinary_local_after_enlargements (bare_row_independent v)
  have hSize := (enlargement_chain_bounds h).1
  have hWidth := enlargement_chain_high_count (H := H) h
  obtain ⟨hAdd,_⟩ := bare_row_cut (G := G) (H := H) v
  change J.card = A.card + m at hSize
  change (J ∩ H).card + ((A ∩ H) \ J).card ≤ (A ∩ H).card + 2 * m at hWidth
  change (A ∩ H).card + spokes G H v = bareDegree G v at hAdd
  have hRet (X : Finset (Fin 67)) (hXA : X ⊆ A) : X.card ≤ (X ∩ J).card + m := by
    have hs := enlargement_chain_retains_lows h (show (∅ : Finset (Fin 67)) ⊆ A from empty_subset _)
      hXA (disjoint_empty_left X)
    simp at hs
    omega
  have hKeepL := hRet L (show L ⊆ A from sdiff_subset)
  have hKeepA := hRet A (Subset.refl _)
  have hLSub : L ∩ J ⊆ (J \ H).filter (Bare G v) := by
    intro x hx
    obtain ⟨hxL,hxJ⟩ := mem_inter.mp hx
    obtain ⟨hxA,hxH⟩ := mem_sdiff.mp hxL
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
  have hASub : A ∩ J ⊆ J.filter (Bare G v) := by
    intro x hx
    obtain ⟨hxA,hxJ⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨hxJ,(mem_filter.mp hxA).2⟩
  have hLC := card_le_card hLSub
  change (L ∩ J).card ≤ bareContacts G (J \ H) v at hLC
  have hAC := card_le_card hASub
  change (A ∩ J).card ≤ bareContacts G J v at hAC
  rw [hA] at hSize hKeepA
  rw [hL] at hKeepL
  exact ⟨J,m,hJ,hLocal,h,hSize,by omega,by omega,by omega⟩

#print axioms rank_twelve_bare_row_local_successor_profile
end Erdos151.Order67
