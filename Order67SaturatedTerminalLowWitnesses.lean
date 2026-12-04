import Order67BarePacking
import Order67GraphTerminalOverlap
import Order67SaturatedSwapPairs

/-! Old-low witnesses in a complete high-gain terminal. -/

namespace Erdos151.Order67

open Finset SimpleGraph

private theorem chosen_vertex_high_contacts_zero
    {n : Nat} {G : SimpleGraph (Fin n)} {K H : Finset (Fin n)} {l : Fin n}
    (hInd : G.IsIndepSet K) (hl : l ∈ K) : bareContacts G (K ∩ H) l = 0 := by
  classical
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hzKH, hEdge⟩ := mem_filter.mp hz
  exact hInd hl (mem_inter.mp hzKH).1 hEdge.1.ne hEdge.1

/-- In a saturated terminal, old lows with no bare contact to its high
support are precisely the retained old lows when each new high is low-good. -/
theorem saturated_terminal_old_low_retained_iff
    {n : Nat} {G : SimpleGraph (Fin n)} {I K H : Finset (Fin n)}
    {m : Nat} {l : Fin n}
    (hChain : OrdinaryEnlargementChain G I K m)
    (hGain : (K ∩ H).card + ((I ∩ H) \ K).card = (I ∩ H).card + 2 * m)
    (hInd : G.IsIndepSet K) (hlI : l ∈ I) (hlLow : l ∉ H)
    (hGood : ∀ z ∈ K \ I, ∀ u ∉ H, G.Adj z u → Bare G z u) :
    l ∈ K ↔ bareContacts G (K ∩ H) l = 0 := by
  classical
  refine ⟨chosen_vertex_high_contacts_zero hInd, ?_⟩
  intro hZero
  by_contra hlK
  obtain ⟨pair, hPairs, _⟩ := ordinary_saturated_high_gain_pairing hChain hGain
  obtain ⟨hCard, hSub, hAdj⟩ := hPairs l (mem_sdiff.mpr ⟨hlI, hlK⟩)
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (pair l).card by omega)
  have hzNew := hSub hz
  have hNewHigh := (enlargement_chain_of_saturated_high_gain hChain.toEnlargementChain hGain).2.2
  have hEdge := hGood z hzNew l hlLow (hAdj z hz)
  have hReverse : Bare G l z :=
    ⟨hEdge.1.symm, fun ⟨v, hvl, hvz⟩ => hEdge.2 ⟨v, hvz, hvl⟩⟩
  have hPos : 0 < bareContacts G (K ∩ H) l := card_pos.mpr
    ⟨z, mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_sdiff.mp hzNew).1, hNewHigh hzNew⟩, hReverse⟩⟩
  omega

/-- A pure omitted high with no selected high crossing has a retained
old low neighbor in a saturated local terminal. -/
theorem saturated_terminal_pure_omission_old_low
    {n : Nat} {G : SimpleGraph (Fin n)} {I K H : Finset (Fin n)}
    {m : Nat} {v : Fin n}
    (hChain : OrdinaryEnlargementChain G I K m)
    (hGain : (K ∩ H).card + ((I ∩ H) \ K).card = (I ∩ H).card + 2 * m)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hvOut : v ∉ K)
    (hPure : ∀ z, G.Adj v z → Bare G v z)
    (hZero : bareContacts G (K ∩ H) v = 0) :
    ∃ l ∈ I, l ∈ K \ H ∧ Bare G v l ∧ bareContacts G (K ∩ H) l = 0 := by
  classical
  obtain ⟨l, hlK, hvAdj⟩ := hLocal.1 v hvOut
  have hEdge := hPure l hvAdj
  have hlLow : l ∉ H := by
    intro hlH
    have hPos : 0 < bareContacts G (K ∩ H) v := card_pos.mpr
      ⟨l, mem_filter.mpr ⟨mem_inter.mpr ⟨hlK, hlH⟩, hEdge⟩⟩
    omega
  have hNewHigh := (enlargement_chain_of_saturated_high_gain hChain.toEnlargementChain hGain).2.2
  have hlOld : l ∈ I := by
    by_contra hlNot
    exact hlLow (hNewHigh (mem_sdiff.mpr ⟨hlK, hlNot⟩))
  exact ⟨l, hlOld, mem_sdiff.mpr ⟨hlK, hlLow⟩, hEdge,
    chosen_vertex_high_contacts_zero hInd hlK⟩

/-- Each lost high uses one removal, and the other removals are old lows. -/
theorem saturated_terminal_discarded_low_count
    {n : Nat} {G : SimpleGraph (Fin n)} {I K H : Finset (Fin n)} {m : Nat}
    (hChain : OrdinaryEnlargementChain G I K m)
    (hGain : (K ∩ H).card + ((I ∩ H) \ K).card = (I ∩ H).card + 2 * m) :
    ((I \ K) \ H).card = m - ((I ∩ H) \ K).card := by
  have hLost := (enlargement_chain_of_saturated_high_gain hChain.toEnlargementChain hGain).2.1
  have hPart := card_inter_add_card_sdiff (I \ K) H
  have hEq : (I \ K) ∩ H = (I ∩ H) \ K := by
    ext z
    simp only [mem_inter, mem_sdiff]
    tauto
  rw [hEq, hLost] at hPart
  omega

/-- Remaining low contacts at an omitted high whose high contacts already
reach two add one unit of excess per contact. Sum these expenditures by
their chosen low endpoints. -/
theorem high_saturated_low_excess_bound
    {n : Nat} {G : SimpleGraph (Fin n)} {K H U : Finset (Fin n)} :
    (∑ z ∈ U, (bareContacts G (K ∩ H) z - 2)) +
      (∑ l ∈ K \ H, bareContacts G (U.filter fun z => 2 ≤ bareContacts G (K ∩ H) z) l) ≤
      ∑ z ∈ U, (bareContacts G K z - 2) := by
  classical
  let saturated := U.filter fun z => 2 ≤ bareContacts G (K ∩ H) z
  change (∑ z ∈ U, (bareContacts G (K ∩ H) z - 2)) +
    (∑ l ∈ K \ H, bareContacts G saturated l) ≤ _
  rw [sum_bareContacts_comm (K \ H) saturated]
  have hContactSum : (∑ z ∈ saturated, bareContacts G (K \ H) z) =
      ∑ z ∈ U, if 2 ≤ bareContacts G (K ∩ H) z then bareContacts G (K \ H) z else 0 := by
    simp only [saturated, sum_filter]
  rw [hContactSum, ← sum_add_distrib]
  apply sum_le_sum
  intro z _
  have hParts := bareContacts_partition (I := K) (H := H) (G := G) z
  split <;> omega

/-- The terminal's total bare excess includes the usual high-only charges,
its omitted-low excess, and contacts from retained lows to saturated highs. -/
theorem terminal_excess_with_retained_low_charges
    {n : Nat} {G : SimpleGraph (Fin n)} {I H : Finset (Fin n)} {center : Fin n}
    (hInd : G.IsIndepSet I) (hCenterH : center ∈ H) (hCenterOut : center ∉ I) :
    let U := (H \ I).erase center
    let saturated := U.filter fun z => 2 ≤ bareContacts G (I ∩ H) z
    (bareContacts G I center - 2) +
      (∑ z ∈ U, (bareContacts G (I ∩ H) z - 2)) +
      (∑ z ∈ (univ \ H) \ I, (bareContacts G I z - 2)) +
      (∑ l ∈ I \ H, bareContacts G saturated l) ≤
        ∑ z ∈ univ \ I, (bareContacts G I z - 2) := by
  classical
  have hHigh : (H ∪ I) \ I = H \ I := by
    ext z
    simp only [mem_sdiff, mem_union]
    tauto
  have hLow : (univ \ (H ∪ I)) \ I = (univ \ H) \ I := by
    ext z
    simp only [mem_sdiff, mem_union, mem_univ, true_and]
    tauto
  have hWithin : I ∩ (H ∪ I) = I := by
    ext z
    simp only [mem_inter, mem_union]
    tauto
  have hPart := terminal_floor_add_excess_le_bare_degree_sum (H := H ∪ I)
    hInd (mem_union_left I hCenterH) hCenterOut le_rfl
  rw [hHigh, hLow, hWithin] at hPart
  have hRaw := bareDegree_sum_eq_effective_add_excess hInd
  have hCharged := high_saturated_low_excess_bound (G := G) (K := I)
    (H := H) (U := (H \ I).erase center)
  dsimp only
  omega

end Erdos151.Order67
