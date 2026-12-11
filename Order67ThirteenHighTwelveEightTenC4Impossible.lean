import Order67ThirteenHighTwelveEightTenC4LowCrossings

/-! The two isolate groups force incompatible bare low contacts. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenC4Frame

open Finset SimpleGraph
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs bare_row_independent)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {f : EightTenC4Frame G H}

theorem IsolatePairs.left_shared_low (p : f.IsolatePairs)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    {z v l : Fin 67} (hz : z ∈ (H \ eightTenHighs G H) \ (p.leftMates ∪ p.rightMates))
    (hv : v ∈ p.left) (hl : l ∈ bareRow G v \ H) (hMeet : ∃ x ∈ p.otherHighs, Bare G x l) :
    bareContacts G p.otherHighs l = 4 ∧ ∀ x ∈ p.left, x ≠ v → ¬ Bare G x l := by
  have hvIso := p.left_mem_isolates hv
  have hvP := (mem_sdiff.mp hvIso).1
  obtain ⟨_,hv8,_⟩ := mem_filter.mp hvP
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hE,_⟩ := rank_twelve_eight_ten_isolate_terminal ctx hH hAlpha hvP (f.isolates v hvIso)
  have h := rank_twelve_eight_ten_eight_crossing_lows ctx hv8 hE p.otherHighs_sub (p.left_misses_otherHighs hv)
    p.otherHighs_card (p.other_highs_cross ctx hH hAlpha hz hv) l hl hMeet
  exact ⟨h.1,fun x hx hne => h.2 x ((filter_subset _ _) (mem_sdiff.mp (p.left_mem_isolates hx)).1)
    hne (p.left_misses_otherHighs hx)⟩

theorem IsolatePairs.right_neighbor_forces_pair (p : f.IsolatePairs)
    {l q : Fin 67} (hq : q ∈ p.right) (hql : Bare G q l) (h4 : bareContacts G p.otherHighs l = 4) :
    ∀ y ∈ p.right, Bare G y l := by
  classical
  intro y hy
  by_contra hyl
  let R := (bareRow G l) ∩ f.cycleSet
  let D := p.right.erase y
  have hR : R.card ≤ 2 := f.cycle_inter_le_two (bare_row_independent (G := G) l)
  have hD : D.card = 1 := by change (p.right.erase y).card = _; rw [card_erase_of_mem hy,p.right_card]
  have hSub : p.otherHighs.filter (Bare G l) ⊆ R ∪ D := by
    intro x hx
    obtain ⟨hx,hlx⟩ := mem_filter.mp hx
    rcases mem_union.mp hx with hx | hx
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hlx⟩,hx⟩)
    rcases mem_union.mp hx with hx | hx
    · exact mem_union_right _ (mem_erase.mpr ⟨fun h => hyl (h ▸ flipBare hlx),hx⟩)
    · have hRow : x ∈ (H \ eightTenHighs G H).filter (Bare G q) := (p.right_rows q hq).symm ▸ hx
      have hqx := (mem_filter.mp hRow).2
      exact (hql.2 ⟨x,hqx.1.symm,hlx.1.symm⟩).elim
  have hUpper := (card_le_card hSub).trans (card_union_le R D)
  change bareContacts G p.otherHighs l ≤ R.card + D.card at hUpper
  omega

theorem four_cycle_four_isolates_impossible (f : EightTenC4Frame G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) : False := by
  classical
  obtain ⟨p⟩ := f.exists_isolate_pairs ctx hH hAlpha h8
  let P := eightTenHighs G H
  let M := p.leftMates ∪ p.rightMates
  let R := (H \ P) \ M
  have hM : M.card = 4 := by
    change (p.leftMates ∪ p.rightMates).card = _
    rw [card_union_of_disjoint p.mates_disjoint,p.left_mate_card,p.right_mate_card]
  have hX : (H \ P).card = 5 := by
    have hPH : P ⊆ H := filter_subset _ _
    rw [card_sdiff_of_subset hPH,hH,h8]
  have hMSub : M ⊆ H \ P := union_subset p.mate_subsets.1 p.mate_subsets.2
  have hR : R.card = 1 := by change ((H \ P) \ M).card = _; rw [card_sdiff_of_subset hMSub,hX,hM]
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < R.card by rw [hR]; decide)
  have hz' : z ∈ (H \ P) \ (p.swap.leftMates ∪ p.swap.rightMates) := by
    change z ∈ (H \ P) \ (p.rightMates ∪ p.leftMates)
    rw [union_comm]
    exact hz
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < p.left.card by rw [p.left_card]; decide)
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < p.right.card by rw [p.right_card]; decide)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (p.left.erase v).card by rw [card_erase_of_mem hv,p.left_card]; decide)
  have hqW : q ∈ p.otherHighs := mem_union_right _ (mem_union_left _ hq)
  have hvW : v ∈ p.swap.otherHighs := mem_union_right _ (mem_union_left _ hv)
  obtain ⟨l,hl,hql⟩ := p.other_highs_cross ctx hH hAlpha hz hv q hqW
  have hlq : l ∈ bareRow G q \ H := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hql⟩,(mem_sdiff.mp hl).2⟩
  have hvl := (mem_filter.mp (mem_sdiff.mp hl).1).2
  have hLeft := p.left_shared_low ctx hH hAlpha hz hv hl ⟨q,hqW,hql⟩
  have hRight := p.swap.left_shared_low ctx hH hAlpha hz' hq hlq ⟨v,hvW,hvl⟩
  have hwl := p.swap.right_neighbor_forces_pair hv hvl hRight.1 w (mem_of_mem_erase hw)
  exact hLeft.2 w (mem_of_mem_erase hw) (ne_of_mem_erase hw) hwl

#print axioms four_cycle_four_isolates_impossible
end Erdos151.Order67.RankTwelveCrossing.EightTenC4Frame
