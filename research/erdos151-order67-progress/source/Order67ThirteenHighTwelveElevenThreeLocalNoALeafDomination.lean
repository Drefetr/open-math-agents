import Order67ThirteenHighTwelveElevenThreeLocalNoALeafNineFinish

/-! The bare row of an old (8,7) leaf dominates. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_a_leaf_row_dominates
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hNoA : ∀ y ∈ bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7))
    (hNoTen : ∀ y ∈ bareRow G u ∩ H, bareDegree G y ≠ 10)
    (hqS : q ∈ bareRow G u ∩ H) (hq7 : spokes G H q = 7) :
    ∀ x ∉ bareRow G q, ∃ a ∈ bareRow G q, G.Adj x a := by
  let A := bareRow G q
  have hTypes := rank_twelve_eleven_three_local_row_no_nine_seven_or_ten_old_types c hH hAlpha hSpokes
    huH hu11 hu3 hNoA hNoTen
  have hq8 : bareDegree G q = 8 := by
    rcases hTypes.1 q hqS with h | h <;> omega
  have hA : G.IsIndepSet A := bare_row_independent q
  have hA8 : A.card = 8 := (bare_row_card q).trans hq8
  have hAH1 : (A ∩ H).card = 1 := by
    have hc := (bare_row_cut (G := G) (H := H) q).1
    change (A ∩ H).card + spokes G H q = bareDegree G q at hc
    omega
  have hOld : bareContacts G (A \ H) q = 7 := by
    have he : bareContacts G (A \ H) q = spokes G H q := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [A, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  intro x hxA
  by_contra hn
  push Not at hn
  have hJ : G.IsIndepSet (insert x A : Finset (Fin 67)) := indep_insert_of_misses hA hn
  have hJ9 : (insert x A).card = 9 := by rw [card_insert_of_notMem hxA, hA8]
  have hHigh : ((insert x A) ∩ H).card ≤ 2 := by
    have hs : (insert x A) ∩ H ⊆ insert x (A ∩ H) := by
      intro y hy
      have hyI := (mem_inter.mp hy).1
      have hyH := (mem_inter.mp hy).2
      rcases mem_insert.mp hyI with rfl | hyA
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hyA, hyH⟩)
    have hh := card_le_card hs
    have hc := card_insert_le x (A ∩ H)
    omega
  have hRet : 6 ≤ bareContacts G ((insert x A) \ H) q := by
    have hs : A \ H ⊆ (insert x A) \ H := by
      intro y hy
      exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hy).1, (mem_sdiff.mp hy).2⟩
    have hh := card_le_card (filter_subset_filter (Bare G q) hs)
    change bareContacts G (A \ H) q ≤ bareContacts G ((insert x A) \ H) q at hh
    omega
  exact rank_twelve_eleven_three_unique_hub_no_a_near_leaf_nine_impossible c hH hAlpha hSpokes
    huH hu11 hu3 hUnique hNoA hNoTen hqS hq7 hJ hJ9 hHigh hRet

#print axioms rank_twelve_eleven_three_unique_hub_no_a_leaf_row_dominates
end Erdos151.Order67
