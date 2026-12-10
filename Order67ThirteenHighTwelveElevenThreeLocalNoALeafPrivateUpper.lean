import Order67ThirteenHighTwelveElevenThreeLocalNoALeafPrivateLower

/-! At most 20 ordinary private outsiders of the leaf row. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (bare_row_card bare_row_independent)
open AtMostFiveHigh (fiber fiber_card_le_two)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_a_leaf_private_upper
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hNoA : ∀ y ∈ bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7))
    (hNoTen : ∀ y ∈ bareRow G u ∩ H, bareDegree G y ≠ 10)
    (hqS : q ∈ bareRow G u ∩ H) (hq7 : spokes G H q = 7) :
    ((univ \ bareRow G q).filter fun y => ((bareRow G q).filter (G.Adj y)).card = 1).card ≤ 20 := by
  let A := bareRow G q
  let B := bareRow G u
  let W := (H \ B).erase u
  let F := (univ \ A).filter fun y => (A.filter (G.Adj y)).card = 1
  let U := fiber G A (univ \ A) u
  let L := (A.erase u).biUnion (fiber G A ((univ \ H) \ A))
  have hTypes := rank_twelve_eleven_three_local_row_no_nine_seven_or_ten_old_types c hH hAlpha hSpokes
    huH hu11 hu3 hNoA hNoTen
  have hq8 : bareDegree G q = 8 := by rcases hTypes.1 q hqS with h | h <;> omega
  have hA8 : A.card = 8 := (bare_row_card q).trans hq8
  have huq := (mem_filter.mp (mem_inter.mp hqS).1).2
  have hqu : Bare G q u := ⟨huq.1.symm, fun ⟨a, hqa, hua⟩ => huq.2 ⟨a, hua, hqa⟩⟩
  have huA : u ∈ A := mem_filter.mpr ⟨mem_univ _, hqu⟩
  have hAErase7 : (A.erase u).card = 7 := by rw [card_erase_of_mem huA, hA8]
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hS8 : (B ∩ H).card = 8 := by
    have hh := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hh
    omega
  have hOutside : (H \ B).card = 5 := by
    have hh := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS8, hH] at hh
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have hCliques := rank_twelve_eleven_three_unique_hub_no_a_leaf_private_cliques c hH hAlpha hSpokes
    huH hu11 hu3 hUnique hNoA hNoTen hqS hq7
  have hU2 : U.card ≤ 2 := fiber_card_le_two c.fourFree hCliques.2
  have hEach : ∀ a ∈ A.erase u, (fiber G A ((univ \ H) \ A) a).card ≤ 2 := by
    intro a ha
    exact fiber_card_le_two c.fourFree (hCliques.1 a (mem_of_mem_erase ha))
  have hSum := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, hAErase7] at hSum
  have hL14 : L.card ≤ 14 := by
    have hh : L.card ≤ ∑ a ∈ A.erase u, (fiber G A ((univ \ H) \ A) a).card := card_biUnion_le
    omega
  have hCover : F ⊆ U ∪ L ∪ W := by
    intro x hxF
    have hxOut := (mem_sdiff.mp (mem_filter.mp hxF).1).2
    obtain ⟨a, ha⟩ := card_eq_one.mp (mem_filter.mp hxF).2
    have haMem : a ∈ A.filter (G.Adj x) := by rw [ha]; simp
    have haA := (mem_filter.mp haMem).1
    by_cases hau : a = u
    · apply mem_union.mpr
      left
      apply mem_union.mpr
      left
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxOut⟩, by simpa [hau] using ha⟩
    · by_cases hxH : x ∈ H
      · apply mem_union.mpr
        right
        have hxu : x ≠ u := fun he => hxOut (he ▸ huA)
        have hxB : x ∉ B := by
          intro hxB
          have hux := (mem_filter.mp hxB).2.1
          have hxAdj : G.Adj x u := hux.symm
          have huMem : u ∈ A.filter (G.Adj x) := mem_filter.mpr ⟨huA, hxAdj⟩
          rw [ha] at huMem
          exact hau ((mem_singleton.mp huMem).symm)
        exact mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩
      · apply mem_union.mpr
        left
        apply mem_union.mpr
        right
        apply mem_biUnion.mpr
        refine ⟨a, mem_erase.mpr ⟨hau, haA⟩, ?_⟩
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxH⟩, hxOut⟩, ha⟩
  have hh := card_le_card hCover
  have hUL := card_union_le U L
  have hULW := card_union_le (U ∪ L) W
  change F.card ≤ 20
  omega

#print axioms rank_twelve_eleven_three_unique_hub_no_a_leaf_private_upper
end Erdos151.Order67
