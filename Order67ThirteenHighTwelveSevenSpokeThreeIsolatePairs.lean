import Order67ThirteenHighTwelveSevenSpokeThreeIsolateFrame
import Order67ThirteenHighTwelveEightTenTerminalFamily

/-! The exterior pairs use all six nonfamily highs. -/
namespace Erdos151.Order67.RankTwelveCrossing.SevenTenThreeIsolateFrame

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem isolate_other_selected (f : SevenTenThreeIsolateFrame G H)
    (hP7 : (eightTenHighs G H).card = 7) {u v : Fin 67}
    (hu : u ∈ f.isolateSet) (hv : v ∈ f.isolateSet) (huv : u ≠ v)
    (K : SixIsolateProbe G H u) : v ∈ K.anchors := by
  by_contra hvJ
  let I := f.isolateSet
  let A : Finset (Fin 67) := {u,v}
  have hA : A ⊆ I := insert_subset hu (singleton_subset_iff.mpr hv)
  have hA2 : A.card = 2 := by
    change (insert u ({v} : Finset (Fin 67))).card = 2
    rw [card_insert_of_notMem (fun h => huv (mem_singleton.mp h)),card_singleton]
  have hSub : K.anchors ∩ I ⊆ I \ A := by
    intro w hw
    obtain ⟨hwJ,hwI⟩ := mem_inter.mp hw
    refine mem_sdiff.mpr ⟨hwI,?_⟩
    change w ∉ ({u,v} : Finset (Fin 67))
    rw [mem_insert,mem_singleton,not_or]
    exact ⟨fun h => K.omits (h ▸ hwJ),fun h => hvJ (h ▸ hwJ)⟩
  have hIC := card_le_card hSub
  rw [card_sdiff_of_subset hA,f.isolate_card hP7,hA2] at hIC
  have hCore := f.core_independent_le_two K.indep
  have hFour := K.family_four
  rw [f.family_parts] at hFour
  have hUpper := card_union_le (K.anchors ∩ f.core) (K.anchors ∩ f.isolateSet)
  change (K.anchors ∩ f.isolateSet).card ≤ 1 at hIC
  omega

open Classical in
theorem isolate_pairs_cover_exterior (f : SevenTenThreeIsolateFrame G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP7 : (eightTenHighs G H).card = 7) :
    f.isolateSet.biUnion (isolateExterior G H) = H \ eightTenHighs G H := by
  let I := f.isolateSet
  let R := isolateExterior G H
  let P := eightTenHighs G H
  have hSub : I.biUnion R ⊆ H \ P := fun _ hx => by
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hx
    exact SixIsolateProbe.pair_outside u hu
  have hPairs : (I : Set (Fin 67)).PairwiseDisjoint R := by
    intro u hu v hv huv
    have huP : u ∈ P := (mem_sdiff.mp hu).1
    have hvP : v ∈ P := (mem_sdiff.mp hv).1
    obtain ⟨K⟩ := SixIsolateProbe.exists_probe ctx hH hAlpha huP (f.isolates u hu)
    exact (K.pair_cases huP hvP (f.isolates u hu) (f.isolates v hv)).1
      (f.isolate_other_selected hP7 hu hv huv K)
  have hCards (u : Fin 67) (hu : u ∈ I) : (R u).card = 2 :=
    rank_twelve_eight_ten_isolate_neighbor_pair_card (mem_sdiff.mp hu).1 (f.isolates u hu)
  apply eq_of_subset_of_card_le hSub
  rw [card_sdiff_of_subset (show P ⊆ H from filter_subset _ _),hH,hP7,card_biUnion hPairs,
    sum_congr rfl hCards,sum_const,smul_eq_mul,f.isolate_card hP7]

#print axioms isolate_pairs_cover_exterior

open Classical in
theorem three_isolates_matching_impossible (f : SevenTenThreeIsolateFrame G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP7 : (eightTenHighs G H).card = 7) : False := by
  let P := eightTenHighs G H
  let I := f.isolateSet
  let L := P.biUnion (exclusiveLows G H)
  have hBal : I.biUnion (isolateExterior G H) = H \ P := f.isolate_pairs_cover_exterior ctx hH hAlpha hP7
  obtain ⟨t⟩ := EightTenTerminalFamily.exists_family ctx hH hAlpha
  have hD (x : P) : 2 ≤ t.deficit x := by
    by_contra h
    let J := t.anchors x
    have hJ : G.IsIndepSet J := t.indep x
    have hUpper : (J ∩ P).card ≤ 5 := f.family_independent_le_five hP7 hJ
    have hBudget := (t.row_deficit_budget ctx hH hAlpha x).2.1
    change 6 ≤ (J ∩ P).card + t.deficit x at hBudget
    have hFive : (J ∩ P).card = 5 := by omega
    have hCore := f.core_independent_le_two hJ
    have hCap := card_union_le (J ∩ f.core) (J ∩ I)
    have hFive' := hFive
    change (J ∩ eightTenHighs G H).card = 5 at hFive'
    rw [f.family_parts] at hFive'
    change ((J ∩ f.core) ∪ (J ∩ I)).card = 5 at hFive'
    have hIC : 3 ≤ (J ∩ I).card := by omega
    have hEq : J ∩ I = I := eq_of_subset_of_card_le inter_subset_right
      (by rw [f.isolate_card hP7]; exact hIC)
    have hHighSub : J ∩ H ⊆ J ∩ P := by
      intro y hy
      obtain ⟨hyJ,hyH⟩ := mem_inter.mp hy
      refine mem_inter.mpr ⟨hyJ,?_⟩
      by_contra hyP
      have hyR : y ∈ I.biUnion (isolateExterior G H) :=
        hBal.symm ▸ (show y ∈ H \ P from mem_sdiff.mpr ⟨hyH,hyP⟩)
      obtain ⟨u,hu,hyu⟩ := mem_biUnion.mp hyR
      have huJ := (mem_inter.mp (hEq.symm ▸ hu)).1
      have huy : Bare G u y := (mem_filter.mp hyu).2
      exact hJ huJ hyJ huy.1.ne huy.1
    have hJ6 : (J ∩ H).card = 6 := t.width x
    have hC := card_le_card hHighSub
    omega
  have hSupply := t.family_supply ctx hH hAlpha
  change 4 * P.card + (∑ x : P, t.deficit x) ≤ L.card at hSupply
  have hDsum := sum_le_sum (s := (univ : Finset P)) (f := fun _ => (2 : ℕ))
    (g := t.deficit) (fun x _ => hD x)
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_coe,hP7] at hDsum
  change 14 ≤ ∑ x : P, t.deficit x at hDsum
  rw [show P.card = 7 from hP7] at hSupply
  have hL42 : 42 ≤ L.card := by omega
  obtain ⟨u,hu⟩ := card_pos.mp (by rw [f.isolate_card hP7]; decide : 0 < I.card)
  obtain ⟨J,hJ,hJ12,hJ6,hP4,_,_,_,_,_,_,_⟩ :=
    rank_twelve_eight_ten_isolate_terminal ctx hH hAlpha (mem_sdiff.mp hu).1 (f.isolates u hu)
  have h41 := rank_twelve_eight_ten_family_coverage ctx hJ hJ12 hJ6
  change L.card ≤ 33 + 2 * (J ∩ P).card at h41
  change (J ∩ P).card = 4 at hP4
  omega

#print axioms three_isolates_matching_impossible
end Erdos151.Order67.RankTwelveCrossing.SevenTenThreeIsolateFrame
