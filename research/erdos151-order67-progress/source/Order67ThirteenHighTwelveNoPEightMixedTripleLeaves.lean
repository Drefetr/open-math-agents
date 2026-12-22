import Order67ThirteenHighTwelveNoPEightMixedFourLeaves
import Order67ThirteenHighTwelveNoPEightMixedZeroPairDoubleRetention

/-! At the three double centers, a low with three leaf contacts meets each center's fiber. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_three_double_leaf_contact_profile {G : SimpleGraph (Fin 67)} {H D : Finset (Fin 67)} {l : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (hD : D ⊆ H) (hD3 : D.card = 3)
    (hCap : ∀ q ∈ D, bareContacts G ((D.erase q).biUnion (noPMixedLeaves G H)) l ≤ 2) :
    let N := bareContacts G (D.biUnion (noPMixedLeaves G H)) l
    N ≤ 3 ∧ (N = 3 → ∀ q ∈ D, bareContacts G (noPMixedLeaves G H q) l = 1) := by
  intro N
  let f (q : Fin 67) := bareContacts G (noPMixedLeaves G H q) l
  have hPart : N = ∑ q ∈ D, f q := no_p_mixed_leaf_union_contacts (l := l) ctx hH hAlpha hP hD
  have hEach (q : Fin 67) (hq : q ∈ D) : N ≤ f q + 2 := by
    have h := no_p_mixed_leaf_union_erase_contacts (l := l) ctx hH hAlpha hP hD hq
    change _ + f q = N at h
    have hQ := hCap q hq
    omega
  have h := sum_le_sum (s := D) hEach
  rw [sum_const,smul_eq_mul,hD3,sum_add_distrib,sum_const,smul_eq_mul,hD3,← hPart] at h
  have hN : N ≤ 3 := by omega
  refine ⟨hN,fun h3 q hq => ?_⟩
  have hOne : ∀ p ∈ D, 1 ≤ f p := fun p hp => by have hP := hEach p hp; omega
  have hEq : (∑ p ∈ D, (1 : ℕ)) = ∑ p ∈ D, f p := by
    rw [sum_const,smul_eq_mul,hD3,← hPart]
    omega
  exact ((sum_eq_sum_iff_of_le hOne).mp hEq q hq).symm

#print axioms rank_twelve_three_double_leaf_contact_profile

open Classical in
theorem rank_twelve_double_leaf_triple_exists {G : SimpleGraph (Fin 67)} {H D : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hI0 : (noPEightIsolates G H).card = 0)
    (hD : D ⊆ H \ H.filter (fun y => spokes G H y = 8)) (hD3 : D.card = 3)
    (hCount : ∀ p ∈ D, (noPMixedLeaves G H p).card = 2)
    (hProbes : ∀ p ∈ D, ∀ x ∈ noPMixedLeaves G H p, ∃ K : EightMixedProbe G H x p,
      (D.erase p).biUnion (noPMixedLeaves G H) ⊆ K.anchors ∧ ∀ l ∉ H, bareContacts G K.anchors l ≤ 2)
    {p x : Fin 67} (hp : p ∈ D) (hx : x ∈ noPMixedLeaves G H p) :
    let L := noPMixedLeaves G H
    ∃ l ∉ H, Bare G l x ∧ ∀ q ∈ D, bareContacts G (L q) l = 1 := by
  intro L
  let U := H.filter fun y => spokes G H y = 8
  let W := (D.erase p).biUnion L
  let V := D.biUnion L
  have hDH : D ⊆ H := hD.trans sdiff_subset
  have hDisj : (D : Set (Fin 67)).PairwiseDisjoint L := fun _ h₁ _ h₂ hh =>
    no_p_mixed_leaves_disjoint ctx hH hAlpha hP (hDH h₁) (hDH h₂) hh
  have hW4 : W.card = 4 := by
    have hd : (D.erase p : Set (Fin 67)).PairwiseDisjoint L := fun _ ha _ hb h =>
      hDisj (mem_of_mem_erase ha) (mem_of_mem_erase hb) h
    change ((D.erase p).biUnion L).card = 4
    rw [card_biUnion hd,sum_congr rfl (fun q hq => hCount q (mem_of_mem_erase hq)),
      sum_const,smul_eq_mul,card_erase_of_mem hp,hD3]
  have hWU : W ⊆ U := by
    intro y hy
    obtain ⟨q,_,hq⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp hq).1
  obtain ⟨K,hKW,_⟩ := hProbes p hp x hx
  obtain ⟨hxH,hx8⟩ := mem_filter.mp (mem_filter.mp hx).1
  have hxp := RankTwelveCrossing.flipBare (mem_filter.mp hx).2
  have hyPure (y : Fin 67) (hy : y ∈ W) : PureAt G y := by
    obtain ⟨hyH,hy8⟩ := mem_filter.mp (hWU hy)
    exact (rank_twelve_no_p_eight_regular_of_no_isolate ctx hH hAlpha hP hI0 hyH hy8).2.1
  obtain ⟨l,hl,hTwo⟩ := K.four_selected_leaves_force_low_pair ctx hH hAlpha hP hxH hx8 (hDH hp) hxp hW4
    (fun h => (mem_sdiff.mp (hD hp)).2 (hWU h)) (hWU.trans (filter_subset _ _)) hyPure hKW
  obtain ⟨hlLow,hxl⟩ := mem_filter.mp (mem_sdiff.mp hl).1
  have hlH := (mem_sdiff.mp hlLow).2
  have hCap (q : Fin 67) (hq : q ∈ D) : bareContacts G ((D.erase q).biUnion L) l ≤ 2 := by
    obtain ⟨y,hy⟩ := card_pos.mp (by rw [show (L q).card = 2 from hCount q hq]; decide : 0 < (L q).card)
    obtain ⟨K',hSel,hOff⟩ := hProbes q hq y hy
    exact (card_le_card (filter_subset_filter _ hSel)).trans (hOff l hlH)
  obtain ⟨hN,hEach⟩ := rank_twelve_three_double_leaf_contact_profile ctx hH hAlpha hP hDH hD3 hCap
  change bareContacts G V l ≤ 3 at hN
  have hPart := no_p_mixed_leaf_union_erase_contacts (l := l) ctx hH hAlpha hP hDH hp
  change bareContacts G W l + bareContacts G (L p) l = bareContacts G V l at hPart
  have hHit : 0 < bareContacts G (L p) l := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,RankTwelveCrossing.flipBare hxl⟩⟩
  have hW2 : 2 ≤ bareContacts G W l := hTwo
  have hV3 : bareContacts G V l = 3 := by omega
  exact ⟨l,hlH,RankTwelveCrossing.flipBare hxl,hEach hV3⟩

#print axioms rank_twelve_double_leaf_triple_exists
end Erdos151.Order67
