import Order67ThirteenHighTwelveNoPNineMixedLeafCount

/-! Every eight-spoke high is a mixed leaf, a pair member, or bare-isolated in the high set. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
noncomputable def noPEightIsolates (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) : Finset (Fin 67) :=
  (H.filter fun x => spokes G H x = 8).filter (fun x => bareContacts G H x = 0)

open Classical in
theorem no_p_eight_spoke_high_partition
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅) :
    let U := H.filter fun x => spokes G H x = 8
    let X := H \ U
    U.card = (∑ p ∈ X, (noPMixedLeaves G H p).card) + (noPEightPairMembers G H).card + (noPEightIsolates G H).card := by
  intro U X
  let L := noPMixedLeaves G H
  let V := X.biUnion L
  let M := noPEightPairMembers G H
  let I := noPEightIsolates G H
  have hXH : X ⊆ H := sdiff_subset
  have hDisj : Disjoint V M := by
    apply Finset.disjoint_left.mpr
    intro x hx hxM
    obtain ⟨p,hp,hxp⟩ := mem_biUnion.mp hx
    have hp8 : spokes G H p ≠ 8 := fun h => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hXH hp,h⟩)
    exact Finset.disjoint_left.mp (no_p_mixed_leaf_set_disjoint_pairs ctx hH hAlpha hP (hXH hp) hp8) hxp hxM
  have hIso : Disjoint (V ∪ M) I := by
    apply Finset.disjoint_left.mpr
    intro x hx hxI
    have hx0 := (mem_filter.mp hxI).2
    have hNone : ∀ y ∈ H, ¬ Bare G x y := by
      intro y hy hxy
      have hPos : 0 < bareContacts G H x := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hxy⟩⟩
      omega
    rcases mem_union.mp hx with hxV | hxM
    · obtain ⟨p,hp,hxp⟩ := mem_biUnion.mp hxV
      exact hNone p (hXH hp) (flipBare (mem_filter.mp hxp).2)
    · obtain ⟨y,hy,hxy⟩ := no_p_eight_pair_has_mate hxM
      exact hNone y (mem_filter.mp (mem_filter.mp hy).1).1 hxy
  have hU : U = (V ∪ M) ∪ I := by
    ext x
    constructor
    · intro hx
      by_cases hZero : bareContacts G H x = 0
      · exact mem_union_right _ (mem_filter.mpr ⟨hx,hZero⟩)
      · obtain ⟨y,hy⟩ := card_pos.mp (by change 0 < bareContacts G H x; omega : 0 < (H.filter (Bare G x)).card)
        obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
        by_cases hyU : y ∈ U
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,card_pos.mpr ⟨y,mem_filter.mpr ⟨hyU,hxy⟩⟩⟩))
        · have hyX : y ∈ X := mem_sdiff.mpr ⟨hyH,hyU⟩
          exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨y,hyX,mem_filter.mpr ⟨hx,flipBare hxy⟩⟩))
    · intro hx
      rcases mem_union.mp hx with h | hxI
      · rcases mem_union.mp h with hxV | hxM
        · obtain ⟨p,_,hxp⟩ := mem_biUnion.mp hxV
          exact (mem_filter.mp hxp).1
        · exact (mem_filter.mp hxM).1
      · exact (mem_filter.mp hxI).1
  have hLeaves : (X : Set (Fin 67)).PairwiseDisjoint L :=
    fun _ hp _ hq h => no_p_mixed_leaves_disjoint ctx hH hAlpha hP (hXH hp) (hXH hq) h
  have hCount : V.card = ∑ p ∈ X, (L p).card := card_biUnion hLeaves
  have h := congrArg Finset.card hU
  rw [card_union_of_disjoint hIso,card_union_of_disjoint hDisj,hCount] at h
  exact h

#print axioms no_p_eight_spoke_high_partition
end Erdos151.Order67
