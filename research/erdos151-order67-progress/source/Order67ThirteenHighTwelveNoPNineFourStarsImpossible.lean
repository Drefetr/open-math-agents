import Order67ThirteenHighTwelveNoPNineFourStarsLowCap

/-! The six opposing leaves cannot all reach the three discarded spokes. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem no_p_mixed_leaf_crosses_other_center_row
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q u x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (hp : p ∈ H) (hp8 : spokes G H p ≠ 8) (hq : q ∈ H) (hpq : q ≠ p)
    (hu : u ∈ noPMixedLeaves G H p) (hx : x ∈ noPMixedLeaves G H q) :
    ∃ l ∈ (lows H).filter (Bare G u), Bare G x l := by
  let C := (lows H).filter (Bare G u)
  obtain ⟨huU,hpu⟩ := mem_filter.mp hu
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  obtain ⟨hxU,hqx⟩ := mem_filter.mp hx
  obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
  have hpx : ¬ G.Adj p x := fun h => hpq
    (rank_twelve_no_eight_ten_eight_spoke_bare_mate_unique ctx hH hAlpha hP hxH hx8 hq hp (flipBare hqx) h.symm)
  have hpMiss : ∀ l ∈ C, ¬ G.Adj p l := fun l hl h => (mem_filter.mp hl).2.2 ⟨p,hpu.1,h⟩
  have hHit : ∃ l ∈ C, G.Adj x l := by
    by_contra! h
    have hClique := rank_twelve_no_eight_ten_missing_eight_spokes_clique ctx hH hAlpha hP huH hu8
    have hpNe : p ≠ x := fun he => hp8 (he.symm ▸ hx8)
    exact hpx (hClique (mem_filter.mpr ⟨hp,hpMiss⟩) (mem_filter.mpr ⟨hxH,h⟩) hpNe)
  obtain ⟨l,hl,hxl⟩ := hHit
  exact ⟨l,hl,no_p_mixed_leaf_pure ctx hH hAlpha hP hq hx l hxl⟩

open Classical in
theorem rank_twelve_four_double_stars_impossible
    {G : SimpleGraph (Fin 67)} {H X : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (hX : X ⊆ H \ H.filter (fun x => spokes G H x = 8)) (hX4 : X.card = 4)
    (hL2 : ∀ p ∈ X, (noPMixedLeaves G H p).card = 2)
    (hProbes : ∀ p ∈ X, ∀ u ∈ noPMixedLeaves G H p, ∃ J : Finset (Fin 67),
      G.IsIndepSet J ∧ (X.erase p).biUnion (noPMixedLeaves G H) ⊆ J ∧
        bareContacts G (J \ H) u = 5 ∧ ∀ l ∉ H, bareContacts G J l ≤ 2) : False := by
  let L := noPMixedLeaves G H
  let V := X.biUnion L
  have hXH : X ⊆ H := hX.trans sdiff_subset
  have hD : (X : Set (Fin 67)).PairwiseDisjoint L :=
    fun _ hp _ hq h => no_p_mixed_leaves_disjoint ctx hH hAlpha hP (hXH hp) (hXH hq) h
  have hCap (l : Fin 67) (hl : l ∉ H) : bareContacts G V l ≤ 2 := by
    apply rank_twelve_four_double_star_low_cap ctx hH hAlpha hP hXH hX4
    intro p hp
    obtain ⟨u,hu⟩ := card_pos.mp (by rw [show (L p).card = 2 from hL2 p hp]; decide : 0 < (L p).card)
    obtain ⟨J,_,hS,_,hOff⟩ := hProbes p hp u hu
    exact ⟨J,hS,hOff l hl⟩
  obtain ⟨p,hp⟩ := card_pos.mp (by rw [hX4]; decide : 0 < X.card)
  obtain ⟨u,hu⟩ := card_pos.mp (by rw [show (L p).card = 2 from hL2 p hp]; decide : 0 < (L p).card)
  obtain ⟨J,hJ,hSel,hRet,_⟩ := hProbes p hp u hu
  let W := (X.erase p).biUnion L
  let C := (lows H).filter (Bare G u)
  let R := C \ J
  have hu8 := (mem_filter.mp (mem_filter.mp hu).1).2
  have hp8 : spokes G H p ≠ 8 := fun h => (mem_sdiff.mp (hX hp)).2 (mem_filter.mpr ⟨hXH hp,h⟩)
  have hV (x : Fin 67) (hx : x ∈ W) : x ∈ V := by
    obtain ⟨q,hq,hxq⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨q,mem_of_mem_erase hq,hxq⟩
  have huV : u ∈ V := mem_biUnion.mpr ⟨p,hp,hu⟩
  have huW : u ∉ W := by
    intro h
    obtain ⟨q,hq,huq⟩ := mem_biUnion.mp h
    exact Finset.disjoint_left.mp (hD hp (mem_of_mem_erase hq) (mem_erase.mp hq).1.symm) hu huq
  have hW6 : W.card = 6 := by
    change ((X.erase p).biUnion L).card = 6
    have hDE : (↑(X.erase p) : Set (Fin 67)).PairwiseDisjoint L :=
      fun _ ha _ hb h => hD (mem_of_mem_erase ha) (mem_of_mem_erase hb) h
    rw [card_biUnion hDE,sum_congr rfl (fun q hq => hL2 q (mem_of_mem_erase hq)),
      sum_const,smul_eq_mul,card_erase_of_mem hp,hX4]
  have hR3 : R.card = 3 := by
    have hEq : C ∩ J = (J \ H).filter (Bare G u) := by
      ext x
      simp only [C,lows,mem_inter,mem_filter,mem_sdiff,mem_univ,true_and]
      tauto
    have hC8 : C.card = 8 := hu8
    have hCut := card_sdiff_add_card_inter C J
    rw [hEq,hC8] at hCut
    change R.card + bareContacts G (J \ H) u = 8 at hCut
    omega
  let N (l : Fin 67) := W.filter (Bare G l)
  have hCover : W ⊆ R.biUnion N := by
    intro x hx
    obtain ⟨q,hq,hxQ⟩ := mem_biUnion.mp hx
    obtain ⟨l,hlC,hxl⟩ := no_p_mixed_leaf_crosses_other_center_row ctx hH hAlpha hP (hXH hp) hp8
      (hXH (mem_of_mem_erase hq)) (mem_erase.mp hq).1 hu hxQ
    have hlR : l ∈ R := mem_sdiff.mpr ⟨hlC,fun hlJ => hJ (hSel hx) hlJ hxl.1.ne hxl.1⟩
    exact mem_biUnion.mpr ⟨l,hlR,mem_filter.mpr ⟨hx,flipBare hxl⟩⟩
  have hN (l : Fin 67) (hl : l ∈ R) : (N l).card ≤ 1 := by
    have hlC := (mem_sdiff.mp hl).1
    have hNot : l ∉ H := (mem_sdiff.mp (mem_filter.mp hlC).1).2
    have huL := flipBare (mem_filter.mp hlC).2
    have hSub : insert u (N l) ⊆ V.filter (Bare G l) := insert_subset (mem_filter.mpr ⟨huV,huL⟩)
      (fun x hx => mem_filter.mpr ⟨hV x (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
    have h := card_le_card hSub
    rw [card_insert_of_notMem (fun huN => huW (mem_filter.mp huN).1)] at h
    have hLe : (N l).card + 1 ≤ bareContacts G V l := h
    exact Nat.le_of_add_le_add_right (hLe.trans (hCap l hNot))
  have hMass := (card_le_card hCover).trans (card_biUnion_le : (R.biUnion N).card ≤ ∑ l ∈ R, (N l).card)
  have hSmall := sum_le_sum (s := R) (g := fun _ => 1) hN
  rw [sum_const,smul_eq_mul,hR3] at hSmall
  omega

#print axioms rank_twelve_four_double_stars_impossible
end Erdos151.Order67
