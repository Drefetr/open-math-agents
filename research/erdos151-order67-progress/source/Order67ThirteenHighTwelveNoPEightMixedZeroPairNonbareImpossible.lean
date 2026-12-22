import Order67ThirteenHighTwelveNoPEightMixedZeroPairNonbareTerminal
import Order67ThirteenHighTwelveNoPEightMixedFourLeaves

/-! Nonbare single centers yield two probes that retain four common leaves. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_p_eight_nonbare_singles_impossible {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (hI0 : (noPEightIsolates G H).card = 0) (hM0 : (noPEightPairMembers G H).card = 0) :
    let X := H \ H.filter fun x => spokes G H x = 8
    let L := noPMixedLeaves G H
    ∀ p ∈ X, ∀ e ∈ X, p ≠ e → (X.filter fun q => (L q).card = 1) = {p,e} →
      (∀ a ∈ X, a ≠ p → a ≠ e → (L a).card = 2) → (X.filter fun q => (L q).card = 2).card = 3 →
      ¬ Bare G p e → False := by
  intro X L p hp e he hpe hSingles hD hD3 hNo
  let U := H.filter fun y => spokes G H y = 8
  let D := X.filter fun q => (L q).card = 2
  have hpS : p ∈ X.filter (fun q => (L q).card = 1) := hSingles.symm ▸ mem_insert_self _ _
  have heS : e ∈ X.filter (fun q => (L q).card = 1) := hSingles.symm ▸ mem_insert_of_mem (mem_singleton_self e)
  have hp1 := (mem_filter.mp hpS).2
  have he1 := (mem_filter.mp heS).2
  obtain ⟨u,hu⟩ := card_pos.mp (by rw [hp1]; decide : 0 < (L p).card)
  obtain ⟨K⟩ := rank_twelve_no_p_eight_probe_at_leaf ctx hH hAlpha hP h8 hp hu
  obtain ⟨v,a,ha,ha2,hv,hO,hCap⟩ :=
    K.zero_pair_nonbare_single_terminal ctx hH hAlpha hP h8 hI0 hM0 hu hp1 he1 hpe hNo hp he hSingles hD
  obtain ⟨x,hx,hxv⟩ := exists_mem_ne (by rw [ha2]; decide : 1 < (L a).card) v
  obtain ⟨Kx⟩ := rank_twelve_no_p_eight_probe_at_leaf ctx hH hAlpha hP h8 ha hx
  obtain ⟨haxU,hax⟩ := mem_filter.mp hx
  obtain ⟨hxH,hx8⟩ := mem_filter.mp haxU
  obtain ⟨haH,haU⟩ := mem_sdiff.mp ha
  have ha8 : spokes G H a ≠ 8 := fun h => haU (mem_filter.mpr ⟨haH,h⟩)
  have hxSix : (Kx.anchors ∩ U).card = 6 := by
    rcases Kx.mark_count with hFive | hSix
    · exact (hNo (Kx.zero_pair_five_forces_singles_bare ctx hH hAlpha hP h8 hxH hx8 haH ha8 (flipBare hax)
        hM0 hFive p hp e he hpe hSingles)).elim
    · exact hSix
  let W := (D.erase a).biUnion L
  have hDH : D ⊆ H := (filter_subset _ _ : D ⊆ X).trans sdiff_subset
  have hDW : (D.erase a : Set (Fin 67)).PairwiseDisjoint L := by
    intro b hb c hc hbc
    exact no_p_mixed_leaves_disjoint ctx hH hAlpha hP (hDH (mem_of_mem_erase hb)) (hDH (mem_of_mem_erase hc)) hbc
  have haD : a ∈ D := mem_filter.mpr ⟨ha,ha2⟩
  have hW4 : W.card = 4 := by
    change ((D.erase a).biUnion L).card = 4
    rw [card_biUnion hDW,sum_congr rfl (fun q hq => (mem_filter.mp (mem_of_mem_erase hq)).2),
      sum_const,smul_eq_mul,card_erase_of_mem haD,show D.card = 3 from hD3]
  have hDis {b c y : Fin 67} (hb : b ∈ X) (hc : c ∈ X) (hbc : b ≠ c) (hy : y ∈ L b) : y ∉ L c :=
    fun h => Finset.disjoint_left.mp (no_p_mixed_leaves_disjoint ctx hH hAlpha hP (mem_sdiff.mp hb).1
      (mem_sdiff.mp hc).1 hbc) hy h
  have hAu : a ≠ p := fun h => by rw [h,hp1] at ha2; omega
  have hxu : x ≠ u := fun h => hDis ha hp hAu hx (h.symm ▸ hu)
  have hxJ : x ∈ K.anchors := by
    by_contra h
    have hh := hO ▸ (show x ∈ U \ K.anchors from mem_sdiff.mpr ⟨haxU,h⟩)
    exact (mem_insert.mp hh).elim hxu (fun h => hxv (mem_singleton.mp h))
  have hW (y : Fin 67) (hy : y ∈ W) : y ∈ U ∧ y ≠ u ∧ y ≠ v ∧ y ≠ x ∧ y ∈ Kx.anchors := by
    obtain ⟨b,hb,hyL⟩ := mem_biUnion.mp hy
    obtain ⟨hba,hbD⟩ := mem_erase.mp hb
    obtain ⟨hbX,hb2⟩ := mem_filter.mp hbD
    have hbp : b ≠ p := fun h => by rw [h,hp1] at hb2; omega
    have hbH := hDH hbD
    exact ⟨(mem_filter.mp hyL).1,fun h => hDis hbX hp hbp hyL (h.symm ▸ hu),
      fun h => hDis hbX ha hba hyL (h.symm ▸ hv),fun h => hDis hbX ha hba hyL (h.symm ▸ hx),
      Kx.six_double_keeps_other_leaves ctx hH hAlpha hP h8 hxSix ha2 haH hbH hba.symm hyL⟩
  have hWJ : W ⊆ K.anchors := by
    intro y hy
    obtain ⟨hyU,hyu,hyv,_,_⟩ := hW y hy
    by_contra h
    have hh := hO ▸ (show y ∈ U \ K.anchors from mem_sdiff.mpr ⟨hyU,h⟩)
    exact (mem_insert.mp hh).elim hyu (fun h => hyv (mem_singleton.mp h))
  exact Kx.four_selected_leaves_impossible ctx hH hAlpha hP hxH hx8 haH (flipBare hax) hW4
    (fun h => (hW x h).2.2.2.1 rfl) (fun h => haU (hW a h).1)
    (fun y hy => (mem_filter.mp (hW y hy).1).1)
    (fun y hy => (rank_twelve_no_p_eight_regular_of_no_isolate ctx hH hAlpha hP hI0
      (mem_filter.mp (hW y hy).1).1 (mem_filter.mp (hW y hy).1).2).2.1)
    (fun y hy => (hW y hy).2.2.2.2) hxJ hWJ
    (fun l hl => hCap l (fun h => hl (h.symm ▸ (mem_filter.mp (mem_filter.mp hu).1).1)))

#print axioms rank_twelve_no_p_eight_nonbare_singles_impossible
end Erdos151.Order67
