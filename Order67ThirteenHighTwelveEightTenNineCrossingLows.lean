import Order67ThirteenHighTwelveEightTenNineExteriorShape
import Order67ThirteenHighTwelveEightSpokesElevenImpossible
import Order67ThirteenHighTwelveEightTenPure

/-! All three family highs of a different group have a bare contact into a leaf's low row. -/
namespace Erdos151.Order67.EightTenNineFrame

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs bare_row_independent)
open RankTwelveCrossing (flipBare)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (f : EightTenNineFrame G H)

theorem middle_high_row {m : Fin 67} (hm : m ∈ f.middles) :
    ∀ x ∈ H, Bare G m x → x ∈ f.pair m := by
  classical
  obtain ⟨_,hc,hb⟩ := mem_filter.mp (mem_sdiff.mp hm).1
  obtain ⟨hAdd,hCross⟩ := bare_row_cut (G := G) (H := H) m
  have hCard : bareContacts G H m = (f.pair m).card := by rw [f.pair_card hm]; omega
  have hEq : f.pair m = H.filter (Bare G m) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨hxS,hmx⟩ := f.mem_pair.mp hx
      exact mem_filter.mpr ⟨(filter_subset _ _) (f.leaf_subset hxS),hmx⟩
    · exact hCard.le
  intro x hx hmx
  rw [hEq]
  exact mem_filter.mpr ⟨hx,hmx⟩

theorem leaf_low_card {v : Fin 67} (hv : v ∈ f.leaves) : (bareRow G v \ H).card = 8 := by
  classical
  have hv8 := (mem_filter.mp (f.leaf_subset hv)).2.1
  have he : bareRow G v \ H = (lows H).filter (Bare G v) := by
    ext z
    simp [bareRow,lows,and_comm]
  rw [he]
  exact hv8

theorem other_group_meets_leaf_lows (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h9 : (eightTenHighs G H).card = 9) {m n v x : Fin 67}
    (hm : m ∈ f.middles) (hn : n ∈ f.middles) (hmn : m ≠ n) (hv : v ∈ f.pair m)
    (hx : x ∈ insert n (f.pair n)) : ∃ l ∈ bareRow G v \ H, Bare G x l := by
  classical
  let C := bareRow G v \ H
  have hxP : x ∈ eightTenHighs G H := by
    rcases mem_insert.mp hx with rfl | hx
    · exact (mem_sdiff.mp hn).1
    · exact f.leaf_subset (f.mem_pair.mp hx).1
  obtain ⟨hxH,hx8,hx10⟩ := mem_filter.mp hxP
  have hxPure := rank_twelve_eight_ten_pure ctx hH hAlpha hxH hx10 hx8
  obtain ⟨hvS,hmv⟩ := f.mem_pair.mp hv
  obtain ⟨y,hy,hvy⟩ := f.leaf_exterior hvS
  have hym := f.mem_exterior.mpr ⟨hy,v,hv,hvy⟩
  have hmH := (filter_subset _ _) (mem_sdiff.mp hm).1
  have hyH := (mem_sdiff.mp hy).1
  have hC : C.card = 8 := f.leaf_low_card hvS
  have hMiss : x ∉ f.pair m := by
    rcases mem_insert.mp hx with rfl | hx
    · exact fun h => (mem_sdiff.mp hn).2 (f.mem_pair.mp h).1
    · exact fun h => Finset.disjoint_left.mp (f.pair_disjoint hm hn hmn) h hx
  have hxm : ¬ G.Adj x m := fun ha => hMiss (f.middle_high_row hm x hxH (flipBare (hxPure m ha)))
  have hxy : ¬ G.Adj x y := by
    intro ha
    have h : x ∈ (eightTenHighs G H).filter (Bare G y) := mem_filter.mpr ⟨hxP,flipBare (hxPure y ha)⟩
    rw [f.exterior_inside_pair ctx hH hAlpha h9 hm hym] at h
    exact hMiss h
  have hyM : ¬ G.Adj y m := fun ha => hvy.2 ⟨m,hmv.1,ha.symm⟩
  by_contra hnL
  have hMissC : ∀ z ∈ C, ¬ G.Adj x z := fun z hz ha => hnL ⟨z,hz,hxPure z ha⟩
  have hMC : ∀ z ∈ C, ¬ G.Adj m z := fun z hz ha => (mem_filter.mp (mem_sdiff.mp hz).1).2.2 ⟨m,hmv.1,ha⟩
  have hYC : ∀ z ∈ C, ¬ G.Adj y z := fun z hz ha => (mem_filter.mp (mem_sdiff.mp hz).1).2.2 ⟨y,hvy.1.symm,ha⟩
  have hIC : G.IsIndepSet C := (bare_row_independent (G := G) v).mono (coe_subset.mpr sdiff_subset)
  have hIM : G.IsIndepSet (↑(insert m C) : Set (Fin 67)) := indep_insert_of_misses hIC hMC
  have hIY : G.IsIndepSet (↑(insert y (insert m C)) : Set (Fin 67)) := indep_insert_of_misses hIM fun z hz => by
    rcases mem_insert.mp hz with rfl | hz
    · exact hyM
    · exact hYC z hz
  let I := insert x (insert y (insert m C))
  have hI : G.IsIndepSet I := indep_insert_of_misses hIY fun z hz => by
    rcases mem_insert.mp hz with rfl | hz
    · exact hxy
    rcases mem_insert.mp hz with rfl | hz
    · exact hxm
    · exact hMissC z hz
  have no_h_in_C (z : Fin 67) (hz : z ∈ H) : z ∉ C := fun h => (mem_sdiff.mp h).2 hz
  have hxM : x ≠ m := by
    rcases mem_insert.mp hx with rfl | hx
    · exact hmn.symm
    · exact fun h => (mem_sdiff.mp hm).2 (h ▸ (f.mem_pair.mp hx).1)
  have hyM' : y ≠ m := fun h => (mem_sdiff.mp hy).2 (h.symm ▸ (mem_sdiff.mp hm).1)
  have hxy' : x ≠ y := fun h => (mem_sdiff.mp hy).2 (h ▸ hxP)
  have hI11 : I.card = 11 := by
    change (insert x (insert y (insert m C))).card = 11
    have hyN : y ∉ insert m C := fun h => (mem_insert.mp h).elim hyM' (no_h_in_C _ hyH)
    have hxN : x ∉ insert y (insert m C) := fun h =>
      (mem_insert.mp h).elim hxy' (fun h => (mem_insert.mp h).elim hxM (no_h_in_C _ hxH))
    rw [card_insert_of_notMem hxN,card_insert_of_notMem hyN,card_insert_of_notMem (no_h_in_C _ hmH),hC]
  have hRet := card_le_card (show C ⊆ (I \ H).filter (Bare G v) from fun l hl =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hl)),(mem_sdiff.mp hl).2⟩,
      (mem_filter.mp (mem_sdiff.mp hl).1).2⟩)
  change C.card ≤ bareContacts G (I \ H) v at hRet
  exact rank_twelve_eleven_with_eight_low_spokes_impossible ctx hH hAlpha ((filter_subset _ _) (f.leaf_subset hvS)) hI hI11 (hC ▸ hRet)

#print axioms other_group_meets_leaf_lows
end Erdos151.Order67.EightTenNineFrame
