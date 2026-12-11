import Order67ThirteenHighTwelveEightTenNineLowCapacity

/-! Three distinct low contacts from a second group cannot survive a leaf terminal. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_eight_ten_nine_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h9 : (eightTenHighs G H).card = 9) : False := by
  obtain ⟨f⟩ := EightTenNineFrame.exists_frame ctx hH hAlpha h9
  have hM : f.middles.card = 3 := by
    change (eightTenHighs G H \ f.leaves).card = _
    rw [card_sdiff_of_subset f.leaf_subset,h9,f.leaf_card]
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < f.middles.card by rw [hM]; decide)
  obtain ⟨n,hn'⟩ := card_pos.mp (show 0 < (f.middles.erase m).card by rw [card_erase_of_mem hm,hM]; decide)
  have hn := mem_of_mem_erase hn'
  have hmn := (ne_of_mem_erase hn').symm
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (f.pair m).card by rw [f.pair_card hm]; decide)
  obtain ⟨hvS,hmv⟩ := f.mem_pair.mp hv
  obtain ⟨y,hy,hvy⟩ := f.leaf_exterior hvS
  obtain ⟨J,hJ,_,_,hRow,_,hRet,_,_,_,_,_,hOff,_⟩ := rank_twelve_eight_ten_nine_leaf_terminal ctx hH hAlpha
    f.supply f.leaf_subset f.leaf_card f.middle_row f.pair_row hvS hm (flipBare hmv) hy hvy
  have hyb := (f.exterior_grade_and_edge ctx hH hAlpha h9 hm (f.mem_exterior.mpr ⟨hy,v,hv,hvy⟩)).1
  have hPair := f.selected_other_pair hm hn hmn hRow
  let C := bareRow G v \ H
  let Z := insert n (f.pair n)
  have hC : C.card = 8 := f.leaf_low_card hvS
  have hnNot : n ∉ f.pair n := fun h => (mem_sdiff.mp hn).2 (f.mem_pair.mp h).1
  have hZ : Z.card = 3 := by
    change (insert n (f.pair n)).card = _
    rw [card_insert_of_notMem hnNot,f.pair_card hn]
  have hData (x : Z) : ∃ l ∈ C, Bare G x.val l := f.other_group_meets_leaf_lows ctx hH hAlpha h9 hm hn hmn hv x.property
  choose a ha using hData
  have hInj : Set.InjOn a (Z.attach : Set Z) := by
    intro x _ z _ he
    apply Subtype.ext
    exact f.other_group_low_injective ctx hH hAlpha h9 hm hn hmn hv (ha x).1 x.val x.property z.val z.property
      (ha x).2 (he.symm ▸ (ha z).2)
  have hNotRet (x : Z) : a x ∉ J := by
    intro hL
    have hx : x.val ∈ insert n (f.pair n) := x.property
    rcases mem_insert.mp hx with hx | hx
    · have hNL : Bare G n (a x) := hx ▸ (ha x).2
      have hSub : insert (a x) (f.pair n) ⊆ J.filter (Bare G n) := by
        apply insert_subset (mem_filter.mpr ⟨hL,hNL⟩)
        exact fun w hw => mem_filter.mpr ⟨hPair hw,(f.mem_pair.mp hw).2⟩
      have hNot : a x ∉ f.pair n := fun h => (mem_sdiff.mp (ha x).1).2
        ((filter_subset _ _) (f.leaf_subset (f.mem_pair.mp h).1))
      have hLo := card_le_card hSub
      rw [card_insert_of_notMem hNot,f.pair_card hn] at hLo
      change 3 ≤ bareContacts G J n at hLo
      have hNV : n ≠ v := fun he => (mem_sdiff.mp hn).2 (he.symm ▸ hvS)
      exact (Nat.not_succ_le_self 2) (hLo.trans (hOff hyb n hNV))
    · exact hJ (hPair hx) hL (ha x).2.1.ne (ha x).2.1
  have hLostSub : Z.attach.image a ⊆ C \ J := by
    intro l hl
    obtain ⟨x,_,rfl⟩ := mem_image.mp hl
    exact mem_sdiff.mpr ⟨(ha x).1,hNotRet x⟩
  have hLost := card_le_card hLostSub
  rw [card_image_of_injOn hInj,card_attach,hZ] at hLost
  have hRetSub : (J \ H).filter (Bare G v) ⊆ C ∩ J := fun l hl => by
    obtain ⟨hL,hvl⟩ := mem_filter.mp hl
    obtain ⟨hlJ,hlH⟩ := mem_sdiff.mp hL
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hvl⟩,hlH⟩,hlJ⟩
  have hRetBound := card_le_card hRetSub
  change bareContacts G (J \ H) v ≤ _ at hRetBound
  have hPart := card_sdiff_add_card_inter C J
  omega

#print axioms rank_twelve_eight_ten_nine_impossible
end Erdos151.Order67
