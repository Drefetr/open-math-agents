import Order67ThirteenHighTwelveEightTenNineGroups

/-! A leaf pair cannot split its exterior contacts across two highs. -/
namespace Erdos151.Order67.EightTenNineFrame

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (f : EightTenNineFrame G H)

theorem split_inside_row (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    {m v y z : Fin 67} (hm : m ∈ f.middles) (hv : v ∈ f.pair m)
    (hy : y ∈ H \ eightTenHighs G H) (hvy : Bare G v y) (hz : z ∈ f.exterior m) (hyz : y ≠ z) :
    ∀ x ∈ eightTenHighs G H, Bare G y x → x = v := by
  classical
  obtain ⟨hzH,w,hw,hwz⟩ := f.mem_exterior.mp hz
  have hvS := (f.mem_pair.mp hv).1
  have hwn : w ≠ v := fun h => hyz (f.exterior_neighbor_unique hvS hy hzH hvy (h ▸ hwz))
  have hPair : f.pair m = {w,v} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hw (singleton_subset_iff.mpr hv))
    rw [card_insert_of_notMem (by simpa using hwn),card_singleton,f.pair_card hm]
  intro x hx hyx
  have hxS : x ∈ f.leaves := by
    by_contra hn
    exact f.middle_no_exterior (mem_sdiff.mpr ⟨hx,hn⟩) hy (flipBare hyx)
  obtain ⟨n,hn,hxn⟩ := f.leaf_middle hxS
  have hny : y ∈ f.exterior n := f.mem_exterior.mpr ⟨hy,x,f.mem_pair.mpr ⟨hxS,flipBare hxn⟩,flipBare hyx⟩
  have hmy : y ∈ f.exterior m := f.mem_exterior.mpr ⟨hy,v,hv,hvy⟩
  have hnm : n = m := by
    by_contra hne
    exact Finset.disjoint_left.mp (f.exterior_disjoint ctx hH hAlpha hn hm hne) hny hmy
  subst n
  have hxP := f.mem_pair.mpr ⟨hxS,flipBare hxn⟩
  rw [hPair,mem_insert,mem_singleton] at hxP
  rcases hxP with rfl | he
  · exact (hyz (f.exterior_neighbor_unique hxS hy hzH (flipBare hyx) hwz)).elim
  · exact he

open Classical in
theorem single_other_exterior_crossings
    {J : Finset (Fin 67)} {m n y z : Fin 67}
    (hm : m ∈ f.middles) (hn : n ∈ f.middles) (hmn : m ≠ n)
    (hy : y ∈ H \ eightTenHighs G H) (hz : z ∈ f.exterior n) (hSingle : (f.exterior n).card = 1)
    (hyJ : y ∈ J) (hyz : Bare G y z)
    (hRow : J ∩ eightTenHighs G H = insert m (f.leaves \ f.pair m))
    : 3 ≤ bareContacts G J z := by
  classical
  have hRow' : J ∩ eightTenHighs G H = insert m (f.leaves \ f.leaves.filter (Bare G m)) := hRow
  have hSub : insert y (f.pair n) ⊆ J.filter (Bare G z) := by
    apply insert_subset (mem_filter.mpr ⟨hyJ,flipBare hyz⟩)
    intro x hx
    exact mem_filter.mpr ⟨f.selected_other_pair hm hn hmn hRow' hx,flipBare (f.single_exterior_sees_pair hz hSingle hx)⟩
  have hyN : y ∉ f.pair n := fun h => (mem_sdiff.mp hy).2 (f.leaf_subset (f.mem_pair.mp h).1)
  have hc := card_le_card hSub
  rw [card_insert_of_notMem hyN,f.pair_card hn] at hc
  exact hc

theorem exterior_single (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h9 : (eightTenHighs G H).card = 9) {m : Fin 67} (hm : m ∈ f.middles) :
    (f.exterior m).card = 1 := by
  classical
  let P := eightTenHighs G H
  have hP : P ⊆ H := filter_subset _ _
  have hOut : (H \ P).card = 4 := by rw [card_sdiff_of_subset hP,hH,h9]
  have hPos := card_pos.mpr (f.exterior_nonempty hm)
  by_contra hNot
  have hSplit : 2 ≤ (f.exterior m).card := by omega
  obtain ⟨y,hy⟩ := f.exterior_nonempty hm
  have hZ : 0 < ((f.exterior m).erase y).card := by rw [card_erase_of_mem hy]; omega
  obtain ⟨z,hz⟩ := card_pos.mp hZ
  obtain ⟨hyH,v,hv,hvy⟩ := f.mem_exterior.mp hy
  have he := f.split_inside_row ctx hH hAlpha hm hv hyH hvy (mem_of_mem_erase hz) (ne_of_mem_erase hz).symm
  let T := (H \ P).erase y
  have hT : T.card = 3 := by rw [show T = (H \ P).erase y from rfl,card_erase_of_mem hyH,hOut]
  have hCut (x : Fin 67) (hx : x ∈ H.filter (Bare G y)) : x = v ∨ x ∈ T := by
    obtain ⟨hxH,hyx⟩ := mem_filter.mp hx
    by_cases hxP : x ∈ P
    · exact Or.inl (he x hxP hyx)
    · exact Or.inr (mem_erase.mpr ⟨hyx.1.ne.symm,mem_sdiff.mpr ⟨hxH,hxP⟩⟩)
  have hWeak : H.filter (Bare G y) ⊆ insert v T := fun x hx => mem_insert.mpr (hCut x hx)
  have hWeakCard := (card_le_card hWeak).trans (card_insert_le v T)
  change bareContacts G H y ≤ _ at hWeakCard
  rw [hT] at hWeakCard
  obtain ⟨J,_,_,_,hRow,hHigh,_,_,hy10,hLabel,_,_,hOff,_⟩ := rank_twelve_eight_ten_nine_leaf_terminal ctx hH hAlpha
    f.supply f.leaf_subset f.leaf_card f.middle_row f.pair_row (f.mem_pair.mp hv).1 hm
    (flipBare (f.mem_pair.mp hv).2) hyH hvy
  obtain ⟨hAdd,_⟩ := bare_row_cut (G := G) (H := H) y
  have hyb : bareDegree G y = 10 := by rcases hLabel with h | h <;> omega
  have hyJ : y ∈ J := (mem_inter.mp (show y ∈ J ∩ H by rw [hHigh]; exact mem_insert_self _ _)).1
  have hM : (f.middles.erase m).card = 2 := by
    rw [card_erase_of_mem hm]
    change (P \ f.leaves).card - 1 = _
    rw [card_sdiff_of_subset f.leaf_subset,h9,f.leaf_card]
  obtain ⟨n,k,hnk,hNk⟩ := card_eq_two.mp hM
  have hNM : n ∈ f.middles.erase m := by rw [hNk]; exact mem_insert_self _ _
  have hKM : k ∈ f.middles.erase m := by rw [hNk]; simp
  have hn := mem_of_mem_erase hNM
  have hk := mem_of_mem_erase hKM
  obtain ⟨a,ha⟩ := f.exterior_nonempty hn
  obtain ⟨b,hb⟩ := f.exterior_nonempty hk
  have hAn : a ≠ y := fun h => Finset.disjoint_left.mp
    (f.exterior_disjoint ctx hH hAlpha hn hm (ne_of_mem_erase hNM)) ha (h.symm ▸ hy)
  have hBn : b ≠ y := fun h => Finset.disjoint_left.mp
    (f.exterior_disjoint ctx hH hAlpha hk hm (ne_of_mem_erase hKM)) hb (h.symm ▸ hy)
  have hAB : a ≠ b := fun h => Finset.disjoint_left.mp
    (f.exterior_disjoint ctx hH hAlpha hn hk hnk) (h ▸ ha) hb
  have haH := (f.mem_exterior.mp ha).1
  have hbH := (f.mem_exterior.mp hb).1
  have hvP := f.leaf_subset (f.mem_pair.mp hv).1
  have haV : a ≠ v := fun h => (mem_sdiff.mp haH).2 (h.symm ▸ hvP)
  have hbV : b ≠ v := fun h => (mem_sdiff.mp hbH).2 (h.symm ▸ hvP)
  have hNoA (hadj : Bare G y a) : False := by
    have hl := f.single_other_exterior_crossings hm hn (ne_of_mem_erase hNM).symm hyH ha
      (f.split_other_single ctx hH hAlpha h9 hm hn (ne_of_mem_erase hNM).symm hSplit) hyJ hadj hRow
    have hu := hOff hyb a haV
    omega
  have hNoB (hadj : Bare G y b) : False := by
    have hl := f.single_other_exterior_crossings hm hk (ne_of_mem_erase hKM).symm hyH hb
      (f.split_other_single ctx hH hAlpha h9 hm hk (ne_of_mem_erase hKM).symm hSplit) hyJ hadj hRow
    have hu := hOff hyb b hbV
    omega
  have hStrong : H.filter (Bare G y) ⊆ insert v ((T.erase a).erase b) := by
    intro x hx
    rcases hCut x hx with rfl | hxT
    · exact mem_insert_self _ _
    · have hyx := (mem_filter.mp hx).2
      exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => hNoB (h ▸ hyx),
        mem_erase.mpr ⟨fun h => hNoA (h ▸ hyx),hxT⟩⟩)
  have haT : a ∈ T := mem_erase.mpr ⟨hAn,haH⟩
  have hbT : b ∈ T.erase a := mem_erase.mpr ⟨hAB.symm,mem_erase.mpr ⟨hBn,hbH⟩⟩
  have hStrongCard := (card_le_card hStrong).trans (card_insert_le v ((T.erase a).erase b))
  change bareContacts G H y ≤ _ at hStrongCard
  rw [card_erase_of_mem hbT,card_erase_of_mem haT,hT] at hStrongCard
  rcases hLabel with h | h <;> omega

#print axioms split_inside_row
#print axioms single_other_exterior_crossings
#print axioms exterior_single
end Erdos151.Order67.EightTenNineFrame
