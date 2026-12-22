import Order67ThirteenHighTwelveEightTenNineCrossingLows

/-! A low in a leaf's row can meet at most one high from each other family group. -/
namespace Erdos151.Order67.EightTenNineFrame

open Finset SimpleGraph
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (f : EightTenNineFrame G H)

theorem other_pair_low_capacity (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h9 : (eightTenHighs G H).card = 9) {m n v l : Fin 67}
    (hm : m ∈ f.middles) (hn : n ∈ f.middles) (hmn : m ≠ n) (hv : v ∈ f.pair m) (hl : l ∈ bareRow G v \ H) :
    ∀ a ∈ f.pair n, ∀ b ∈ f.pair n, Bare G a l → Bare G b l → a = b := by
  classical
  intro a ha b hb hal hbl
  by_contra hAB
  have hM : f.middles.card = 3 := by
    change (eightTenHighs G H \ f.leaves).card = _
    rw [card_sdiff_of_subset f.leaf_subset,h9,f.leaf_card]
  have hn' : n ∈ f.middles.erase m := mem_erase.mpr ⟨hmn.symm,hn⟩
  have hK : 0 < ((f.middles.erase m).erase n).card := by
    rw [card_erase_of_mem hn',card_erase_of_mem hm,hM]
    decide
  obtain ⟨k,hk⟩ := card_pos.mp hK
  have hk' := mem_of_mem_erase hk
  have hkM := mem_of_mem_erase hk'
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (f.pair k).card by rw [f.pair_card hkM]; decide)
  obtain ⟨hwS,hkw⟩ := f.mem_pair.mp hw
  obtain ⟨y,hy,hwy⟩ := f.leaf_exterior hwS
  obtain ⟨J,_,_,_,hRow,_,_,_,_,_,_,_,hOff,_⟩ := rank_twelve_eight_ten_nine_leaf_terminal ctx hH hAlpha
    f.supply f.leaf_subset f.leaf_card f.middle_row f.pair_row hwS hkM (flipBare hkw) hy hwy
  have hyb := (f.exterior_grade_and_edge ctx hH hAlpha h9 hkM (f.mem_exterior.mpr ⟨hy,w,hw,hwy⟩)).1
  have hV := f.selected_other_pair hkM hm (ne_of_mem_erase hk') hRow hv
  have hPair := f.selected_other_pair hkM hn (ne_of_mem_erase hk) hRow
  have hvBare := (mem_filter.mp (mem_sdiff.mp hl).1).2
  have hvF : v ∈ J.filter (Bare G l) := mem_filter.mpr ⟨hV,flipBare hvBare⟩
  have haF : a ∈ J.filter (Bare G l) := mem_filter.mpr ⟨hPair ha,flipBare hal⟩
  have hbF : b ∈ J.filter (Bare G l) := mem_filter.mpr ⟨hPair hb,flipBare hbl⟩
  have hSub : ({v,a,b} : Finset (Fin 67)) ⊆ J.filter (Bare G l) :=
    insert_subset hvF (insert_subset haF (singleton_subset_iff.mpr hbF))
  have hDiff := f.pair_disjoint hm hn hmn
  have hVA : v ≠ a := fun e => Finset.disjoint_left.mp hDiff hv (e.symm ▸ ha)
  have hVB : v ≠ b := fun e => Finset.disjoint_left.mp hDiff hv (e.symm ▸ hb)
  have hVab : v ∉ ({a,b} : Finset (Fin 67)) := by simp [hVA,hVB]
  have hAb : a ∉ ({b} : Finset (Fin 67)) := fun h => hAB (mem_singleton.mp h)
  have hCard := card_le_card hSub
  rw [card_insert_of_notMem hVab,card_insert_of_notMem hAb,card_singleton] at hCard
  change 3 ≤ bareContacts G J l at hCard
  have hlw : l ≠ w := fun h => (mem_sdiff.mp hl).2 (h.symm ▸ (filter_subset _ _) (f.leaf_subset hwS))
  have hUpper := hOff hyb l hlw
  omega

theorem other_group_low_injective (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h9 : (eightTenHighs G H).card = 9) {m n v l : Fin 67}
    (hm : m ∈ f.middles) (hn : n ∈ f.middles) (hmn : m ≠ n) (hv : v ∈ f.pair m) (hl : l ∈ bareRow G v \ H) :
    ∀ a ∈ insert n (f.pair n), ∀ b ∈ insert n (f.pair n), Bare G a l → Bare G b l → a = b := by
  intro a ha b hb hal hbl
  rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
  · rfl
  · exact (hal.2 ⟨b,((f.mem_pair.mp hb).2).1.symm,hbl.1⟩).elim
  · exact (hbl.2 ⟨a,((f.mem_pair.mp ha).2).1.symm,hal.1⟩).elim
  · exact f.other_pair_low_capacity ctx hH hAlpha h9 hm hn hmn hv hl a ha b hb hal hbl

#print axioms other_group_low_injective
end Erdos151.Order67.EightTenNineFrame
