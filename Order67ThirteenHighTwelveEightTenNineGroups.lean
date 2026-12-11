import Order67ThirteenHighTwelveEightTenNineFrame

/-! Each exterior high that meets leaves belongs to one of the three groups. -/
namespace Erdos151.Order67.EightTenNineFrame

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (f : EightTenNineFrame G H)

noncomputable def exterior (m : Fin 67) : Finset (Fin 67) := by
  classical
  exact (H \ eightTenHighs G H).filter fun y => ∃ x ∈ f.pair m, Bare G x y

theorem mem_exterior {m y : Fin 67} :
    y ∈ f.exterior m ↔ y ∈ H \ eightTenHighs G H ∧ ∃ x ∈ f.pair m, Bare G x y := by
  classical
  unfold exterior
  exact mem_filter

open Classical in
theorem selected_other_pair {J : Finset (Fin 67)} {m n : Fin 67}
    (hm : m ∈ f.middles) (hn : n ∈ f.middles) (hmn : m ≠ n)
    (hRow : J ∩ eightTenHighs G H = insert m (f.leaves \ f.leaves.filter (Bare G m))) : f.pair n ⊆ J := by
  classical
  intro x hx
  have hMiss : x ∉ f.pair m := fun h => Finset.disjoint_left.mp (f.pair_disjoint hm hn hmn) h hx
  have hLeaf := (f.mem_pair.mp hx).1
  have hNo : ¬ Bare G m x := fun h => hMiss (f.mem_pair.mpr ⟨hLeaf,h⟩)
  have hIn : x ∈ insert m (f.leaves \ f.leaves.filter (Bare G m)) :=
    mem_insert_of_mem (mem_sdiff.mpr ⟨hLeaf,fun h => hNo (mem_filter.mp h).2⟩)
  rw [← hRow] at hIn
  exact (mem_inter.mp hIn).1

theorem exterior_disjoint (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    {m n : Fin 67} (hm : m ∈ f.middles) (hn : n ∈ f.middles) (hmn : m ≠ n) :
    Disjoint (f.exterior m) (f.exterior n) := by
  classical
  apply Finset.disjoint_left.mpr
  intro y hmy hny
  obtain ⟨hy,v,hv,hvy⟩ := f.mem_exterior.mp hmy
  obtain ⟨_,w,hw,hwy⟩ := f.mem_exterior.mp hny
  have hv' := f.mem_pair.mp hv
  obtain ⟨J,hJ,_,_,hRow,hHigh,_,_,_,_,_,_,_⟩ := rank_twelve_eight_ten_nine_leaf_terminal ctx hH hAlpha
    f.supply f.leaf_subset f.leaf_card f.middle_row f.pair_row hv'.1 hm (flipBare hv'.2) hy hvy
  have hwJ := f.selected_other_pair hm hn hmn hRow hw
  have hyIn : y ∈ J ∩ H := by rw [hHigh]; exact mem_insert_self _ _
  exact hJ hwJ (mem_inter.mp hyIn).1 hwy.1.ne hwy.1

theorem exterior_nonempty {m : Fin 67} (hm : m ∈ f.middles) : (f.exterior m).Nonempty := by
  classical
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (f.pair m).card by rw [f.pair_card hm]; decide)
  obtain ⟨y,hy,hvy⟩ := f.leaf_exterior (f.mem_pair.mp hv).1
  exact ⟨y,f.mem_exterior.mpr ⟨hy,v,hv,hvy⟩⟩

theorem exterior_neighbor_unique {x y z : Fin 67} (hx : x ∈ f.leaves)
    (hy : y ∈ H \ eightTenHighs G H) (hz : z ∈ H \ eightTenHighs G H)
    (hxy : Bare G x y) (hxz : Bare G x z) : y = z := by
  classical
  have h := f.exterior_row x hx
  change ((H \ eightTenHighs G H).filter (Bare G x)).card = 1 at h
  obtain ⟨u,hu⟩ := card_eq_one.mp h
  have hy' : y ∈ (H \ eightTenHighs G H).filter (Bare G x) := mem_filter.mpr ⟨hy,hxy⟩
  have hz' : z ∈ (H \ eightTenHighs G H).filter (Bare G x) := mem_filter.mpr ⟨hz,hxz⟩
  rw [hu,mem_singleton] at hy' hz'
  exact hy'.trans hz'.symm

theorem single_exterior_sees_pair {m y : Fin 67} (hy : y ∈ f.exterior m)
    (hSingle : (f.exterior m).card = 1) {x : Fin 67} (hx : x ∈ f.pair m) : Bare G x y := by
  classical
  obtain ⟨z,hz,hxz⟩ := f.leaf_exterior (f.mem_pair.mp hx).1
  have hz' := f.mem_exterior.mpr ⟨hz,x,hx,hxz⟩
  obtain ⟨w,hw⟩ := card_eq_one.mp hSingle
  rw [hw,mem_singleton] at hy hz'
  exact (hz'.trans hy.symm) ▸ hxz

theorem split_other_single (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 12) (h9 : (eightTenHighs G H).card = 9)
    {m n : Fin 67} (hm : m ∈ f.middles) (hn : n ∈ f.middles) (hmn : m ≠ n)
    (hSplit : 2 ≤ (f.exterior m).card) : (f.exterior n).card = 1 := by
  classical
  let P := eightTenHighs G H
  have hM : f.middles.card = 3 := by
    change (P \ f.leaves).card = _
    rw [card_sdiff_of_subset f.leaf_subset,h9,f.leaf_card]
  have hOut : (H \ P).card = 4 := by
    have hPH : P ⊆ H := filter_subset _ _
    change P.card = 9 at h9
    rw [card_sdiff_of_subset hPH,hH,h9]
  have hDisj : (f.middles : Set (Fin 67)).PairwiseDisjoint f.exterior := by
    intro v hv w hw hne
    exact f.exterior_disjoint ctx hH hAlpha hv hw hne
  have hSub : f.middles.biUnion f.exterior ⊆ H \ P := fun y hy => by
    obtain ⟨x,_,hxy⟩ := mem_biUnion.mp hy
    exact (f.mem_exterior.mp hxy).1
  have hBudget := card_le_card hSub
  change _ ≤ (H \ P).card at hBudget
  rw [card_biUnion hDisj,hOut] at hBudget
  let R := (f.middles.erase m).erase n
  have hnR : n ∈ f.middles.erase m := mem_erase.mpr ⟨hmn.symm,hn⟩
  have hR : R.card = 1 := by
    change ((f.middles.erase m).erase n).card = _
    rw [card_erase_of_mem hnR,card_erase_of_mem hm,hM]
  have hRest := sum_le_sum (s := R) (f := fun _ => (1 : ℕ)) (g := fun x => (f.exterior x).card)
    (fun x hx => card_pos.mpr (f.exterior_nonempty (mem_of_mem_erase (mem_of_mem_erase hx))))
  rw [sum_const,smul_eq_mul,hR] at hRest
  have h1 := sum_erase_add f.middles (fun x => (f.exterior x).card) hm
  have h2 := sum_erase_add (f.middles.erase m) (fun x => (f.exterior x).card) hnR
  have hN := card_pos.mpr (f.exterior_nonempty hn)
  change ∑ x ∈ R, (f.exterior x).card + (f.exterior n).card = _ at h2
  omega

#print axioms exterior_disjoint
#print axioms split_other_single
end Erdos151.Order67.EightTenNineFrame
