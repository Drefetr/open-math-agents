import Order67ThirteenHighTwelveEightTenNineExterior

/-! The rank-twelve leaf and middle sets with their unique neighbors. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open TwelveHighUpper (eightTenHighs exclusiveLows)
open RankTwelveCrossing (flipBare)
open ThirteenHighThirteen (bareContacts_union_disjoint)

structure EightTenNineFrame (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) where
  leaves : Finset (Fin 67)
  leaf_subset : leaves ⊆ eightTenHighs G H
  leaf_card : leaves.card = 6
  indep : G.IsIndepSet leaves
  middle_row : ∀ x ∈ leaves, bareContacts G (eightTenHighs G H \ leaves) x = 1
  exterior_row : ∀ x ∈ leaves, bareContacts G (H \ eightTenHighs G H) x = 1
  pair_row : ∀ m ∈ eightTenHighs G H \ leaves, bareContacts G leaves m = 2
  supply : 42 ≤ ((eightTenHighs G H).biUnion (exclusiveLows G H)).card

namespace EightTenNineFrame

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (f : EightTenNineFrame G H)

noncomputable abbrev middles : Finset (Fin 67) := eightTenHighs G H \ f.leaves

noncomputable def pair (m : Fin 67) : Finset (Fin 67) := by
  classical
  exact f.leaves.filter (Bare G m)

theorem mem_pair {m x : Fin 67} : x ∈ f.pair m ↔ x ∈ f.leaves ∧ Bare G m x := by
  classical
  unfold pair
  exact mem_filter

theorem pair_card {m : Fin 67} (hm : m ∈ f.middles) : (f.pair m).card = 2 := by
  classical
  exact f.pair_row m hm

theorem leaf_middle {x : Fin 67} (hx : x ∈ f.leaves) : ∃ m ∈ f.middles, Bare G x m := by
  classical
  have h := f.middle_row x hx
  change (f.middles.filter (Bare G x)).card = 1 at h
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < _ by rw [h]; decide)
  exact ⟨m,(mem_filter.mp hm).1,(mem_filter.mp hm).2⟩

theorem leaf_exterior {x : Fin 67} (hx : x ∈ f.leaves) : ∃ y ∈ H \ eightTenHighs G H, Bare G x y := by
  classical
  have h := f.exterior_row x hx
  change ((H \ eightTenHighs G H).filter (Bare G x)).card = 1 at h
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < _ by rw [h]; decide)
  exact ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2⟩

theorem pair_disjoint {m n : Fin 67} (hm : m ∈ f.middles) (hn : n ∈ f.middles) (hmn : m ≠ n) :
    Disjoint (f.pair m) (f.pair n) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hxm hxn
  have hx := (f.mem_pair.mp hxm).1
  have hs : ({m,n} : Finset (Fin 67)) ⊆ f.middles.filter (Bare G x) := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_filter]
    exact ⟨⟨hm,flipBare (f.mem_pair.mp hxm).2⟩,⟨hn,flipBare (f.mem_pair.mp hxn).2⟩⟩
  have h := card_le_card hs
  rw [card_insert_of_notMem (by simpa using hmn),card_singleton,show (f.middles.filter (Bare G x)).card = 1 from f.middle_row x hx] at h
  omega

theorem middle_no_exterior {m y : Fin 67} (hm : m ∈ f.middles) (hy : y ∈ H \ eightTenHighs G H) :
    ¬ Bare G m y := by
  classical
  have hmP := (mem_sdiff.mp hm).1
  obtain ⟨_,hm8,hm10⟩ := mem_filter.mp hmP
  have h2 : bareContacts G H m = 2 := by
    obtain ⟨h1,h2⟩ := bare_row_cut (G := G) (H := H) m
    omega
  intro hmy
  have hs : insert y (f.pair m) ⊆ H.filter (Bare G m) := by
    apply insert_subset (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,hmy⟩)
    intro x hx
    obtain ⟨hx,hb⟩ := f.mem_pair.mp hx
    exact mem_filter.mpr ⟨(filter_subset _ _) (f.leaf_subset hx),hb⟩
  have hyn : y ∉ f.pair m := fun h => (mem_sdiff.mp hy).2 (f.leaf_subset (f.mem_pair.mp h).1)
  have h := card_le_card hs
  rw [card_insert_of_notMem hyn,f.pair_card hm,show (H.filter (Bare G m)).card = 2 from h2] at h
  omega

theorem exists_frame (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h9 : (eightTenHighs G H).card = 9) : Nonempty (EightTenNineFrame G H) := by
  obtain ⟨hSupply,S,hSub,hInd,hCard,hRow,hPair⟩ := rank_twelve_eight_ten_nine_paths ctx hH hAlpha h9
  exact ⟨⟨S,hSub,hCard,hInd,fun x hx => (hRow x hx).1,fun x hx => (hRow x hx).2,hPair,hSupply⟩⟩

end EightTenNineFrame

#print axioms EightTenNineFrame.exists_frame
end Erdos151.Order67
