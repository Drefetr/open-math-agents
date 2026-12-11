import Order67ThirteenHighTwelveEightTenNineSplit

/-! The three shared exterior highs have type `(10,7)` and one common exterior neighbor. -/
namespace Erdos151.Order67.EightTenNineFrame

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (f : EightTenNineFrame G H)

noncomputable def assigned : Finset (Fin 67) := by
  classical
  exact f.middles.biUnion f.exterior

theorem assigned_subset : f.assigned ⊆ H \ eightTenHighs G H := by
  classical
  intro y hy
  obtain ⟨m,_,hm⟩ := mem_biUnion.mp hy
  exact (f.mem_exterior.mp hm).1

theorem assigned_card (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h9 : (eightTenHighs G H).card = 9) : f.assigned.card = 3 := by
  classical
  have hDisj : (f.middles : Set (Fin 67)).PairwiseDisjoint f.exterior :=
    fun _ hm _ hn hne => f.exterior_disjoint ctx hH hAlpha hm hn hne
  have hM : f.middles.card = 3 := by
    change (eightTenHighs G H \ f.leaves).card = _
    rw [card_sdiff_of_subset f.leaf_subset,h9,f.leaf_card]
  unfold assigned
  rw [card_biUnion hDisj,sum_congr rfl (fun m hm => f.exterior_single ctx hH hAlpha h9 hm),sum_const,smul_eq_mul,mul_one,hM]

open Classical in
theorem exterior_inside_pair (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h9 : (eightTenHighs G H).card = 9) {m y : Fin 67} (hm : m ∈ f.middles) (hy : y ∈ f.exterior m) :
    (eightTenHighs G H).filter (Bare G y) = f.pair m := by
  ext x
  constructor
  · intro hx
    obtain ⟨hx,hyx⟩ := mem_filter.mp hx
    have hyH := (f.mem_exterior.mp hy).1
    have hxS : x ∈ f.leaves := by
      by_contra hn
      exact f.middle_no_exterior (mem_sdiff.mpr ⟨hx,hn⟩) hyH (flipBare hyx)
    obtain ⟨n,hn,hxn⟩ := f.leaf_middle hxS
    have hPair : x ∈ f.pair n := f.mem_pair.mpr ⟨hxS,flipBare hxn⟩
    have hyn : y ∈ f.exterior n := f.mem_exterior.mpr ⟨hyH,x,hPair,flipBare hyx⟩
    have hnm : n = m := by
      by_contra hne
      exact Finset.disjoint_left.mp (f.exterior_disjoint ctx hH hAlpha hn hm hne) hyn hy
    exact hnm ▸ hPair
  · intro hx
    exact mem_filter.mpr ⟨f.leaf_subset (f.mem_pair.mp hx).1,
      flipBare (f.single_exterior_sees_pair hy (f.exterior_single ctx hH hAlpha h9 hm) hx)⟩

theorem exterior_grade_and_edge (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h9 : (eightTenHighs G H).card = 9) {m y : Fin 67} (hm : m ∈ f.middles) (hy : y ∈ f.exterior m) :
    bareDegree G y = 10 ∧ spokes G H y = 7 ∧
    ∀ z ∈ (H \ eightTenHighs G H) \ f.assigned, Bare G y z := by
  classical
  let P := eightTenHighs G H
  let R := (H \ P) \ f.assigned
  let W := (f.assigned.erase y).filter (Bare G y)
  have hP : P ⊆ H := filter_subset _ _
  have hOut : (H \ P).card = 4 := by rw [card_sdiff_of_subset hP,hH,h9]
  have hR : R.card = 1 := by
    change ((H \ P) \ f.assigned).card = _
    rw [card_sdiff_of_subset f.assigned_subset,hOut,f.assigned_card ctx hH hAlpha h9]
  obtain ⟨z,hz⟩ := card_eq_one.mp hR
  obtain ⟨hyH,v,hv,hvy⟩ := f.mem_exterior.mp hy
  have hvv := f.mem_pair.mp hv
  obtain ⟨J,_,_,_,hRow,hHigh,_,_,hy10,hLabel,_,_,_,hMass⟩ := rank_twelve_eight_ten_nine_leaf_terminal ctx hH hAlpha
    f.supply f.leaf_subset f.leaf_card f.middle_row f.pair_row hvv.1 hm (flipBare hvv.2) hyH hvy
  have hyJ : y ∈ J := (mem_inter.mp (show y ∈ J ∩ H by rw [hHigh]; exact mem_insert_self _ _)).1
  have hvW : v ∉ W := fun h => (mem_sdiff.mp (f.assigned_subset (mem_of_mem_erase (mem_filter.mp h).1))).2
    (f.leaf_subset hvv.1)
  have hWLower (w : Fin 67) (hw : w ∈ W) : 1 ≤ bareContacts G J w - 2 := by
    obtain ⟨hwAssigned,hyw⟩ := mem_filter.mp hw
    obtain ⟨n,hn,hwn⟩ := mem_biUnion.mp (mem_of_mem_erase hwAssigned : w ∈ f.assigned)
    have hSingle := f.exterior_single ctx hH hAlpha h9 hn
    have hmn : m ≠ n := by
      intro he
      subst n
      obtain ⟨k,hk⟩ := card_eq_one.mp hSingle
      rw [hk,mem_singleton] at hy hwn
      exact (ne_of_mem_erase hwAssigned) (hwn.trans hy.symm)
    have hl := f.single_other_exterior_crossings hm hn hmn hyH hwn hSingle hyJ hyw hRow
    omega
  have hSum := sum_le_sum (s := W) (f := fun _ => (1 : ℕ)) hWLower
  rw [sum_const,smul_eq_mul,mul_one] at hSum
  have hW := hSum.trans (hMass W hvW)
  have hRowP := f.exterior_inside_pair ctx hH hAlpha h9 hm hy
  have hClassify (x : Fin 67) (hx : x ∈ H.filter (Bare G y)) : x ∈ f.pair m ∨ x = z ∨ x ∈ W := by
    obtain ⟨hxH,hyx⟩ := mem_filter.mp hx
    by_cases hxP : x ∈ P
    · exact Or.inl (hRowP ▸ mem_filter.mpr ⟨hxP,hyx⟩)
    by_cases hxA : x ∈ f.assigned
    · exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨hyx.1.ne.symm,hxA⟩,hyx⟩))
    · have hxR : x ∈ R := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxH,hxP⟩,hxA⟩
      rw [hz,mem_singleton] at hxR
      exact Or.inr (Or.inl hxR)
  have hSub : H.filter (Bare G y) ⊆ f.pair m ∪ insert z W := fun x hx => by
    rw [mem_union,mem_insert]
    exact hClassify x hx
  have hBare := (card_le_card hSub).trans (card_union_le (f.pair m) (insert z W))
  obtain ⟨hAdd,hContacts⟩ := bare_row_cut (G := G) (H := H) y
  rw [hContacts] at hAdd
  change bareContacts G H y ≤ _ at hBare
  rw [f.pair_card hm] at hBare
  have hInsert := card_insert_le z W
  have hyb : bareDegree G y = 10 := by rcases hLabel with h | h <;> omega
  have hy7 : spokes G H y = 7 := by rcases hLabel with h | h <;> omega
  refine ⟨hyb,hy7,?_⟩
  intro w hw
  change w ∈ R at hw
  rw [hz,mem_singleton] at hw
  subst w
  have hW0 : W = ∅ := card_eq_zero.mp (by omega)
  by_contra hn
  have hSub' : H.filter (Bare G y) ⊆ f.pair m := fun x hx => by
    rcases hClassify x hx with h | rfl | h
    · exact h
    · exact (hn (mem_filter.mp hx).2).elim
    · simp [hW0] at h
  have hContr := card_le_card hSub'
  rw [f.pair_card hm] at hContr
  change bareContacts G H y ≤ 2 at hContr
  omega

#print axioms exterior_grade_and_edge
end Erdos151.Order67.EightTenNineFrame
