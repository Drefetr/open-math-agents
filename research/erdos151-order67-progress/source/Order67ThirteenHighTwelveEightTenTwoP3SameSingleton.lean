import Order67ThirteenHighTwelveEightTenTwoP3SameGeometry

/-! A shared isolate pair forces each path to use just one exterior vertex. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {f : EightTenTwoP3Frame G H}

theorem same_pair_path_mates_singleton (t : EightTenTerminalFamily G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) {u v : Fin 67}
    (hu : u ∈ f.isolateSet) (hv : v ∈ f.isolateSet) (huv : u ≠ v) (hA : f.isolateSet = {u,v})
    (hEq : exteriorRow (G := G) (H := H) u = exteriorRow (G := G) (H := H) v)
    (K : IsolateProbe f u) (i : Fin 2) : (f.pathMates i).card = 1 := by
  classical
  let P := eightTenHighs G H
  let Q := exteriorRow (G := G) (H := H) u
  have hKRow : (K.anchors ∩ H) \ P = Q := K.row
  have hPos := card_pos.mpr (f.path_mates_nonempty i)
  by_contra hn
  have hSplit : 2 ≤ (f.pathMates i).card := by omega
  have hSide := (f.isolate_family_support ctx hH hAlpha hu hv huv hA K.indep K.omits K.four K.row K.columns).1 hEq
  have hAvoid := K.same_pair_avoids_path_mates i (hSide.2 i)
  obtain ⟨a,ha,hReg⟩ := f.regular_leaf_exists t ctx hH hAlpha h8 i
  let x := f.path i a
  have hxL : x ∈ f.leaves i := f.leaves_lookup i a ha
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (exteriorRow (G := G) (H := H) x).card by
    rw [f.leaf_exterior_card i ha]; decide)
  obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
  have hyM : y ∈ f.pathMates i := mem_filter.mpr ⟨hyH,x,hxL,hxy⟩
  have hyQ : y ∉ Q := fun h => Finset.disjoint_left.mp hAvoid h hyM
  have hyK : y ∉ K.anchors := fun h => hyQ (hKRow ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨h,(mem_sdiff.mp hyH).1⟩,(mem_sdiff.mp hyH).2⟩)
  have hY := f.split_path_mate_unique_leaf t ctx hH hAlpha h8 hA hEq hyM hyQ hxL hxy hSplit
  have hxK := (mem_inter.mp ((hSide.2 i).symm ▸ hxL)).1
  have hxH := (filter_subset _ _) (f.path_vertex_family i a)
  let S := (K.anchors ∩ H).filter (Bare G y)
  have hS2 : S.card = 2 := K.columns y (mem_sdiff.mpr ⟨(mem_sdiff.mp hyH).1,hyK⟩)
  have hxS : x ∈ S := mem_filter.mpr ⟨mem_inter.mpr ⟨hxK,hxH⟩,flipBare hxy⟩
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (S.erase x).card by rw [card_erase_of_mem hxS,hS2]; decide)
  obtain ⟨hqS,hyq⟩ := mem_filter.mp (mem_of_mem_erase hq)
  have hqNo : q ∉ P := fun h => (ne_of_mem_erase hq) (hY q h (flipBare hyq))
  have hqQ : q ∈ Q := hKRow ▸ mem_sdiff.mpr ⟨hqS,hqNo⟩
  have hqu := (mem_filter.mp hqQ).2
  have hqV : q ∈ exteriorRow (G := G) (H := H) v := by rw [← hEq]; exact hqQ
  have hqv := (mem_filter.mp hqV).2
  let J := t.anchors ⟨f.path i a,f.path_vertex_family i a⟩
  obtain ⟨hyJ,hI,_,_,_,_,hOff⟩ := f.regular_support t ctx hH hAlpha h8 i a ha hReg hyH hxy
  have huJ : u ∈ J := (mem_inter.mp (hI.symm ▸ hu)).1
  have hvJ : v ∈ J := (mem_inter.mp (hI.symm ▸ hv)).1
  have huy : u ≠ y := fun h => (mem_sdiff.mp hyH).2 (h ▸ (mem_sdiff.mp hu).1)
  have hvy : v ≠ y := fun h => (mem_sdiff.mp hyH).2 (h ▸ (mem_sdiff.mp hv).1)
  have hSub : ({u,v,y} : Finset (Fin 67)) ⊆ J.filter (Bare G q) :=
    insert_subset (mem_filter.mpr ⟨huJ,flipBare hqu⟩) (insert_subset (mem_filter.mpr ⟨hvJ,flipBare hqv⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hyJ,flipBare hyq⟩)))
  have hUN : u ∉ ({v,y} : Finset (Fin 67)) := by simp [huv,huy]
  have hVN : v ∉ ({y} : Finset (Fin 67)) := by simp [hvy]
  have hLower := card_le_card hSub
  rw [card_insert_of_notMem hUN,card_insert_of_notMem hVN,card_singleton] at hLower
  change 3 ≤ bareContacts G J q at hLower
  have hqN : q ≠ x := fun h => hqNo (h.symm ▸ f.path_vertex_family i a)
  exact (Nat.not_succ_le_self 2) (hLower.trans (hOff q hqN))

#print axioms same_pair_path_mates_singleton

theorem path_single_mate_sees_leaves {i : Fin 2} {y : Fin 67} (hi : f.pathMates i = {y}) :
    ∀ x ∈ f.leaves i, Bare G x y := by
  classical
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  have ha1 : a ≠ 1 := fun h => (by decide : (1 : Fin 3) ∉ ({0,2} : Finset (Fin 3))) (h ▸ ha)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (exteriorRow (G := G) (H := H) (f.path i a)).card by
    rw [f.leaf_exterior_card i ha1]; decide)
  obtain ⟨hzH,haz⟩ := mem_filter.mp hz
  have hzI : z ∈ f.pathMates i := mem_filter.mpr ⟨hzH,f.path i a,f.leaves_lookup i a ha1,haz⟩
  rw [hi,mem_singleton] at hzI
  exact hzI ▸ haz

theorem no_third_contact {J T : Finset (Fin 67)} {z y : Fin 67}
    (h2 : T.card = 2) (hyJ : y ∈ J) (hyT : y ∉ T) (hT : T ⊆ J)
    (hBare : ∀ a ∈ T, Bare G a z) (hCap : bareContacts G J z ≤ 2) : ¬ Bare G y z := by
  classical
  intro hyz
  have hs : insert y T ⊆ J.filter (Bare G z) := insert_subset (mem_filter.mpr ⟨hyJ,flipBare hyz⟩)
    (fun a ha => mem_filter.mpr ⟨hT ha,flipBare (hBare a ha)⟩)
  have h := card_le_card hs
  rw [card_insert_of_notMem hyT,h2] at h
  change 3 ≤ bareContacts G J z at h
  omega

end Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame
