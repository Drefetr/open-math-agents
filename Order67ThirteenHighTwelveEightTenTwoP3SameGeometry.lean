import Order67ThirteenHighTwelveEightTenTwoP3PairMates

/-! When the isolates share a pair, the two paths use disjoint exterior sets outside that pair. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (f : EightTenTwoP3Frame G H)

theorem disjoint_path_sets {i j : Fin 2} (hij : i ≠ j) : Disjoint (f.pathSet i) (f.pathSet j) := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact f.distinct_paths
  · exact f.distinct_paths.symm
  · exact (hij rfl).elim

open Classical in
noncomputable def pathMates (i : Fin 2) : Finset (Fin 67) :=
  (H \ eightTenHighs G H).filter (fun y => ∃ x ∈ f.leaves i, Bare G x y)

theorem path_mates_nonempty (i : Fin 2) : (f.pathMates i).Nonempty := by
  classical
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (exteriorRow (G := G) (H := H) (f.path i 0)).card by
    rw [f.leaf_exterior_card i (a := 0) (by decide)]; decide)
  have hx := f.leaves_lookup i 0 (by decide)
  exact ⟨y,mem_filter.mpr ⟨(mem_filter.mp hy).1,f.path i 0,hx,(mem_filter.mp hy).2⟩⟩

theorem path_mates_disjoint (t : EightTenTerminalFamily G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) {i j : Fin 2} (hij : i ≠ j) :
    Disjoint (f.pathMates i) (f.pathMates j) := by
  classical
  apply Finset.disjoint_left.mpr
  intro y hiy hjy
  obtain ⟨hy,x,hx,hxy⟩ := mem_filter.mp hiy
  obtain ⟨_,z,hz,hzy⟩ := mem_filter.mp hjy
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hz
  have ha1 : a ≠ 1 := fun h => (by decide : (1 : Fin 3) ∉ ({0,2} : Finset (Fin 3))) (h ▸ ha)
  have hb1 : b ≠ 1 := fun h => (by decide : (1 : Fin 3) ∉ ({0,2} : Finset (Fin 3))) (h ▸ hb)
  have haP := f.path_vertex_family i a
  have hbP := f.path_vertex_family j b
  have haL : f.path i a ∈ f.allLeaves := by
    fin_cases i
    · exact mem_union_left _ (f.leaves_lookup 0 a ha1)
    · exact mem_union_right _ (f.leaves_lookup 1 a ha1)
  have hbL : f.path j b ∈ f.allLeaves := by
    fin_cases j
    · exact mem_union_left _ (f.leaves_lookup 0 b hb1)
    · exact mem_union_right _ (f.leaves_lookup 1 b hb1)
  let A : eightTenHighs G H := ⟨f.path i a,haP⟩
  let B : eightTenHighs G H := ⟨f.path j b,hbP⟩
  have hAB : A ≠ B := by
    intro he
    have h := congrArg Subtype.val he
    change f.path i a = f.path j b at h
    have hA : f.path i a ∈ f.pathSet i := mem_map.mpr ⟨a,mem_univ _,rfl⟩
    exact Finset.disjoint_left.mp (f.disjoint_path_sets hij) hA (mem_map.mpr ⟨b,mem_univ _,h.symm⟩)
  rcases f.two_leaves_one_regular t ctx hH hAlpha h8 haL hbL hAB with hReg | hReg
  · obtain ⟨hyJ,_,hOther,_,_,_,_⟩ := f.regular_support t ctx hH hAlpha h8 i a ha1 hReg hy hxy
    have hbJ : f.path j b ∈ t.anchors A := (mem_inter.mp ((hOther j hij.symm).symm ▸ f.leaves_lookup j b hb1)).1
    exact t.indep A hbJ hyJ hzy.1.ne hzy.1
  · obtain ⟨hyJ,_,hOther,_,_,_,_⟩ := f.regular_support t ctx hH hAlpha h8 j b hb1 hReg hy hzy
    have haJ : f.path i a ∈ t.anchors B := (mem_inter.mp ((hOther i hij).symm ▸ f.leaves_lookup i a ha1)).1
    exact t.indep B haJ hyJ hxy.1.ne hxy.1

theorem IsolateProbe.same_pair_avoids_path_mates {f : EightTenTwoP3Frame G H} {v : Fin 67} (K : IsolateProbe f v)
    (i : Fin 2) (hi : K.anchors ∩ f.pathSet i = f.leaves i) :
    Disjoint (exteriorRow (G := G) (H := H) v) (f.pathMates i) := by
  classical
  apply Finset.disjoint_left.mpr
  intro y hy hm
  obtain ⟨_,x,hx,hxy⟩ := mem_filter.mp hm
  have hxJ := (mem_inter.mp (hi.symm ▸ hx)).1
  have hyJ := (mem_inter.mp (mem_sdiff.mp (K.row.symm ▸ hy)).1).1
  exact K.indep hxJ hyJ hxy.1.ne hxy.1

#print axioms path_mates_disjoint

theorem path_mate_family_in_leaves (t : EightTenTerminalFamily G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) {u v y : Fin 67} (hA : f.isolateSet = {u,v})
    (hEq : exteriorRow (G := G) (H := H) u = exteriorRow (G := G) (H := H) v)
    {i : Fin 2} (hy : y ∈ f.pathMates i) (hyNo : y ∉ exteriorRow (G := G) (H := H) u) :
    ∀ x ∈ eightTenHighs G H, Bare G x y → x ∈ f.leaves i := by
  classical
  have hyH := (mem_filter.mp hy).1
  intro x hx hxy
  have hPath (j : Fin 2) (hxj : x ∈ f.pathSet j) : x ∈ f.leaves i := by
    obtain ⟨a,_,rfl⟩ := mem_map.mp hxj
    have hj1 : a ≠ 1 := by
      intro h
      subst a
      exact f.middle_has_no_exterior j hyH hxy
    have hLeaf := f.leaves_lookup j a hj1
    have hSame : i = j := by
      by_contra hn
      exact Finset.disjoint_left.mp (f.path_mates_disjoint t ctx hH hAlpha h8 hn) hy
        (mem_filter.mpr ⟨hyH,f.path j a,hLeaf,hxy⟩)
    exact hSame.symm ▸ hLeaf
  by_cases h : x ∈ f.pathSet 0 ∪ f.pathSet 1
  · exact (mem_union.mp h).elim (hPath 0) (hPath 1)
  · have hxI : x ∈ f.isolateSet := mem_sdiff.mpr ⟨hx,h⟩
    rw [hA,mem_insert,mem_singleton] at hxI
    have hyR : y ∈ exteriorRow (G := G) (H := H) x := mem_filter.mpr ⟨hyH,hxy⟩
    rcases hxI with rfl | rfl
    · exact (hyNo hyR).elim
    · exact (hyNo (hEq.symm ▸ hyR)).elim

theorem exterior_neighbor_unique (i : Fin 2) {x y z : Fin 67} (hx : x ∈ f.leaves i)
    (hy : y ∈ exteriorRow (G := G) (H := H) x) (hz : z ∈ exteriorRow (G := G) (H := H) x) : y = z := by
  classical
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  have ha1 : a ≠ 1 := fun h => (by decide : (1 : Fin 3) ∉ ({0,2} : Finset (Fin 3))) (h ▸ ha)
  obtain ⟨w,hw⟩ := card_eq_one.mp (f.leaf_exterior_card i ha1)
  rw [hw,mem_singleton] at hy hz
  exact hy.trans hz.symm

theorem split_path_mate_unique_leaf (t : EightTenTerminalFamily G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) {u v y x : Fin 67} (hA : f.isolateSet = {u,v})
    (hEq : exteriorRow (G := G) (H := H) u = exteriorRow (G := G) (H := H) v)
    {i : Fin 2} (hy : y ∈ f.pathMates i) (hyNo : y ∉ exteriorRow (G := G) (H := H) u)
    (hx : x ∈ f.leaves i) (hxy : Bare G x y) (hSplit : 2 ≤ (f.pathMates i).card) :
    ∀ w ∈ eightTenHighs G H, Bare G w y → w = x := by
  classical
  have hPos : 0 < ((f.pathMates i).erase y).card := by rw [card_erase_of_mem hy]; omega
  obtain ⟨z,hz⟩ := card_pos.mp hPos
  obtain ⟨hzH,q,hq,hqz⟩ := mem_filter.mp (mem_of_mem_erase hz)
  have hyH := (mem_filter.mp hy).1
  have hqNe : q ≠ x := by
    intro h
    subst q
    have h := f.exterior_neighbor_unique i hx (mem_filter.mpr ⟨hyH,hxy⟩) (mem_filter.mpr ⟨hzH,hqz⟩)
    exact (ne_of_mem_erase hz) h.symm
  have hPair : f.leaves i = {q,x} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hq (singleton_subset_iff.mpr hx))
    have hN : q ∉ ({x} : Finset (Fin 67)) := fun h => hqNe (mem_singleton.mp h)
    rw [card_insert_of_notMem hN,card_singleton,f.leaves_card]
  intro w hw hwy
  have hwLeaf := f.path_mate_family_in_leaves t ctx hH hAlpha h8 hA hEq hy hyNo w hw hwy
  rw [hPair,mem_insert,mem_singleton] at hwLeaf
  rcases hwLeaf with rfl | h
  · have h := f.exterior_neighbor_unique i hq (mem_filter.mpr ⟨hyH,hwy⟩) (mem_filter.mpr ⟨hzH,hqz⟩)
    exact ((ne_of_mem_erase hz) h.symm).elim
  · exact h

#print axioms split_path_mate_unique_leaf
end Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame
