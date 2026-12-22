import Order67ThirteenHighTwelveSevenSpokeP3TwinClasses
import Order67ThirteenHighTwelveEightTenSixP3Neighbors

/-! Each double class has a probe selecting the opposite class and both path ends. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

namespace SevenTenP3Frame

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ}

theorem path_family (F : SevenTenP3Frame G H k) (i : Fin 3) : F.path i ∈ eightTenHighs G H :=
  F.path_subset (mem_map.mpr ⟨i,mem_univ _,rfl⟩)

theorem isolate_zero (F : SevenTenP3Frame G H k) {u : Fin 67} (hu : u ∈ univ.map F.isolates) :
    bareContacts G (eightTenHighs G H) u = 0 := by
  obtain ⟨i,_,rfl⟩ := mem_map.mp hu
  exact F.isolates_zero i

def pathFrame (F : SevenTenP3Frame G H k) : SixHubPathFrame G H 3 :=
  ⟨F.path,F.path_subset,F.path_adjacency,fun _ hx =>
    F.isolate_zero ((mem_union.mp (F.exhaustive ▸ (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2)⟩

structure TwinProbe (F : SevenTenP3Frame G H k) (u : Fin 67) extends SixIsolateProbe G H u where
  left_selected : F.path 0 ∈ anchors
  right_selected : F.path 2 ∈ anchors
  opposite_selected : ∀ x ∈ univ.map F.isolates, isolateExterior G H x ≠ isolateExterior G H u → x ∈ anchors

open Classical in
theorem twin_probe (F : SevenTenP3Frame G H k)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    {u v : Fin 67} (hu : u ∈ univ.map F.isolates) (hKey : isolateExterior G H u ≠ isolateExterior G H v)
    (hvC : (sevenTenP3IsolateClass F v).card = 2)
    (hCover : univ.map F.isolates = sevenTenP3IsolateClass F u ∪ sevenTenP3IsolateClass F v) :
    Nonempty (TwinProbe F u) := by
  let P := eightTenHighs G H
  let S := sevenTenP3IsolateClass F v
  let T := univ.map F.path
  obtain ⟨J⟩ := SixIsolateProbe.exists_probe ctx hH hAlpha (F.isolates_subset hu) (F.isolate_zero hu)
  have hIso {x : Fin 67} (hx : x ∈ univ.map F.isolates) :
      x ∈ J.anchors ↔ isolateExterior G H x ≠ isolateExterior G H u := by
    rw [J.selected_iff_pair_different (F.isolates_subset hu) (F.isolates_subset hx)
      (F.isolate_zero hu) (F.isolate_zero hx),ne_comm]
  have hSupport : J.anchors ∩ P = (J.anchors ∩ T) ∪ S := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxJ,hxP⟩ := mem_inter.mp hx
      change x ∈ eightTenHighs G H at hxP
      rcases mem_union.mp (F.exhaustive ▸ hxP) with hxT | hxI
      · exact mem_union_left _ (mem_inter.mpr ⟨hxJ,hxT⟩)
      · have hxDiff := (hIso hxI).mp hxJ
        exact mem_union_right _ ((mem_union.mp (hCover ▸ hxI)).resolve_left (fun h => hxDiff (mem_filter.mp h).2))
    · intro hx
      rcases mem_union.mp hx with hx | hx
      · exact mem_inter.mpr ⟨(mem_inter.mp hx).1,F.path_subset (mem_inter.mp hx).2⟩
      · obtain ⟨hxI,hxV⟩ := mem_filter.mp hx
        exact mem_inter.mpr ⟨(hIso hxI).mpr (fun h => hKey (h.symm.trans hxV)),F.isolates_subset hxI⟩
  have hDisj : Disjoint (J.anchors ∩ T) S := by
    apply Finset.disjoint_left.mpr
    exact fun x hx hy => Finset.disjoint_left.mp F.disjoint (mem_inter.mp hx).2 (mem_filter.mp hy).1
  have hTwo := J.family_four
  change (J.anchors ∩ P).card = 4 at hTwo
  rw [hSupport,card_union_of_disjoint hDisj,show S.card = 2 from hvC] at hTwo
  have hMiddle : F.path 1 ∉ J.anchors := by
    intro hm
    have h01 := (F.path_adjacency 0 1 (by decide)).mpr (by decide)
    have h12 := (F.path_adjacency 1 2 (by decide)).mpr (by decide)
    have hSub : J.anchors ∩ T ⊆ {F.path 1} := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp (mem_inter.mp hx).2
      have hi := (mem_inter.mp hx).1
      fin_cases i
      · exact (J.indep hi hm h01.1.ne h01.1).elim
      · exact mem_singleton_self _
      · exact (J.indep hm hi h12.1.ne h12.1).elim
    have hLe := card_le_card hSub
    rw [card_singleton] at hLe
    omega
  have hSub : J.anchors ∩ T ⊆ {F.path 0,F.path 2} := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp (mem_inter.mp hx).2
    have hi := (mem_inter.mp hx).1
    fin_cases i
    · exact mem_insert_self _ _
    · exact (hMiddle hi).elim
    · exact mem_insert_of_mem (mem_singleton_self _)
  have hEq : J.anchors ∩ T = {F.path 0,F.path 2} := by
    apply eq_of_subset_of_card_le hSub
    have hn : F.path 0 ∉ ({F.path 2} : Finset (Fin 67)) :=
      fun he => (by decide : (0 : Fin 3) ≠ 2) (F.path.injective (mem_singleton.mp he))
    rw [card_insert_of_notMem hn,card_singleton]
    omega
  exact ⟨⟨J,(mem_inter.mp (hEq.symm ▸ mem_insert_self _ _)).1,
    (mem_inter.mp (hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1,fun _ hx => (hIso hx).mpr⟩⟩

end SevenTenP3Frame

#print axioms SevenTenP3Frame.twin_probe
end Erdos151.Order67.RankTwelveCrossing
