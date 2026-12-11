import Order67ThirteenHighTwelveEightTenSixIsolateProbes
import Order67ThirteenHighTwelveSevenSpokeNoP2

/-! A perfect matching on the remaining four hubs determines three isolate terminals. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

structure SevenTenThreeIsolateFrame (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) where
  vertex : Fin 4 ↪ Fin 67
  inside : univ.map vertex ⊆ eightTenHighs G H
  left_edge : Bare G (vertex 0) (vertex 1)
  right_edge : Bare G (vertex 2) (vertex 3)
  isolates : ∀ p ∈ eightTenHighs G H \ univ.map vertex, bareContacts G (eightTenHighs G H) p = 0

namespace SevenTenThreeIsolateFrame

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

abbrev core (f : SevenTenThreeIsolateFrame G H) : Finset (Fin 67) := univ.map f.vertex
noncomputable abbrev isolateSet (f : SevenTenThreeIsolateFrame G H) : Finset (Fin 67) :=
  eightTenHighs G H \ f.core

theorem vertex_family (f : SevenTenThreeIsolateFrame G H) (i : Fin 4) : f.vertex i ∈ eightTenHighs G H :=
  f.inside (mem_map.mpr ⟨i,mem_univ _,rfl⟩)

theorem isolate_card (f : SevenTenThreeIsolateFrame G H) (hP7 : (eightTenHighs G H).card = 7) :
    f.isolateSet.card = 3 := by
  rw [show f.isolateSet = _ \ f.core from rfl,card_sdiff_of_subset f.inside,hP7]
  simp

theorem core_as_two_edges (f : SevenTenThreeIsolateFrame G H) :
    f.core = ({f.vertex 0,f.vertex 1} : Finset (Fin 67)) ∪ {f.vertex 2,f.vertex 3} := by
  ext x
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    fin_cases i <;> simp
  · intro h
    rcases mem_union.mp h with h | h <;> rw [mem_insert,mem_singleton] at h
    · rcases h with rfl | rfl
      · exact mem_map.mpr ⟨0,mem_univ _,rfl⟩
      · exact mem_map.mpr ⟨1,mem_univ _,rfl⟩
    · rcases h with rfl | rfl
      · exact mem_map.mpr ⟨2,mem_univ _,rfl⟩
      · exact mem_map.mpr ⟨3,mem_univ _,rfl⟩

theorem core_independent_le_two (f : SevenTenThreeIsolateFrame G H) {J : Finset (Fin 67)}
    (hJ : G.IsIndepSet J) : (J ∩ f.core).card ≤ 2 := by
  have hOne {a b : Fin 67} (hab : Bare G a b) :
      (J ∩ ({a,b} : Finset (Fin 67))).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxJ,hx⟩ := mem_inter.mp hx
    obtain ⟨hyJ,hy⟩ := mem_inter.mp hy
    rw [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact (hJ hxJ hyJ hab.1.ne hab.1).elim
    · exact (hJ hyJ hxJ hab.1.ne hab.1).elim
    · rfl
  rw [f.core_as_two_edges,inter_union_distrib_left]
  exact (card_union_le _ _).trans (Nat.add_le_add (hOne f.left_edge) (hOne f.right_edge))

theorem family_parts (f : SevenTenThreeIsolateFrame G H) (J : Finset (Fin 67)) :
    J ∩ eightTenHighs G H = (J ∩ f.core) ∪ (J ∩ f.isolateSet) := by
  rw [← inter_union_distrib_left]
  congr 1
  exact (union_sdiff_of_subset f.inside).symm

theorem family_independent_le_five (f : SevenTenThreeIsolateFrame G H)
    (hP7 : (eightTenHighs G H).card = 7) {J : Finset (Fin 67)}
    (hJ : G.IsIndepSet J) : (J ∩ eightTenHighs G H).card ≤ 5 := by
  rw [f.family_parts]
  have hI := card_le_card (show J ∩ f.isolateSet ⊆ f.isolateSet from inter_subset_right)
  rw [f.isolate_card hP7] at hI
  exact (card_union_le _ _).trans (Nat.add_le_add (f.core_independent_le_two hJ) hI)

#print axioms family_independent_le_five
end SevenTenThreeIsolateFrame
end Erdos151.Order67.RankTwelveCrossing
