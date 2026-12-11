import Order67ThirteenHighTwelveEightTenTwoP3PairGeometry

/-! At an isolate probe choosing a path center, the two leaves use different members of the pair. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {f : EightTenTwoP3Frame G H} {v : Fin 67}

structure AssignedPath (f : EightTenTwoP3Frame G H) (v : Fin 67) (i : Fin 2) where
  first : Fin 67
  last : Fin 67
  distinct : first ≠ last
  isolate_row : exteriorRow (G := G) (H := H) v = {first,last}
  first_row : exteriorRow (G := G) (H := H) (f.path i 0) = {first}
  last_row : exteriorRow (G := G) (H := H) (f.path i 2) = {last}

theorem IsolateProbe.middle_choice_assigns_pair (K : IsolateProbe f v) (hv : v ∈ f.isolateSet)
    (hCap : ∀ y ∈ H \ eightTenHighs G H, bareContacts G (eightTenHighs G H) y ≤ 2)
    (i : Fin 2) (hi : K.anchors ∩ f.pathSet i = {f.middle i}) : Nonempty (AssignedPath f v i) := by
  classical
  let P := eightTenHighs G H
  let R := exteriorRow (G := G) (H := H)
  obtain ⟨a,ha⟩ := card_eq_one.mp (f.leaf_exterior_card i (a := 0) (by decide))
  obtain ⟨b,hb⟩ := card_eq_one.mp (f.leaf_exterior_card i (a := 2) (by decide))
  change R (f.path i 0) = {a} at ha
  change R (f.path i 2) = {b} at hb
  have hA : a ∈ R (f.path i 0) := by rw [ha]; exact mem_singleton_self _
  have hB : b ∈ R (f.path i 2) := by rw [hb]; exact mem_singleton_self _
  have haV := K.middle_choice_assigns_endpoints i hi 0 (by decide) hA
  have hbV := K.middle_choice_assigns_endpoints i hi 2 (by decide) hB
  have h0a := (mem_filter.mp hA).2
  have h2b := (mem_filter.mp hB).2
  have hab : a ≠ b := by
    intro he
    subst b
    have hva := (mem_filter.mp haV).2
    have hR : ({f.path i 0, f.path i 2, v} : Finset (Fin 67)) ⊆ P.filter (Bare G a) :=
      insert_subset (mem_filter.mpr ⟨f.path_vertex_family i 0,flipBare h0a⟩)
        (insert_subset (mem_filter.mpr ⟨f.path_vertex_family i 2,flipBare h2b⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,flipBare hva⟩)))
    have h02 : f.path i 0 ≠ f.path i 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) ((f.path i).injective h)
    have hNv (j : Fin 3) : f.path i j ≠ v := fun he =>
      Finset.disjoint_left.mp (f.path_disjoint_isolates i) (mem_map.mpr ⟨j,mem_univ _,he⟩) hv
    have h0 : f.path i 0 ∉ ({f.path i 2,v} : Finset (Fin 67)) := by simp [h02,hNv]
    have h2 : f.path i 2 ∉ ({v} : Finset (Fin 67)) := by simp [hNv]
    have h := card_le_card hR
    rw [card_insert_of_notMem h0,card_insert_of_notMem h2,card_singleton] at h
    change 3 ≤ bareContacts G P a at h
    have hUp : bareContacts G P a ≤ 2 := hCap a (mem_filter.mp hA).1
    omega
  have hEq : R v = {a,b} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset haV (singleton_subset_iff.mpr hbV))
    have hn : a ∉ ({b} : Finset (Fin 67)) := fun h => hab (mem_singleton.mp h)
    have h2 : (R v).card = 2 := rank_twelve_eight_ten_isolate_neighbor_pair_card (mem_sdiff.mp hv).1 (f.isolates v hv)
    rw [h2,card_insert_of_notMem hn,card_singleton]
  exact ⟨⟨a,b,hab,hEq,ha,hb⟩⟩

#print axioms IsolateProbe.middle_choice_assigns_pair
end Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame
