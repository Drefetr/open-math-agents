import Order67ThirteenHighTwelveEightTenTwoP3SameShape
import Order67ThirteenHighTwelveEightTenEightCrossingLows

/-! Four contacts into the two augmented paths give two in each cycle. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {f : EightTenTwoP3Frame G H} {u : Fin 67}

abbrev SamePairShape.sideCycle (s : SamePairShape f u) (i : Fin 2) : Finset (Fin 67) := insert (s.side i) (f.pathSet i)
abbrev SamePairShape.cycles (s : SamePairShape f u) : Finset (Fin 67) := s.sideCycle 0 ∪ s.sideCycle 1

theorem SamePairShape.side_cycle_card (s : SamePairShape f u) (i : Fin 2) : (s.sideCycle i).card = 4 := by
  have hs : s.side i ∉ f.pathSet i := fun h => (mem_sdiff.mp (s.side_outside i)).2 (f.path_subset i h)
  change (insert (s.side i) (univ.map (f.path i))).card = _
  rw [card_insert_of_notMem hs,card_map,card_univ,Fintype.card_fin]

theorem SamePairShape.cycles_disjoint (s : SamePairShape f u) {i j : Fin 2} (hij : i ≠ j) :
    Disjoint (s.sideCycle i) (s.sideCycle j) := by
  apply Finset.disjoint_left.mpr
  intro x hi hj
  rcases mem_insert.mp hi with rfl | h
  · rcases mem_insert.mp hj with he | he
    · exact hij (s.side.injective he)
    · exact (mem_sdiff.mp (s.side_outside i)).2 (f.path_subset j he)
  · rcases mem_insert.mp hj with rfl | he
    · exact (mem_sdiff.mp (s.side_outside j)).2 (f.path_subset i h)
    · exact Finset.disjoint_left.mp (f.disjoint_path_sets hij) h he

theorem SamePairShape.cycles_card (s : SamePairShape f u) : s.cycles.card = 8 := by
  rw [cycles,card_union_of_disjoint (s.cycles_disjoint (by decide : (0 : Fin 2) ≠ 1)),s.side_cycle_card,s.side_cycle_card]

open Classical in
theorem SamePairShape.cycle_contacts_subset_leaves (s : SamePairShape f u) (i : Fin 2) {l x : Fin 67}
    (hx : x ∈ f.leaves i) (hlx : Bare G l x) : (s.sideCycle i).filter (Bare G l) ⊆ f.leaves i := by
  intro y hy
  obtain ⟨hy,hly⟩ := mem_filter.mp hy
  rcases mem_insert.mp hy with rfl | hp
  · have hxs := f.path_single_mate_sees_leaves (s.side_rows i) x hx
    exact (hlx.2 ⟨s.side i,hly.1.symm,hxs.1.symm⟩).elim
  · obtain ⟨a,_,rfl⟩ := mem_map.mp hp
    by_cases ha : a = 1
    · subst a
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hx
      have hb1 : b ≠ 1 := fun he => (by decide : (1 : Fin 3) ∉ ({0,2} : Finset (Fin 3))) (he ▸ hb)
      have hxm := (f.path_adjacency i b 1).mpr (Or.inr ⟨hb1,rfl⟩)
      exact (hlx.2 ⟨f.middle i,hly.1.symm,hxm.1.symm⟩).elim
    · exact f.leaves_lookup i a ha

theorem SamePairShape.cycle_contacts_le_two (s : SamePairShape f u) (i : Fin 2) (l : Fin 67) :
    bareContacts G (s.sideCycle i) l ≤ 2 := by
  classical
  let Z := (s.sideCycle i).filter (Bare G l)
  by_cases h : ∃ x ∈ f.leaves i, Bare G l x
  · obtain ⟨x,hx,hlx⟩ := h
    have hb := card_le_card (s.cycle_contacts_subset_leaves i hx hlx)
    rw [f.leaves_card] at hb
    exact hb
  · have hSub : Z ⊆ ({s.side i,f.middle i} : Finset (Fin 67)) := by
      intro y hy
      obtain ⟨hy,hly⟩ := mem_filter.mp hy
      rcases mem_insert.mp hy with rfl | hp
      · exact mem_insert_self _ _
      · obtain ⟨a,_,rfl⟩ := mem_map.mp hp
        by_cases ha : a = 1
        · exact mem_insert_of_mem (mem_singleton.mpr (congrArg (f.path i) ha))
        · exact (h ⟨f.path i a,f.leaves_lookup i a ha,hly⟩).elim
    have hN : s.side i ∉ ({f.middle i} : Finset (Fin 67)) := fun h' =>
      (mem_sdiff.mp (s.side_outside i)).2 ((mem_singleton.mp h').symm ▸ f.path_vertex_family i 1)
    have hb := card_le_card hSub
    rw [card_insert_of_notMem hN,card_singleton] at hb
    exact hb

theorem SamePairShape.cycle_pairs_hit_both (s : SamePairShape f u) {l x : Fin 67} {i : Fin 2}
    (hTotal : bareContacts G s.cycles l = 4) (hx : x ∈ f.leaves i) (hlx : Bare G l x) :
    ∀ y ∈ f.leaves i, Bare G l y := by
  classical
  have hParts := ThirteenHighThirteen.bareContacts_union_disjoint (G := G)
    (s.cycles_disjoint (by decide : (0 : Fin 2) ≠ 1)) l
  have h0 := s.cycle_contacts_le_two 0 l
  have h1 := s.cycle_contacts_le_two 1 l
  have hc : bareContacts G (s.sideCycle i) l = 2 := by
    change bareContacts G (s.sideCycle 0 ∪ s.sideCycle 1) l = 4 at hTotal
    rw [hParts] at hTotal
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with h | h <;> rw [h] <;> omega
  let Z := (s.sideCycle i).filter (Bare G l)
  have hSub : Z ⊆ f.leaves i := s.cycle_contacts_subset_leaves i hx hlx
  have hEq : Z = f.leaves i := eq_of_subset_of_card_le hSub (by rw [f.leaves_card]; exact hc.ge)
  intro y hy
  have h : y ∈ Z := hEq.symm ▸ hy
  exact (mem_filter.mp h).2

#print axioms SamePairShape.cycle_pairs_hit_both
end Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame
