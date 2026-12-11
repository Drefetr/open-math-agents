import Order67ThirteenHighTwelveEightTenTwoP3Supports

/-! Path centers have no exterior contacts, and each path leaf has just one. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame

open Finset SimpleGraph
open ManyHigh (bare_row_cut)
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (f : EightTenTwoP3Frame G H)

theorem path_adjacency (i : Fin 2) (a b : Fin 3) : Bare G (f.path i a) (f.path i b) ↔
    a = 1 ∧ b ≠ 1 ∨ a ≠ 1 ∧ b = 1 := by
  have hOrder (a b : Fin 3) (h : a < b) : b.val = a.val + 1 ↔ a = 1 ∧ b ≠ 1 ∨ a ≠ 1 ∧ b = 1 := by
    fin_cases a <;> fin_cases b <;> simp_all [Fin.lt_def]
  rcases lt_trichotomy a b with h | rfl | h
  · exact (f.path_edges i a b h).trans (hOrder a b h)
  · have hn : ¬ Bare G (f.path i a) (f.path i a) := fun hb => hb.1.ne rfl
    simp [hn]
  · have hSym : Bare G (f.path i a) (f.path i b) ↔ Bare G (f.path i b) (f.path i a) := ⟨flipBare,flipBare⟩
    rw [hSym,f.path_edges i b a h,hOrder b a h]
    tauto

open Classical in
theorem path_neighbor_inside (i : Fin 2) (a : Fin 3) {x : Fin 67}
    (hx : x ∈ eightTenHighs G H) (hax : Bare G (f.path i a) x) : x ∈ f.pathSet i := by
  by_contra hn
  have hP : x ∈ f.pathSet 0 ∪ f.pathSet 1 := by
    by_contra hp
    have hIso := f.isolates x (mem_sdiff.mpr ⟨hx,hp⟩)
    have hPos := card_pos.mpr (show ((eightTenHighs G H).filter (Bare G x)).Nonempty from
      ⟨f.path i a,mem_filter.mpr ⟨f.path_vertex_family i a,flipBare hax⟩⟩)
    change 0 < bareContacts G (eightTenHighs G H) x at hPos
    omega
  have any_same (j : Fin 2) (hj : x ∈ f.pathSet j) : False := by
    obtain ⟨b,_,rfl⟩ := mem_map.mp hj
    have hij : i ≠ j := fun h => hn (h.symm ▸ hj)
    exact f.separated i j hij a b hax
  exact (mem_union.mp hP).elim (any_same 0) (any_same 1)

open Classical in
theorem leaf_internal_contacts (i : Fin 2) (a : Fin 3) (ha : a ≠ 1) :
    bareContacts G (eightTenHighs G H) (f.path i a) = 1 := by
  have hRow : (eightTenHighs G H).filter (Bare G (f.path i a)) = {f.middle i} := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hax⟩ := mem_filter.mp hx
      obtain ⟨b,_,rfl⟩ := mem_map.mp (f.path_neighbor_inside i a hx hax)
      rcases (f.path_adjacency i a b).mp hax with h | h
      · exact (ha h.1).elim
      · simp [h.2,middle]
    · intro hx
      have he := mem_singleton.mp hx
      subst x
      exact mem_filter.mpr ⟨f.path_vertex_family i 1,(f.path_adjacency i a 1).mpr (Or.inr ⟨ha,rfl⟩)⟩
  change ((eightTenHighs G H).filter (Bare G (f.path i a))).card = _
  rw [hRow,card_singleton]

open Classical in
theorem middle_internal_contacts (i : Fin 2) : bareContacts G (eightTenHighs G H) (f.middle i) = 2 := by
  have hRow : (eightTenHighs G H).filter (Bare G (f.middle i)) = f.leaves i := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hax⟩ := mem_filter.mp hx
      obtain ⟨b,_,rfl⟩ := mem_map.mp (f.path_neighbor_inside i 1 hx hax)
      have hb : b ≠ 1 := ((f.path_adjacency i 1 b).mp hax).elim And.right (fun h => (h.1 rfl).elim)
      have hb02 : b = 0 ∨ b = 2 := by fin_cases b <;> simp_all
      exact mem_map.mpr ⟨b,by simp [hb02],rfl⟩
    · intro hx
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hx
      have hb02 : b = 0 ∨ b = 2 := by simpa using hb
      have hne : b ≠ 1 := by rcases hb02 with rfl | rfl <;> decide
      exact mem_filter.mpr ⟨f.path_vertex_family i b,(f.path_adjacency i 1 b).mpr (Or.inl ⟨rfl,hne⟩)⟩
  change ((eightTenHighs G H).filter (Bare G (f.middle i))).card = _
  rw [hRow,leaves,card_map]
  decide

open Classical in
theorem family_degree_cut {x : Fin 67} (hx : x ∈ eightTenHighs G H) :
    bareContacts G (H \ eightTenHighs G H) x + bareContacts G (eightTenHighs G H) x = 2 := by
  have hPX : eightTenHighs G H ⊆ H := filter_subset _ _
  have hPart := bareContacts_partition (G := G) (I := H) (H := eightTenHighs G H) x
  rw [inter_eq_right.mpr hPX] at hPart
  obtain ⟨_,hc,hb⟩ := mem_filter.mp hx
  obtain ⟨h1,h2⟩ := bare_row_cut (G := G) (H := H) x
  omega

#print axioms leaf_internal_contacts
#print axioms middle_internal_contacts
end Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame
