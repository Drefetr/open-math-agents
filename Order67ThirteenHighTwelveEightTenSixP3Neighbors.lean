import Order67ThirteenHighTwelveEightTenSixP3Probes

/-! The three path vertices have exact constraints on their exterior neighbors. -/
namespace Erdos151.Order67.RankTwelveCrossing.SixHubPathFrame

open Finset SimpleGraph
open ManyHigh (bare_row_cut)
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem family_high_contacts_two {p : Fin 67} (hp : p ∈ eightTenHighs G H) : bareContacts G H p = 2 := by
  obtain ⟨_,hp8,hp10⟩ := mem_filter.mp hp
  obtain ⟨hSum,hEq⟩ := bare_row_cut (G := G) (H := H) p
  omega

theorem path_center_misses_exterior (f : SixHubPathFrame G H 3) {x : Fin 67}
    (hx : x ∈ H \ eightTenHighs G H) : ¬ Bare G (f.path 1) x := by
  classical
  intro h
  have h0 := flipBare ((f.adjacent 0 1 (by decide)).mpr (by decide))
  have h2 := (f.adjacent 1 2 (by decide)).mpr (by decide)
  have h0H : f.path 0 ∈ H := (filter_subset _ _) (f.path_family 0)
  have h2H : f.path 2 ∈ H := (filter_subset _ _) (f.path_family 2)
  have h02 : ({f.path 0,f.path 2} : Finset (Fin 67)).card = 2 := by
    rw [card_insert_of_notMem (fun he => (by decide : (0 : Fin 3) ≠ 2) (f.path.injective (mem_singleton.mp he))),card_singleton]
  have hxN : x ∉ ({f.path 0,f.path 2} : Finset (Fin 67)) := by
    rw [mem_insert,mem_singleton,not_or]
    exact ⟨fun he => (mem_sdiff.mp hx).2 (he.symm ▸ f.path_family 0),
      fun he => (mem_sdiff.mp hx).2 (he.symm ▸ f.path_family 2)⟩
  have hSub : insert x {f.path 0,f.path 2} ⊆ H.filter (Bare G (f.path 1)) :=
    insert_subset (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
      (insert_subset (mem_filter.mpr ⟨h0H,h0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨h2H,h2⟩)))
  have hh := card_le_card hSub
  rw [card_insert_of_notMem hxN,h02] at hh
  exact (by decide : ¬ 3 ≤ 2) (hh.trans (family_high_contacts_two (f.path_family 1)).le)

theorem path_end_family_contacts_le_one (f : SixHubPathFrame G H 3) {i : Fin 3} (hi : i ≠ 1) :
    bareContacts G (eightTenHighs G H) (f.path i) ≤ 1 := by
  classical
  let P := eightTenHighs G H
  have hSub : P.filter (Bare G (f.path i)) ⊆ {f.path 1} := by
    intro x hx
    obtain ⟨hxP,hix⟩ := mem_filter.mp hx
    by_cases hPath : x ∈ f.vertices
    · obtain ⟨j,_,rfl⟩ := mem_map.mp hPath
      apply mem_singleton.mpr
      by_contra h
      have hj : j ≠ 1 := fun he => h (congrArg f.path he)
      have hne : i ≠ j := fun he => hix.1.ne (congrArg f.path he)
      have hCases : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by
        fin_cases i <;> fin_cases j <;> simp_all
      rcases hCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (by decide : ¬ (2 : Fin 3).val = (0 : Fin 3).val+1) ((f.adjacent 0 2 (by decide)).mp hix)
      · exact (by decide : ¬ (2 : Fin 3).val = (0 : Fin 3).val+1) ((f.adjacent 0 2 (by decide)).mp (flipBare hix))
    · have hIso := f.isolates x (mem_sdiff.mpr ⟨hxP,hPath⟩)
      have hPos : 0 < bareContacts G P x := card_pos.mpr
        ⟨f.path i,mem_filter.mpr ⟨f.path_family i,flipBare hix⟩⟩
      exact (Nat.ne_of_gt hPos hIso).elim
  exact (card_le_card hSub).trans (card_singleton _).le

theorem path_end_has_exterior (f : SixHubPathFrame G H 3) {i : Fin 3} (hi : i ≠ 1) :
    ∃ x ∈ H \ eightTenHighs G H, Bare G (f.path i) x := by
  classical
  let P := eightTenHighs G H
  have hSum := bareContacts_partition (G := G) (I := H) (H := P) (f.path i)
  rw [inter_eq_right.mpr (show P ⊆ H from filter_subset _ _)] at hSum
  have hTwo := family_high_contacts_two (f.path_family i)
  have hOne := f.path_end_family_contacts_le_one hi
  change bareContacts G P (f.path i) ≤ 1 at hOne
  have hPos : 0 < bareContacts G (H \ P) (f.path i) := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((H \ P).filter (Bare G (f.path i))).card from hPos)
  exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

#print axioms path_end_has_exterior
end Erdos151.Order67.RankTwelveCrossing.SixHubPathFrame
