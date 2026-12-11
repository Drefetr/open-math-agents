import Order67ThirteenHighTwelveEightTenP5Supports
import Order67ThirteenHighTwelveEightTenIsolatePairs

/-! The endpoints of the five-vertex path have one exterior spoke, and the three internal vertices have none. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenP5Frame

open Finset SimpleGraph
open ManyHigh (bare_row_cut)
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (f : EightTenP5Frame G H)

open Classical in
theorem path_neighbor_same_component {i : Fin 5} {x : Fin 67}
    (hx : x ∈ eightTenHighs G H) (hb : Bare G (f.vertex i) x) : x ∈ f.pathSet := by
  by_contra hn
  have hIso := f.isolates x (mem_sdiff.mpr ⟨hx,hn⟩)
  have hiP := f.path_subset (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  have hPos := card_pos.mpr (show ((eightTenHighs G H).filter (Bare G x)).Nonempty from
    ⟨f.vertex i,mem_filter.mpr ⟨hiP,flipBare hb⟩⟩)
  change 0 < bareContacts G (eightTenHighs G H) x at hPos
  omega

open Classical in
theorem path_interior_misses_exterior {i : Fin 5} (hint : 0 < i.val ∧ i.val < 4)
    {x : Fin 67} (hx : x ∈ H \ eightTenHighs G H) : ¬ Bare G (f.vertex i) x := by
  let a : Fin 5 := ⟨i.val - 1,by have := i.isLt; omega⟩
  let b : Fin 5 := ⟨i.val + 1,by omega⟩
  have hai : a < i := by change i.val - 1 < i.val; omega
  have hib : i < b := by change i.val < i.val + 1; omega
  have hab : a ≠ b := fun h => by have he := congrArg Fin.val h; change i.val - 1 = i.val + 1 at he; omega
  have hBareA := flipBare ((f.path_edges a i hai).mpr (by change i.val = i.val - 1 + 1; omega))
  have hBareB := (f.path_edges i b hib).mpr rfl
  have hFamily (j : Fin 5) : f.vertex j ∈ eightTenHighs G H := f.path_subset (mem_map.mpr ⟨j,mem_univ _,rfl⟩)
  let T := ({f.vertex a,f.vertex b} : Finset (Fin 67))
  have hAn : f.vertex a ∉ ({f.vertex b} : Finset (Fin 67)) := fun h => hab (f.vertex.injective (mem_singleton.mp h))
  have hT : T.card = 2 := by simp [T,card_insert_of_notMem hAn]
  have hxT : x ∉ T := by
    intro h
    have he : x = f.vertex a ∨ x = f.vertex b := by simpa [T] using h
    exact (mem_sdiff.mp hx).2 (he.elim (fun h => h.symm ▸ hFamily a) (fun h => h.symm ▸ hFamily b))
  intro hix
  have hSub : insert x T ⊆ H.filter (Bare G (f.vertex i)) := by
    apply insert_subset (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hix⟩)
    intro y hy
    have he : y = f.vertex a ∨ y = f.vertex b := by simpa [T] using hy
    rcases he with rfl | rfl
    · exact mem_filter.mpr ⟨(filter_subset _ _) (hFamily a),hBareA⟩
    · exact mem_filter.mpr ⟨(filter_subset _ _) (hFamily b),hBareB⟩
  have h := card_le_card hSub
  rw [card_insert_of_notMem hxT,hT] at h
  change 3 ≤ bareContacts G H (f.vertex i) at h
  obtain ⟨_,hi8,hi10⟩ := mem_filter.mp (hFamily i)
  obtain ⟨h1,h2⟩ := bare_row_cut (G := G) (H := H) (f.vertex i)
  omega

open Classical in
theorem path_endpoint_exterior_positive {i : Fin 5} (hend : i.val = 0 ∨ i.val = 4) :
    1 ≤ bareContacts G (H \ eightTenHighs G H) (f.vertex i) := by
  let P := eightTenHighs G H
  let R := P.filter (Bare G (f.vertex i))
  have hiP := f.path_subset (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  have hStep (x : Fin 67) (hx : x ∈ R) : ∃ j : Fin 5, x = f.vertex j ∧ (j.val = i.val + 1 ∨ i.val = j.val + 1) := by
    obtain ⟨hxP,hix⟩ := mem_filter.mp hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp (f.path_neighbor_same_component hxP hix)
    refine ⟨j,rfl,?_⟩
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl ((f.path_edges i j h).mp hix)
    · subst j
      exact (hix.1.ne rfl).elim
    · exact Or.inr ((f.path_edges j i h).mp (flipBare hix))
  have h1 : R.card ≤ 1 := card_le_one.mpr fun x hx y hy => by
    obtain ⟨j,rfl,hj⟩ := hStep x hx
    obtain ⟨k,rfl,hk⟩ := hStep y hy
    have hj' := j.isLt
    have hk' := k.isLt
    have he : j = k := Fin.ext (by omega)
    rw [he]
  have hPart := bareContacts_partition (G := G) (I := H) (H := P) (f.vertex i)
  rw [inter_eq_right.mpr (show P ⊆ H from filter_subset _ _)] at hPart
  obtain ⟨_,hi8,hi10⟩ := mem_filter.mp hiP
  obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) (f.vertex i)
  change bareContacts G P (f.vertex i) ≤ 1 at h1
  change 1 ≤ bareContacts G (H \ P) (f.vertex i)
  omega

#print axioms path_endpoint_exterior_positive
#print axioms path_interior_misses_exterior
end Erdos151.Order67.RankTwelveCrossing.EightTenP5Frame
