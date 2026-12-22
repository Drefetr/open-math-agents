import Order67ThirteenHighTwelveElevenThreeLocalTenSpoke

/-! A grade-ten old spoke excludes external (10,6) highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_ten_old_no_external_ten_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u s w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hs : s ∈ bareRow G u ∩ H) (hs10 : bareDegree G s = 10)
    (hw : w ∈ (H \ bareRow G u).erase u) (hw10 : bareDegree G w = 10)
    (hw6 : spokes G H w = 6) : False := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  let C := bareRow G w
  let T := C ∩ H
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hw)).1
  have hwB := (mem_sdiff.mp (mem_of_mem_erase hw)).2
  have hwu := ne_of_mem_erase hw
  have hTen := rank_twelve_eleven_three_ten_old_high_forces_external_independent c hH hAlpha hSpokes
    huH hu11 hu3 hs hs10
  have hAllOld : H.filter (Bare G w) ⊆ S := by
    intro x hx
    have hxH := (mem_filter.mp hx).1
    have hwx := (mem_filter.mp hx).2
    have hxu : x ≠ u := by
      intro he
      subst x
      exact hwB (mem_filter.mpr ⟨mem_univ _, ⟨hwx.1.symm, fun ⟨a, hua, hwa⟩ => hwx.2 ⟨a, hwa, hua⟩⟩⟩)
    have hxB : x ∈ B := by
      by_contra hn
      have hxW : x ∈ W := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hn⟩⟩
      exact hTen.2.1 hw hxW hwx.1.ne hwx.1
    exact mem_inter.mpr ⟨hxB, hxH⟩
  have hCut := (bare_row_cut (G := G) (H := H) w).1
  have hCut2 := (bare_row_cut (G := G) (H := H) w).2
  change T.card + spokes G H w = bareDegree G w at hCut
  change T.card = bareContacts G H w at hCut2
  have hHigh4 : bareContacts G H w = 4 := by omega
  have hOld4 : bareContacts G S w = 4 := by
    have he : H.filter (Bare G w) = S.filter (Bare G w) := by
      apply eq_of_subset_of_card_le
      · intro x hx
        exact mem_filter.mpr ⟨hAllOld hx, (mem_filter.mp hx).2⟩
      · have hh := card_le_card (filter_subset_filter (Bare G w) (show S ⊆ H from inter_subset_right))
        exact hh
    change (S.filter (Bare G w)).card = 4
    rw [← he]
    exact hHigh4
  have hEq : bareContacts G T u = bareContacts G S w := by
    unfold bareContacts
    congr 1
    ext x
    simp only [S, B, C, T, bareRow, mem_filter, mem_inter, mem_univ, true_and]
    tauto
  have hLocal := rank_twelve_ten_six_three_shared_high_contacts_bare_row_local c hH hAlpha hSpokes
    hwH hwu.symm hw10 hw6 (by change 3 ≤ bareContacts G T u; omega)
  obtain ⟨v, hvC, hv11⟩ := rank_twelve_local_ten_six_has_eleven_high_neighbor c hH hAlpha hSpokes
    hwH hw10 hw6 hLocal
  have hvH := (mem_inter.mp hvC).2
  have hvu : v = u := by
    by_contra hn
    have hh := hUnique v hvH hn
    omega
  subst v
  have hwu' := (mem_filter.mp (mem_inter.mp hvC).1).2
  exact hwB (mem_filter.mpr ⟨mem_univ _, ⟨hwu'.1.symm, fun ⟨x, hux, hwx⟩ => hwu'.2 ⟨x, hwx, hux⟩⟩⟩)

#print axioms rank_twelve_eleven_three_unique_hub_ten_old_no_external_ten_six
end Erdos151.Order67
