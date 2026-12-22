import Order67ThirteenHighTwelveElevenThreeLocalTenExternalRSeven

/-! An external (10,5) high has a local eleven successor omitting the hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_ten_old_external_ten_five_local_eleven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u s w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hs : s ∈ bareRow G u ∩ H) (hs10 : bareDegree G s = 10)
    (hw : w ∈ (H \ bareRow G u).erase u) (hw10 : bareDegree G w = 10)
    (hw5 : spokes G H w = 5) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ OrdinaryLocal G I ∧ I.card = 11 ∧
      u ∉ I ∧ 4 ≤ bareContacts G (I \ H) w ∧ 9 ≤ bareContacts G I w ∧
      OrdinaryEnlargementStep G (bareRow G w) I := by
  let C := bareRow G w
  let B := bareRow G u
  let W := (H \ B).erase u
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hw)).1
  have hwB := (mem_sdiff.mp (mem_of_mem_erase hw)).2
  have hNot : ¬ OrdinaryLocal G C :=
    rank_twelve_eleven_three_ten_old_external_ten_five_nonlocal c hH hAlpha hSpokes
      huH hu11 hu3 hs hs10 hw hw10 hw5
  have hIndW := (rank_twelve_eleven_three_ten_old_high_forces_external_independent c hH hAlpha hSpokes huH hu11 hu3 hs hs10).2.1
  have hHighOld : C ∩ H ⊆ B := by
    intro x hx
    have hxC := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    have hwx := (mem_filter.mp hxC).2
    by_contra hxB
    by_cases hxu : x = u
    · subst x
      exact hwB (mem_filter.mpr ⟨mem_univ _, ⟨hwx.1.symm, fun ⟨z, huz, hwz⟩ => hwx.2 ⟨z, hwz, huz⟩⟩⟩)
    · have hxW : x ∈ W := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩
      exact hIndW hw hxW hwx.1.ne hwx.1
  have hHighCard : (C ∩ H).card = 5 := by
    have hh := (ManyHigh.bare_row_cut (G := G) (H := H) w).1
    change (C ∩ H).card + spokes G H w = bareDegree G w at hh
    omega
  have hC : G.IsIndepSet C := bare_row_independent w
  have hC10 : C.card = 10 := (bare_row_card w).trans hw10
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hC hNot
  have hI11 : I.card = 11 := by rw [hStep.size, hC10]
  have hOld : bareContacts G (C \ H) w = 5 := by
    have he : bareContacts G (C \ H) w = spokes G H w := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [C, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hAll : bareContacts G C w = 10 := by
    change (C.filter (Bare G w)).card = 10
    have he : C.filter (Bare G w) = C := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hC10]
  have hDrop := low_contacts_drop_at_most_one (H := H) w hStep
  have hAllDrop := low_contacts_drop_at_most_one (H := ∅) w hStep
  simp only [sdiff_empty] at hAllDrop
  have hRet : 4 ≤ bareContacts G (I \ H) w := by omega
  have hTotal : 9 ≤ bareContacts G I w := by omega
  have hLocal := retained_contacts_local_of_successor_cap hwH hI (k := 2) (by omega)
    (fun K hK hKsize hwK => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hK (by omega) hwK)
  have huI : u ∉ I := by
    intro huI
    have hLost : C ∩ H ⊆ C \ I := by
      intro x hx
      have hux := (mem_filter.mp (hHighOld hx)).2.1
      have hxI : x ∉ I := fun hxI => hI huI hxI hux.ne hux
      exact mem_sdiff.mpr ⟨(mem_inter.mp hx).1, hxI⟩
    have hh := card_le_card hLost
    have hlost := hStep.lost
    omega
  exact ⟨I, hI, hLocal, hI11, huI, hRet, hTotal, hStep⟩

#print axioms rank_twelve_eleven_three_unique_hub_ten_old_external_ten_five_local_eleven
end Erdos151.Order67
