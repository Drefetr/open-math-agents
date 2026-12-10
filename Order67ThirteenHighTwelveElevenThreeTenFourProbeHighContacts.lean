import Order67ThirteenHighTwelveElevenThreeTenFourQCrossing

/-! Every outside high has two contacts to the common probe's selected highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_one_new_high_ten_four_probe_outside_high_two
    {G : SimpleGraph (Fin 67)} {H J I : Finset (Fin 67)} {u q w z y : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hNew : ((J ∩ H) \ bareRow G u).card ≤ 1)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hwJ : w ∉ J)
    (hw10 : bareDegree G w = 10) (hw4 : spokes G H w = 4)
    (hSet : I ∩ H = insert u (((H \ bareRow G u).erase u) \ J))
    (hyH : y ∈ H) (hyI : y ∉ I) : 2 ≤ bareContacts G (I ∩ H) y := by
  let B := bareRow G u
  let O := ((H \ B).erase u) \ J
  let N := (J ∩ H) \ B
  have huI : u ∈ I := (mem_inter.mp (hSet.symm ▸ (mem_insert_self u O))).1
  have hOsub : O ⊆ I ∩ H := by rw [hSet]; exact subset_insert u O
  by_cases hyB : y ∈ B
  · have hyS : y ∈ B ∩ H := mem_inter.mpr ⟨hyB, hyH⟩
    have hCross := rank_twelve_eleven_three_one_new_high_ten_four_crossings_saturated c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ hw10 hw4 y hyS
    change (O.filter (Bare G y)).card = 1 at hCross
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (O.filter (Bare G y)).card)
    have hxO := (mem_filter.mp hx).1
    have hxu := ne_of_mem_erase (mem_sdiff.mp hxO).1
    have hyx := (mem_filter.mp hx).2
    have huy := (mem_filter.mp hyB).2
    have hyu : Bare G y u := ⟨huy.1.symm, fun ⟨a, hya, hua⟩ => huy.2 ⟨a, hua, hya⟩⟩
    have hSub : ({u,x} : Finset (Fin 67)) ⊆ (I ∩ H).filter (Bare G y) := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact mem_filter.mpr ⟨mem_inter.mpr ⟨huI, huH⟩, hyu⟩
      · exact mem_filter.mpr ⟨hOsub hxO, hyx⟩
    have hh := card_le_card hSub
    simp [hxu.symm] at hh
    exact hh
  · have hyu : y ≠ u := fun he => hyI (he ▸ huI)
    have hyJ : y ∈ J := by
      by_contra hn
      have hyO : y ∈ O := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyu, mem_sdiff.mpr ⟨hyH, hyB⟩⟩, hn⟩
      exact hyI (mem_inter.mp (hOsub hyO)).1
    have hyN : y ∈ N := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hyJ, hyH⟩, hyB⟩
    have hqN : q ∈ N := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hqJ, hqH⟩, hqB⟩
    change N.card ≤ 1 at hNew
    have he := (card_le_one.mp hNew) y hyN q hqN
    subst y
    have hq2 := rank_twelve_eleven_three_one_new_high_ten_four_new_high_two_contacts c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ hw10 hw4
    change 2 ≤ bareContacts G O q at hq2
    have hh := card_le_card (filter_subset_filter (Bare G q) hOsub)
    change bareContacts G O q ≤ bareContacts G (I ∩ H) q at hh
    omega

#print axioms rank_twelve_eleven_three_one_new_high_ten_four_probe_outside_high_two
end Erdos151.Order67
