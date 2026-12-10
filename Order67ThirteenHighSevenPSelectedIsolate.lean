import Order67ThirteenHighThirteenPEight

/-! A large independent selection among seven two-neighbor hubs contains an isolate. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem seven_P_has_selected_bare_isolate
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hI : G.IsIndepSet I) (hP : (eightTenHighs G H).card = 7)
    (hSelected : 5 ≤ (I ∩ eightTenHighs G H).card) :
    ∃ u ∈ I ∩ eightTenHighs G H, ∀ v ∈ eightTenHighs G H, ¬ Bare G u v := by
  let P := eightTenHighs G H
  let S := I ∩ P
  let N (v : Fin 67) := S.filter (Bare G v)
  have hPsub : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hOmit : (P \ S).card ≤ 2 := by
    have hPart := card_sdiff_add_card_inter P S
    have hSub : P ∩ S = S := inter_eq_right.mpr inter_subset_right
    rw [hSub] at hPart
    change P.card = 7 at hP
    change 5 ≤ S.card at hSelected
    omega
  by_contra! hNone
  have hCover : S ⊆ (P \ S).biUnion N := by
    intro u hu
    obtain ⟨v, hv, huv⟩ := hNone u hu
    have hvS : v ∉ S := by
      intro hvS
      exact hI (mem_inter.mp hu).1 (mem_inter.mp hvS).1 (G.ne_of_adj huv.1) huv.1
    have hvu : Bare G v u := ⟨huv.1.symm, fun ⟨w, hwv, hwu⟩ => huv.2 ⟨w, hwu, hwv⟩⟩
    exact mem_biUnion.mpr ⟨v, mem_sdiff.mpr ⟨hv, hvS⟩, mem_filter.mpr ⟨hu, hvu⟩⟩
  have hEach (v : Fin 67) (hv : v ∈ P \ S) : (N v).card ≤ 2 := by
    have hSub : N v ⊆ H.filter (Bare G v) :=
      filter_subset_filter _ (inter_subset_right.trans hPsub)
    exact (card_le_card hSub).trans_eq (P_high_contacts_eq_two (mem_sdiff.mp hv).1)
  have hSum := sum_le_sum hEach
  rw [sum_const, smul_eq_mul] at hSum
  have hCap := ((card_le_card hCover).trans card_biUnion_le).trans hSum
  change 5 ≤ S.card at hSelected
  omega

open Classical in
theorem bare_isolate_of_meeting_disjoint_exterior_pairs
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (hx : x ∈ eightTenHighs G H)
    {A B : Finset (Fin 67)} (hAB : Disjoint A B)
    (hA : Disjoint A (eightTenHighs G H)) (hB : Disjoint B (eightTenHighs G H))
    (hxA : ¬ Disjoint A (H.filter (Bare G x)))
    (hxB : ¬ Disjoint B (H.filter (Bare G x))) :
    ∀ y ∈ eightTenHighs G H, ¬ Bare G x y := by
  let N := H.filter (Bare G x)
  have hMeet (F : Finset (Fin 67)) (hF : ¬ Disjoint F N) : ∃ v ∈ F, v ∈ N := by
    by_contra! hNone
    exact hF (disjoint_left.mpr hNone)
  obtain ⟨a, haA, haN⟩ := hMeet A hxA
  obtain ⟨b, hbB, hbN⟩ := hMeet B hxB
  have hab : a ≠ b := fun e => disjoint_left.mp hAB haA (e.symm ▸ hbB)
  intro y hy hxy
  have hay : a ≠ y := fun e => disjoint_left.mp hA haA (e.symm ▸ hy)
  have hby : b ≠ y := fun e => disjoint_left.mp hB hbB (e.symm ▸ hy)
  have hyN : y ∈ N := mem_filter.mpr ⟨(mem_filter.mp hy).1, hxy⟩
  have hSub : ({a, b, y} : Finset (Fin 67)) ⊆ N := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact haN
    · exact hbN
    · exact hyN
  have hThree : ({a, b, y} : Finset (Fin 67)).card = 3 := by
    rw [card_insert_of_notMem (by simp [hab, hay]), card_insert_of_notMem (by simp [hby]), card_singleton]
  have hCard := card_le_card hSub
  have hTwo := P_high_contacts_eq_two hx
  change N.card = 2 at hTwo
  omega

#print axioms bare_isolate_of_meeting_disjoint_exterior_pairs
#print axioms seven_P_has_selected_bare_isolate

end Erdos151.Order67.ThirteenHighThirteen