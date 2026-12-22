import Order67ThirteenHighThirteenPSixEdgeless

/-! Exterior neighbors of twin hubs in the edgeless six-hub case. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem six_P_edgeless_exterior_is_R
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅) (hP6 : (eightTenHighs G H).card = 6)
    (hEdgeless : ∀ a ∈ eightTenHighs G H, ∀ b ∈ eightTenHighs G H, ¬ Bare G a b)
    {u z : Fin 67} (hu : u ∈ eightTenHighs G H) (hz : z ∈ H.filter (Bare G u)) :
    IsRHigh G H z := by
  obtain ⟨q, hq, hqu, hTwin, _⟩ :=
    P_six_edgeless_twin_pair_structure hG hNo14 hH hLow hSpokes hAlpha hQ hP6 hEdgeless hu
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm, fun ⟨w, hwb, hwa⟩ => h.2 ⟨w, hwa, hwb⟩⟩
  obtain ⟨I, T⟩ := eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le hu
  have hIso := hEdgeless u hu
  have hExt := (isolated_terminal_exterior hG hNo14 hH hLow hSpokes hAlpha hQ hu hIso T).1
  obtain ⟨⟨a, b, hEq, _, hProfile⟩, _⟩ :=
    isolated_terminal_pair_profile hG hNo14 hH hLow hSpokes hAlpha hQ hu hIso T
  have hMem : z = a ∨ z = b := by
    rw [← hExt, hEq] at hz
    simpa only [mem_insert, mem_singleton] using hz
  have hNotZ' (x : Fin 67) (hx : x ∈ H.filter (Bare G u)) : ¬ IsZHigh G H x := by
    have hqx : Bare G q x := (mem_filter.mp (hTwin.symm ▸ hx)).2
    have hux : Bare G u x := (mem_filter.mp hx).2
    have hSub : ({q,u} : Finset (Fin 67)) ⊆ H.filter (Bare G x) := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_filter.mpr ⟨(mem_filter.mp hq).1, hRev hqx⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hu).1, hRev hux⟩
    have hCard : 2 ≤ bareContacts G H x := by
      simpa [hqu, bareContacts] using card_le_card hSub
    rintro ⟨hb, hs⟩
    have hSplit := bareContacts_H_eq_degree_sub_spokes (G := G) (H := H) x
    omega
  have ha : a ∈ H.filter (Bare G u) := by rw [← hExt, hEq]; simp
  have hb : b ∈ H.filter (Bare G u) := by rw [← hExt, hEq]; simp
  rcases hProfile with ⟨haR, hbR⟩ | ⟨_, hbZ⟩ | ⟨haZ, _⟩
  · rcases hMem with rfl | rfl
    · exact haR
    · exact hbR
  · exact False.elim (hNotZ' b hb hbZ)
  · exact False.elim (hNotZ' a ha haZ)

#print axioms six_P_edgeless_exterior_is_R

open Classical in
theorem six_P_edgeless_unused_high_sees_exterior
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    {u z : Fin 67} (hu : u ∈ eightTenHighs G H)
    (hIso : ∀ v ∈ eightTenHighs G H, ¬ Bare G u v)
    (hzH : z ∈ H) (hzP : z ∉ eightTenHighs G H)
    (hzMiss : ∀ v ∈ eightTenHighs G H, ¬ Bare G z v) :
    ∀ x ∈ H.filter (Bare G u), Bare G z x := by
  obtain ⟨I, T⟩ := eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le hu
  obtain ⟨hExt, hExt2, _⟩ :=
    isolated_terminal_exterior hG hNo14 hH hLow hSpokes hAlpha hQ hu hIso T
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm, fun ⟨w, hwb, hwa⟩ => h.2 ⟨w, hwa, hwb⟩⟩
  have hzI : z ∉ I := by
    intro h
    exact hzMiss u hu (hRev ((mem_filter.mp (hExt ▸ mem_sdiff.mpr
      ⟨mem_inter.mpr ⟨h, hzH⟩, hzP⟩)).2))
  have hz2 := isolated_terminal_other_contacts_two hG hNo14 hH hLow hSpokes
    hAlpha hQ hu hIso T z (mem_erase.mpr ⟨fun h => hzP (h.symm ▸ hu), mem_sdiff.mpr ⟨hzH, hzI⟩⟩)
  have hSub : (I ∩ H).filter (Bare G z) ⊆ (I ∩ H) \ eightTenHighs G H := by
    intro x hx
    obtain ⟨hxIH, hzx⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hxIH, fun hxP => hzMiss x hxP hzx⟩
  have hEq := eq_of_subset_of_card_le hSub (by
    change ((I ∩ H) \ eightTenHighs G H).card ≤ bareContacts G (I ∩ H) z
    omega)
  intro x hx
  have hxExt : x ∈ (I ∩ H) \ eightTenHighs G H := hExt.symm ▸ hx
  exact (mem_filter.mp (hEq.symm ▸ hxExt)).2

#print axioms six_P_edgeless_unused_high_sees_exterior

open Classical in
theorem six_P_edgeless_exists_unused_high
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅) (hP6 : (eightTenHighs G H).card = 6)
    (hEdgeless : ∀ a ∈ eightTenHighs G H, ∀ b ∈ eightTenHighs G H, ¬ Bare G a b) :
    ∃ z ∈ H, z ∉ eightTenHighs G H ∧ ∀ v ∈ eightTenHighs G H, ¬ Bare G z v := by
  let P := eightTenHighs G H
  let N (u : Fin 67) := H.filter (Bare G u)
  let pairs := P.image N
  let exterior := pairs.biUnion id
  have hFib (F : Finset (Fin 67)) (hF : F ∈ pairs) :
      (P.filter (fun u => N u = F)).card = 2 := by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hF
    obtain ⟨q, hq, hqu, hClass⟩ :=
      P_six_edgeless_neighbor_class_is_pair hG hNo14 hH hLow hSpokes hAlpha hQ hP6 hEdgeless hu
    change (P.filter (fun v => N v = N u)).card = 2
    rw [hClass]
    simp [hqu, Ne.symm hqu]
  have hCount := card_eq_sum_card_fiberwise (s := P) (t := pairs) (f := N)
    (fun u hu => mem_image_of_mem N hu)
  rw [sum_congr rfl hFib, sum_const, smul_eq_mul] at hCount
  change P.card = 6 at hP6
  have hPairs : pairs.card = 3 := by omega
  have hSize (F : Finset (Fin 67)) (hF : F ∈ pairs) : (id F).card = 2 := by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hF
    exact P_high_contacts_eq_two hu
  have hExt : exterior.card ≤ 6 := by
    have h := card_biUnion_le (s := pairs) (t := id)
    rw [sum_congr rfl hSize, sum_const, smul_eq_mul, hPairs] at h
    exact h
  have hUnion : (P ∪ exterior).card ≤ 12 := by
    have := card_union_le P exterior
    omega
  have hLeft : (H \ (P ∪ exterior)).Nonempty := by
    apply card_pos.mp
    have hPart := card_sdiff_add_card_inter H (P ∪ exterior)
    have hCap := card_le_card (inter_subset_right : H ∩ (P ∪ exterior) ⊆ P ∪ exterior)
    omega
  obtain ⟨z, hz⟩ := hLeft
  obtain ⟨hzH, hzOut⟩ := mem_sdiff.mp hz
  refine ⟨z, hzH, fun hzP => hzOut (mem_union_left _ hzP), ?_⟩
  intro v hv hzv
  have hvz : Bare G v z :=
    ⟨hzv.1.symm, fun ⟨w, hwv, hwz⟩ => hzv.2 ⟨w, hwz, hwv⟩⟩
  have hzExt : z ∈ exterior :=
    mem_biUnion.mpr ⟨N v, mem_image_of_mem N hv, mem_filter.mpr ⟨hzH, hvz⟩⟩
  exact hzOut (mem_union_right _ hzExt)

#print axioms six_P_edgeless_exists_unused_high

end Erdos151.Order67.ThirteenHighThirteen