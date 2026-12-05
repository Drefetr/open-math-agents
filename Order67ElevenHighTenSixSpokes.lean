import Order67ElevenHighElevenNoFourSpokeTen
import Order67ElevenHighElevenSevenExit

/-! Reuse the saturated ten-row profile to eliminate seven spokes at independence ten. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.ten_grade_nine_spokes_ne_six (c : Context G H)
    (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 15)
    (hNoSeven : ∀ v ∈ H, ∀ w ∈ H, spokes G H v = 7 → bareDegree G w = 9 → ¬ Bare G v w)
    {u : Fin 67} (hu : u ∈ H) (hu9 : bareDegree G u = 9) : spokes G H u ≠ 6 := by
  intro hu6
  have hGradeTen (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≠ 10 := by
    have := hGrade v hv
    omega
  have hNoTen (v : Fin 67) :
      (H.filter fun w => Bare G v w ∧ bareDegree G w = 10) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun w hw =>
      hGradeTen w (mem_filter.mp hw).1 (mem_filter.mp hw).2.2
  have hProfile (v : Fin 67) (hv : v ∈ H) (hv9 : bareDegree G v = 9)
      (hv6 : spokes G H v = 6) :=
    c.type_a_ten_profile_of_at_most_one_grade_ten_neighbor (by omega)
      (fun w hw => (hGrade w hw).trans (by decide)) hSpokes hSum
      (fun w hw hw10 => (hGradeTen w hw hw10).elim) hv hv9 hv6 (by simp [hNoTen])
  have hSymm {v w : Fin 67} (h : Bare G v w) : Bare G w v :=
    ⟨h.1.symm, fun ⟨z, hzw, hzv⟩ => h.2 ⟨z, hzv, hzw⟩⟩
  have hClosed (v : Fin 67) (hv : v ∈ H) (hv9 : bareDegree G v = 9)
      (hv6 : spokes G H v = 6) (w : Fin 67) (hw : w ∈ H) (hvw : Bare G v w) :
      bareDegree G w = 9 := by
    obtain ⟨I, _, _, _, hRetain, hTypes, _⟩ := hProfile v hv hv9 hv6
    rcases hTypes w (hRetain (mem_filter.mpr ⟨hw, hvw⟩)) with ⟨hw9, _⟩ | ⟨_, hw7⟩
    · exact hw9
    · exact (hNoSeven w hw v hv hw7 hv9 (hSymm hvw)).elim
  obtain ⟨I, hI, hI10, hJ5, _, hTypes, _, hC1, huI, hP, _⟩ := hProfile u hu hu9 hu6
  let S := I ∩ H
  let C := S.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
  have hC : C.card = 1 := hC1
  obtain ⟨v, hvC⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨hvS, hv8, hv7⟩ := mem_filter.mp hvC
  obtain ⟨hvI, hvH⟩ := mem_inter.mp hvS
  have hvPart := bare_grade_spoke_split (G := G) (H := H) v
  obtain ⟨w, hwBare⟩ := card_pos.mp (show 0 < (H.filter (Bare G v)).card by
    change 0 < bareContacts G H v
    omega)
  obtain ⟨hwH, hvw⟩ := mem_filter.mp hwBare
  have hwI : w ∉ I := fun h => hI hvI h hvw.1.ne hvw.1
  have hwu : w ≠ u := fun h => hNoSeven v hvH u hu hv7 hu9 (h ▸ hvw)
  have hw9 : bareDegree G w ≠ 9 := fun h => hNoSeven v hvH w hwH hv7 h hvw
  have hSub : S.filter (Bare G w) ⊆ C := by
    intro x hx
    obtain ⟨hxS, hwx⟩ := mem_filter.mp hx
    rcases hTypes x hxS with ⟨hx9, hx6⟩ | hxC
    · exact (hw9 (hClosed x (mem_inter.mp hxS).2 hx9 hx6 w hwH (hSymm hwx))).elim
    · exact mem_filter.mpr ⟨hxS, hxC⟩
  have hContact : bareContacts G S w ≤ 1 := (card_le_card hSub).trans_eq hC
  have hShort := single_le_sum (s := (H \ I).erase u) (f := fun z => 2 - bareContacts G S z)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hwu, mem_sdiff.mpr ⟨hwH, hwI⟩⟩)
  have hMark := c.marked_spoke_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
  change effective G I + bareContacts G (I \ H) u +
    (∑ z ∈ (H \ I).erase u, (2 - bareContacts G S z)) ≤
      5 * (I \ H).card + (∑ x ∈ S, spokes G H x) + 2 * (H \ I).card at hMark
  have hSpokeSum : (∑ x ∈ S, spokes G H x) = 31 := by
    calc
      _ = ∑ x ∈ S, (6 + if bareDegree G x = 8 ∧ spokes G H x = 7 then 1 else 0) := by
        apply sum_congr rfl
        intro x hx
        rcases hTypes x hx with ⟨hb, hc⟩ | ⟨hb, hc⟩ <;> simp [hb, hc]
      _ = 31 := by
        rw [sum_add_distrib, ← sum_filter]
        change S.card = 5 at hJ5
        change (∑ _x ∈ S, (6 : Nat)) + (∑ _x ∈ C, (1 : Nat)) = 31
        simp [hJ5, hC]
  have huPart := bare_grade_spoke_split (G := G) (H := H) u
  have hCut : bareContacts G S u ≤ bareContacts G H u :=
    card_le_card (filter_subset_filter _ inter_subset_right)
  have hQ := bareContacts_partition (G := G) (I := I) (H := H) u
  change bareContacts G (I \ H) u + bareContacts G S u = bareContacts G I u at hQ
  have hLowPart : (I \ H).card + S.card = I.card := card_sdiff_add_card_inter I H
  have hHighPart : (H \ I).card + S.card = 11 := c.high_partition I
  change S.card = 5 at hJ5
  have hFloor := c.local_rank_floor hI (ordinary_local_of_maximum_independent hI
    (hI10.trans hAlpha.symm)) (by omega) (by omega)
  simp [rankFloor, hI10] at hFloor
  omega

open Classical in
theorem Context.ten_spokes_at_most_six_of_grade_bounds (c : Context G H)
    (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 15)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    {u : Fin 67} (hu : u ∈ H) : spokes G H u ≤ 6 := by
  by_contra! hLarge
  have hu7 : spokes G H u = 7 := by have := hSpokes u hu; omega
  have hTenSpokes (v : Fin 67) (hv : v ∈ H) (hv10 : bareDegree G v = 10) :
      spokes G H v ≤ 3 := by have := hGrade v hv; omega
  have hNoTen : (H.filter fun v => bareDegree G v = 10) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun v hv => by
      obtain ⟨hvH, hv10⟩ := mem_filter.mp hv
      have := hGrade v hvH
      omega
  exact c.impossible_of_final_grade_bounds_of_indep_le_eleven (by omega) hSpokes
    (fun v hv => (hGrade v hv).trans (by decide)) hSum hTenSpokes (by simp [hNoTen]) hNoA
    ⟨u, hu, hu7⟩

#print axioms Context.ten_grade_nine_spokes_ne_six
#print axioms Context.ten_spokes_at_most_six_of_grade_bounds

end Erdos151.Order67.ElevenHighThirteen
