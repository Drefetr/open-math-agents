import Order67ElevenHighTwelveAfterEight
import Order67ElevenHighTwelveIsolatedRows
import Order67ElevenHighTwelveLargeEightIsolation
import Order67ElevenHighTwelveSevenFiberExit

/-! Purity at a seven-point family of isolated eight-spoke highs. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.twelve_eight_spokes_no_high_of_many (c : Context G H)
    (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hGrade : ∀ v ∈ H, spokes G H v = 8 → bareDegree G v ≤ 9)
    (hMany : 7 ≤ (H.filter fun v => spokes G H v = 8).card)
    {u w : Fin 67} (hu : u ∈ H) (hw : w ∈ H) (hu8 : spokes G H u = 8) :
    ¬ G.Adj u w := by
  intro huw
  have hNoMixed (x : Fin 67) (hx : x ∈ H) (hx8 : spokes G H x = 8)
      (y : Fin 67) (hy : y ∈ H) (hxy : G.Adj x y) : spokes G H y = 8 := by
    obtain ⟨J, _, _, _, hAll, hyJ, _⟩ :=
      c.twelve_eight_spoke_neighbor_profile hAlpha hSpokes hGrade hMany hx hy hx8 hxy
    exact hAll y (mem_inter.mpr ⟨hyJ, hy⟩)
  obtain ⟨I, hI, hI12, hS7, hAll, hwI, hA8⟩ :=
    c.twelve_eight_spoke_neighbor_profile hAlpha hSpokes hGrade hMany hu hw hu8 huw
  have huI : u ∉ I := fun h => hI h hwI huw.ne huw
  let A := H.filter fun v => spokes G H v = 8
  let S := I ∩ H
  have huA : u ∈ A := mem_filter.mpr ⟨hu, hu8⟩
  have hSA : S ⊆ A.erase u := by
    intro x hx
    obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
    exact mem_erase.mpr ⟨fun h => huI (h ▸ hxI), mem_filter.mpr ⟨hxH, hAll x hx⟩⟩
  have hEq : S = A.erase u := by
    apply eq_of_subset_of_card_le hSA
    rw [card_erase_of_mem huA]
    change A.card = 8 at hA8
    change S.card = 7 at hS7
    omega
  have hHighSum : (∑ x ∈ S, spokes G H x) = 56 := by
    calc
      _ = ∑ _x ∈ S, (8 : Nat) := sum_congr rfl hAll
      _ = 56 := by rw [sum_const, smul_eq_mul]; change S.card = 7 at hS7; omega
  have hEach (y : Fin 67) (hy : y ∈ H \ I) :
      min (bareContacts G S y) 2 ≤ if y = u then 1 else 0 := by
    obtain ⟨hyH, hyI⟩ := mem_sdiff.mp hy
    by_cases hEqU : y = u
    · subst y
      have hPart := bare_grade_spoke_split (G := G) (H := H) u
      have hHi := hGrade u hu hu8
      have hCut : bareContacts G S u ≤ bareContacts G H u :=
        card_le_card (filter_subset_filter _ inter_subset_right)
      have hMin : min (bareContacts G S u) 2 ≤ 1 := by omega
      split
      · exact hMin
      · rename_i hNe
        exact (hNe rfl).elim
    · have hy8 : spokes G H y ≠ 8 := by
        intro h8
        have hyS : y ∈ S := by
          rw [hEq]
          exact mem_erase.mpr ⟨hEqU, mem_filter.mpr ⟨hyH, h8⟩⟩
        exact hyI (mem_inter.mp hyS).1
      have hEmpty : S.filter (Bare G y) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hxS, hyx⟩ := mem_filter.mp hx
        exact hy8 (hNoMixed x (mem_inter.mp hxS).2 (hAll x hxS) y hyH hyx.1.symm)
      simp [bareContacts, hEmpty, hEqU]
  have hCross : (∑ y ∈ H \ I, min (bareContacts G S y) 2) ≤ 1 := by
    have h := sum_le_sum (s := H \ I) hEach
    simpa [mem_sdiff, hu, huI] using h
  have hCap := effective_sum_le_capped_high_contacts (H := H) hI
  change effective G I ≤ (∑ v ∈ I \ H, bareDegree G v) +
    (∑ x ∈ S, spokes G H x) + ∑ y ∈ H \ I, min (bareContacts G S y) 2 at hCap
  have hLow := c.low_raw_cap (J := I \ H)
    (fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩)
  have hPart := card_sdiff_add_card_inter I H
  have hFloor := c.local_rank_floor hI (ordinary_local_of_maximum_independent hI
    (hI12.trans hAlpha.symm)) (by omega) (by omega)
  simp [rankFloor, hI12] at hFloor
  omega

#print axioms Context.twelve_eight_spokes_no_high_of_many

open Classical in
theorem Context.twelve_eight_spoke_pure_of_seven_isolated (c : Context G H)
    (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hIsolated : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ G.Adj v w)
    (hCount : (H.filter fun v => spokes G H v = 8).card = 7)
    {u z : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (huz : G.Adj u z) :
    Bare G u z := by
  by_contra hNotBare
  have hzL : z ∈ lows H := mem_sdiff.mpr ⟨mem_univ _, fun hz =>
    hIsolated u hu hu8 z hz huz⟩
  let C := (lows H).filter (Bare G u)
  have hC8 : C.card = 8 := hu8
  have hCL : C ⊆ lows H := filter_subset _ _
  have hzC : z ∉ C := fun hz => hNotBare (mem_filter.mp hz).2
  have hC := bareNeighbors_independent G (lows H) u
  let J := insert z C
  have hJL : J ⊆ lows H := insert_subset hzL hCL
  have hJ9 : J.card = 9 := by
    change (insert z C).card = 9
    rw [card_insert_of_notMem hzC, hC8]
  have hJ : G.IsIndepSet J := indep_insert_of_misses hC fun v hv hzv =>
    (mem_filter.mp hv).2.2 ⟨z, huz.symm, hzv⟩
  have hJH := low_inter_empty hJL
  have hQ : C ⊆ (J \ H).filter (Bare G u) := by
    intro v hv
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem hv, (mem_sdiff.mp (hCL hv)).2⟩,
      (mem_filter.mp hv).2⟩
  have hRetain := card_le_card hQ
  change C.card ≤ bareContacts G (J \ H) u at hRetain
  exact c.twelve_no_near_row_of_seven_isolated hAlpha hSpokes
    (fun v hv hv8 w hw hBare => hIsolated v hv hv8 w hw hBare.1) hCount hu hu8 hJ
    (by omega) (by simp [hJH]) (by omega)

#print axioms Context.twelve_eight_spoke_pure_of_seven_isolated

open Classical in
theorem Context.twelve_impossible_of_at_least_seven_eight_spoke_highs
    (c : Context G H) (hAlpha : G.indepNum = 12)
    (hMany : 7 ≤ (H.filter fun v => spokes G H v = 8).card) : False := by
  let A := H.filter fun v => spokes G H v = 8
  change 7 ≤ A.card at hMany
  have hSpokes (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 8 :=
    c.twelve_spokes_eight hAlpha hv
  have hGrade (v : Fin 67) (hv : v ∈ H) (hv8 : spokes G H v = 8) : bareDegree G v ≤ 9 := by
    have := c.twelve_grade_add_spokes_le_seventeen_of_eight_bound hAlpha hSpokes hv
    omega
  have hIsolated (v : Fin 67) (hv : v ∈ H) (hv8 : spokes G H v = 8)
      (w : Fin 67) (hw : w ∈ H) : ¬ G.Adj v w :=
    c.twelve_eight_spokes_no_high_of_many hAlpha hSpokes hGrade hMany hv hw hv8
  have hBareIsolated (v : Fin 67) (hv : v ∈ H) (hv8 : spokes G H v = 8)
      (w : Fin 67) (hw : w ∈ H) : ¬ Bare G v w :=
    fun hEdge => hIsolated v hv hv8 w hw hEdge.1
  by_cases hEight : 8 ≤ A.card
  · exact c.twelve_impossible_of_at_least_eight_isolated_eight_spoke_highs hAlpha hSpokes
      hBareIsolated hEight
  have hSeven : A.card = 7 := by omega
  obtain ⟨u, huA⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨hu, hu8⟩ := mem_filter.mp huA
  have hPure (v : Fin 67) (hv : v ∈ H) (hv8 : spokes G H v = 8)
      (x : Fin 67) (_ : x ∈ lows H) (hx : G.Adj v x) : Bare G v x :=
    c.twelve_eight_spoke_pure_of_seven_isolated hAlpha hSpokes hIsolated hSeven hv hv8 hx
  have hCut (J : Finset (Fin 67)) :
      ((lows H).filter (Bare G u)) ∩ J ⊆ (J \ H).filter (Bare G u) := by
    intro v hv
    obtain ⟨hvC, hvJ⟩ := mem_inter.mp hv
    obtain ⟨hvL, hvBare⟩ := mem_filter.mp hvC
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvJ, (mem_sdiff.mp hvL).2⟩, hvBare⟩
  apply c.twelve_seven_eight_spokes_private_fiber_impossible hSeven hIsolated hPure hu hu8
  · intro J hJ hRank hWidth hRetain
    have hContacts := card_le_card (hCut J)
    change _ ≤ bareContacts G (J \ H) u at hContacts
    exact c.twelve_no_near_row_of_seven_isolated hAlpha hSpokes hBareIsolated hSeven
      hu hu8 hJ (by omega) (by omega) (by omega)
  · intro J hJ hRank hWidth hRetain
    have hContacts := card_le_card (hCut J)
    change _ ≤ bareContacts G (J \ H) u at hContacts
    exact c.twelve_no_near_row_of_seven_isolated hAlpha hSpokes hBareIsolated hSeven
      hu hu8 hJ (by omega) (by omega) (by omega)

#print axioms Context.twelve_impossible_of_at_least_seven_eight_spoke_highs

end Erdos151.Order67.ElevenHighThirteen
