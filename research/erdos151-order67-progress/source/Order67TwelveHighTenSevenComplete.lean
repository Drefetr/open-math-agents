import Order67TwelveHighTenSevenImpure
import Order67TwelveHighTenSevenMate

/-! A seven-spoke high excludes all grade-ten vertices at independence ten. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh
open TwelveHighUpper (low_contacts_drop_at_most_one omitted_of_positive_low_contacts)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem ten_twelve_high_pure_mate_impossible
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ w ∉ H, bareDegree G w ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7)
    {s u v : Fin 67} (hs : s ∈ H) (hu : u ∈ H) (hv : v ∈ H)
    (hv7 : spokes G H v = 7) (hvs : Bare G v s) (hsu : Bare G s u)
    (hs6 : spokes G H s = 6) (hu4 : spokes G H u ≤ 4)
    (hUnique : ∀ w ∈ H, spokes G H w = 7 → w = v)
    (hPure : ∀ w, G.Adj s w → Bare G s w) : False := by
  let C := (lows H).filter (Bare G v)
  let A := insert s C
  have hC7 : C.card = 7 := hv7
  have hCL : C ⊆ lows H := filter_subset _ _
  have hsC : s ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 hs
  have hA8 : A.card = 8 := by
    change (insert s C).card = 8
    rw [card_insert_of_notMem hsC, hC7]
  have hOld (w : Fin 67) (hw : w ∈ A) : Bare G v w := by
    rcases mem_insert.mp hw with rfl | hwC
    · exact hvs
    · exact (mem_filter.mp hwC).2
  have hASub : A ⊆ univ.filter (Bare G v) := fun w hw =>
    mem_filter.mpr ⟨mem_univ w, hOld w hw⟩
  have hA : G.IsIndepSet A := (bareNeighbors_independent G univ v).mono (coe_subset.mpr hASub)
  obtain ⟨_, x, hxH, y, hyH, hxy, _, _, hx, hy, hCover⟩ :=
    (ten_twelve_high_seven_spoke_pure_mate_profile hG hNo14 hAlpha hLowGrade hH
      hSpokes hv hs hv7 hvs hPure).2 hs6
  have huNe : u ≠ v := by
    intro h
    subst u
    omega
  have huPair : u = x ∨ u = y := by
    rcases hCover u hu hsu with h | h
    · exact (huNe h).elim
    · exact h
  have hMiss : ¬ G.Adj x y := fun hEdge =>
    (hPure x hx.2.1.symm).2 ⟨y, hy.2.1, hEdge.symm⟩
  let J := insert x (insert y (A.erase s))
  obtain ⟨hJ, hSize⟩ := swap_two hA (show s ∈ A from mem_insert_self _ _) hx hy hxy hMiss
  change G.IsIndepSet J at hJ
  change J.card = A.card + 1 at hSize
  have hJ9 : J.card = 9 := by omega
  have hErase : A.erase s = C := erase_insert hsC
  have hJSub : J ∩ H ⊆ {x, y} := by
    intro w hw
    obtain ⟨hwJ, hwH⟩ := mem_inter.mp hw
    rcases mem_insert.mp hwJ with rfl | hwJ
    · exact mem_insert_self _ _
    rcases mem_insert.mp hwJ with rfl | hwA
    · exact mem_insert_of_mem (mem_singleton_self _)
    · have hwC : w ∈ C := hErase ▸ hwA
      exact ((mem_sdiff.mp (hCL hwC)).2 hwH).elim
  have hJWidth : (J ∩ H).card ≤ 2 := by simpa [hxy] using card_le_card hJSub
  have hCSub : C ⊆ (J \ H).filter (Bare G v) := by
    intro w hw
    have hwA : w ∈ A.erase s := hErase.symm ▸ hw
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hwA),
      (mem_sdiff.mp (hCL hw)).2⟩, hOld w (mem_insert_of_mem hw)⟩
  have hQJ : 7 ≤ bareContacts G (J \ H) v := by
    rw [← hC7]
    exact card_le_card hCSub
  have hvJ := omitted_of_positive_low_contacts hJ
    (by omega : 0 < bareContacts G (J \ H) v)
  have hNotLocal : ¬ OrdinaryLocal G J := by
    intro hLoc
    have hFloor : 52 ≤ effective G J := effective_floor_at_local_nine hG hNo14 hJ hLoc hJ9
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ w ∈ J, bareDegree G w) = effective G J + _ at hRaw
    have hCap := ten_bare_sum_cap_of_low_grades hAlpha hLowGrade J
    have hCharge := single_le_sum (s := univ \ J) (f := fun w => bareContacts G J w - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvJ⟩)
    have hSplit := bareContacts_partition (I := J) (H := H) (G := G) v
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hJ hNotLocal
  have hI10 : I.card = 10 := by rw [hStep.size, hJ9]
  have hLoss := low_contacts_drop_at_most_one (H := H) v hStep
  have hQI : 6 ≤ bareContacts G (I \ H) v := by omega
  have hvI := omitted_of_positive_low_contacts hI
    (by omega : 0 < bareContacts G (I \ H) v)
  have hWidth : 4 ≤ (I ∩ H).card := by
    by_contra! hSmall
    exact ten_no_width_three_retaining_five_lows hG hNo14 hAlpha hLowGrade (u := v)
      hI hI10 (by omega) (by omega)
  have hChain : EnlargementChain J I 1 := .step hStep.size hStep.lost (.refl I)
  have hCount := enlargement_chain_high_count (H := H) hChain
  have hI4 : (I ∩ H).card = 4 := by omega
  have hKeep : ((J ∩ H) \ I).card = 0 := by omega
  have hKeepHigh : J ∩ H ⊆ I := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hKeep)
  have huJ : u ∈ J ∩ H := by
    refine mem_inter.mpr ⟨?_, hu⟩
    rcases huPair with rfl | rfl
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_self _ _)
  have huI : u ∈ I ∩ H := mem_inter.mpr ⟨hKeepHigh huJ, hu⟩
  have hEach (w : Fin 67) (hw : w ∈ I ∩ H) :
      2 + (if w = u then 2 else 0) ≤ 8 - spokes G H w := by
    by_cases hwu : w = u
    · subst w
      simp only [if_true]
      omega
    · have hwH := (mem_inter.mp hw).2
      have hCap := hSpokes w hwH
      have hNe : spokes G H w ≠ 7 := fun h => hvI (hUnique w hwH h ▸ (mem_inter.mp hw).1)
      simp only [hwu, if_false, add_zero]
      omega
  have hSum := sum_le_sum (s := I ∩ H) hEach
  simp only [sum_add_distrib, sum_const, smul_eq_mul, hI4] at hSum
  have hIndicator : (∑ w ∈ I ∩ H, if w = u then (2 : Nat) else 0) = 2 := by simp [huI]
  rw [hIndicator] at hSum
  have hMarked :=
    ten_twelve_high_marked_spoke_deficit_bound hG hNo14 hAlpha hLowGrade hH
      hI hI10 (mem_sdiff.mpr ⟨hv, hvI⟩)
  omega

open Classical in
theorem ten_twelve_high_no_grade_ten_if_seven_spokes
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ w ∉ H, bareDegree G w ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7)
    {v : Fin 67} (hv : v ∈ H) (hv7 : spokes G H v = 7) :
    ∀ u, bareDegree G u ≤ 9 := by
  intro u
  by_contra! hLarge
  have hCap := (bare_degree_le_independence_number G u).trans hAlpha.le
  have hu10 : bareDegree G u = 10 := by omega
  have hu : u ∈ H := by
    by_contra huLow
    have hLow := hLowGrade u huLow
    omega
  obtain ⟨hUnique, hSix, hOne, _, hu4⟩ :=
    ten_twelve_high_grade_ten_profile_if_seven_spokes hG hNo14 hAlpha hLowGrade hH
      hSpokes hu hu10 hv hv7
  let S := (univ.filter (Bare G u)) ∩ H
  change bareContacts G S v = 1 at hOne
  obtain ⟨s, hsV⟩ := card_pos.mp (show 0 < (S.filter (Bare G v)).card by
    change 0 < bareContacts G S v
    omega)
  obtain ⟨hsS, hvs⟩ := mem_filter.mp hsV
  have hsH := (mem_inter.mp hsS).2
  have hs6 := hSix s hsS
  have hus := (mem_filter.mp (mem_inter.mp hsS).1).2
  have hsu : Bare G s u :=
    ⟨hus.1.symm, fun ⟨w, hws, hwu⟩ => hus.2 ⟨w, hwu, hws⟩⟩
  have hsv : Bare G s v :=
    ⟨hvs.1.symm, fun ⟨w, hws, hwv⟩ => hvs.2 ⟨w, hwv, hws⟩⟩
  by_cases hsPure : ∀ w, G.Adj s w → Bare G s w
  · exact ten_twelve_high_pure_mate_impossible hG hNo14 hAlpha hLowGrade hH hSpokes
      hsH hu hv hv7 hvs hsu hs6 hu4 hUnique hsPure
  · have hsTop := (bare_degree_le_independence_number G s).trans hAlpha.le
    have hsNotTen : bareDegree G s ≠ 10 := by
      intro hTen
      have hSpokeCap := ten_grade_ten_spokes_le_five_of_low_grades hG hNo14 hAlpha hLowGrade hTen
      omega
    have hsNotNine : bareDegree G s ≠ 9 := fun hNine => hsPure (fun _ h =>
      ten_grade_nine_six_spoke_neighbors_bare_of_twelve_highs
        hG hNo14 hAlpha hLowGrade hH hsH hNine hs6 h)
    have huv : u ≠ v := by
      intro h
      subst u
      omega
    have hPair : ({u, v} : Finset (Fin 67)) ⊆ H.filter (Bare G s) :=
      insert_subset (mem_filter.mpr ⟨hu, hsu⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv, hsv⟩))
    have hCount : 2 ≤ bareContacts G H s := by
      change 2 ≤ (H.filter (Bare G s)).card
      simpa [huv] using card_le_card hPair
    have hCut := bareContacts_partition (G := G) (I := univ) (H := H) s
    rw [univ_inter] at hCut
    change spokes G H s + bareContacts G H s = bareDegree G s at hCut
    have hs8 : bareDegree G s = 8 := by omega
    exact ten_twelve_high_impure_mate_impossible hG hNo14 hAlpha hLowGrade hH hSpokes
      hsH hu hv hs8 hs6 hu10 hv7 hsu hsv hsPure

#print axioms ten_twelve_high_no_grade_ten_if_seven_spokes

end
end Erdos151.Order67.ElevenHighThirteen
