import Order67ThirteenHighTwelveElevenOne

/-! Maximum-set saturation around an (11,1) high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
/-- A maximum successor of the bare eleven-row of an (11,1) high retains
at least seven high bare neighbors of profile (8,7). -/
theorem rank_twelve_eleven_one_successor_has_seven_eight_seven_neighbors
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu1 : spokes G H u = 1)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hLost : ((bareRow G u) \ I).card ≤ 1) :
    7 ≤ (((bareRow G u ∩ I) ∩ H).filter (fun x => spokes G H x = 7)).card ∧
    ∀ x ∈ (((bareRow G u ∩ I) ∩ H).filter (fun x => spokes G H x = 7)),
      bareDegree G x = 8 := by
  let B := bareRow G u
  let S := B ∩ H
  let T := S ∩ I
  let P := T.filter (fun x => spokes G H x = 7)
  let D := T.filter (fun x => spokes G H x ≠ 7)
  have hS10 : S.card = 10 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at hCut
    omega
  change (B \ I).card ≤ 1 at hLost
  have hSLost : (S \ I).card ≤ 1 := by
    have hs : S \ I ⊆ B \ I := by
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).1, (mem_sdiff.mp hx).2⟩
    have h := card_le_card hs
    omega
  have hT9 : 9 ≤ T.card := by
    have h := card_sdiff_add_card_inter S I
    change (S \ I).card + T.card = S.card at h
    omega
  have hDelta := rank_twelve_maximum_selected_deficit_le_two c hH hAlpha hSpokes hI hI12
  have hEach : ∀ x ∈ D, 1 ≤ 7 - spokes G H x := by
    intro x hx
    have hxT := (mem_filter.mp hx).1
    have hxH : x ∈ H := (mem_inter.mp (mem_inter.mp hxT).1).2
    have hn := (mem_filter.mp hx).2
    have hs := hSpokes x hxH
    omega
  have hSum := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, mul_one] at hSum
  have hDSub : D ⊆ I ∩ H := by
    intro x hx
    have hxT := (mem_filter.mp hx).1
    have hxS := (mem_inter.mp hxT).1
    exact mem_inter.mpr ⟨(mem_inter.mp hxT).2, (mem_inter.mp hxS).2⟩
  have hSumSub := sum_le_sum_of_subset_of_nonneg (s := D) (t := I ∩ H)
    (f := fun x => 7 - spokes G H x) hDSub (fun _ _ _ => Nat.zero_le _)
  have hPart := card_filter_add_card_filter_not (s := T) (fun x => spokes G H x = 7)
  change P.card + D.card = T.card at hPart
  have hP7 : 7 ≤ P.card := by omega
  have hEq : ((B ∩ I) ∩ H).filter (fun x => spokes G H x = 7) = P := by
    ext x
    simp [P, T, S, and_assoc, and_comm, and_left_comm]
  rw [hEq]
  refine ⟨hP7, ?_⟩
  intro x hx
  have hxT := (mem_filter.mp hx).1
  have hxS := (mem_inter.mp hxT).1
  have hxB := (mem_inter.mp hxS).1
  have hxH := (mem_inter.mp hxS).2
  have hx7 := (mem_filter.mp hx).2
  have hux : Bare G u x := (mem_filter.mp hxB).2
  have hCap := rank_twelve_eleven_one_neighbor_grade_le_nine c hH hAlpha hSpokes huH hu11 hu1 hxH hux
  have hNo9 : bareDegree G x ≠ 9 := fun h9 =>
    rank_twelve_eleven_one_no_nine_seven_neighbor c hH hAlpha hSpokes huH hu11 hu1 hxH h9 hx7 hux
  have hHigh : 1 ≤ bareContacts G H x := by
    have hxu : Bare G x u := ⟨hux.1.symm, fun ⟨z, hxz, huz⟩ => hux.2 ⟨z, huz, hxz⟩⟩
    exact card_pos.mpr ⟨u, mem_filter.mpr ⟨huH, hxu⟩⟩
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  have hCut2 := (bare_row_cut (G := G) (H := H) x).2
  change (bareRow G x ∩ H).card + spokes G H x = bareDegree G x at hCut
  change (bareRow G x ∩ H).card = bareContacts G H x at hCut2
  omega

open Classical in
/-- If all selected highs are bare neighbors of an (11,1) hub, only the three
highs outside that bare row can receive selected-high contacts. -/
theorem rank_twelve_eleven_one_selected_row_effective_cap
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hu11 : bareDegree G u = 11) (hu1 : spokes G H u = 1)
    (hI : G.IsIndepSet I) (hSelected : I ∩ H ⊆ bareRow G u) :
    effective G I ≤ 5 * I.card + 2 * (I ∩ H).card + 6 := by
  let S := I ∩ H
  let Y := H \ I
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hWidth : (B ∩ H).card = 10 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
    omega
  have hOutside : (H \ B).card = 3 := by
    have h := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hWidth, hH] at h
    omega
  have hCap := effective_sum_le_capped_high_contacts (H := H) hI
  change effective G I ≤ (∑ x ∈ I \ H, bareDegree G x) +
    (∑ x ∈ S, spokes G H x) + ∑ y ∈ Y, min (bareContacts G S y) 2 at hCap
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hHigh := sum_le_sum (s := S) (fun x hx => hSpokes x (mem_inter.mp hx).2)
  rw [sum_const, smul_eq_mul] at hHigh
  have hAt (y : Fin 67) (hy : y ∈ Y) :
      min (bareContacts G S y) 2 ≤ if y ∈ H \ B then 2 else 0 := by
    by_cases hyOut : y ∈ H \ B
    · simp [hyOut]
    · have hyB : y ∈ B := by
        by_contra hyB
        exact hyOut (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, hyB⟩)
      have hZero : bareContacts G S y = 0 := by
        unfold bareContacts
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hxS := (mem_filter.mp hx).1
        have hyx := (mem_filter.mp hx).2.1
        exact hB hyB (hSelected hxS) hyx.ne hyx
      simp [hyOut, hZero]
  have hSum := sum_le_sum hAt
  rw [← sum_filter, sum_const, smul_eq_mul] at hSum
  have hCard : (Y.filter fun y => y ∈ H \ B).card ≤ 3 := by
    have h := card_le_card (show Y.filter (fun y => y ∈ H \ B) ⊆ H \ B from
      fun y hy => (mem_filter.mp hy).2)
    omega
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  change effective G I ≤ 5 * I.card + 2 * S.card + 6
  omega

open Classical in
/-- A local independent eleven with at most six highs cannot select highs only
from the bare row of an (11,1) hub. -/
theorem rank_twelve_eleven_one_no_local_eleven_width_six_from_row
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hu11 : bareDegree G u = 11) (hu1 : spokes G H u = 1)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card ≤ 6) (hSelected : I ∩ H ⊆ bareRow G u) : False := by
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hCap := rank_twelve_eleven_one_selected_row_effective_cap c hH hSpokes hu11 hu1 hI hSelected
  omega

open Classical in
/-- If an independent set selects a high outside the (11,1) hub's bare row,
all selected high vertices inside that row have grade at most eight. -/
theorem rank_twelve_eleven_one_row_grade_le_eight_with_external_high
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u q x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu1 : spokes G H u = 1)
    (hI : G.IsIndepSet I) (hqI : q ∈ I) (hqH : q ∈ H) (hqB : q ∉ bareRow G u)
    (hxI : x ∈ I) (hxH : x ∈ H) (hux : Bare G u x) : bareDegree G x ≤ 8 := by
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hxB : x ∈ B := mem_filter.mpr ⟨mem_univ _, hux⟩
  have hWidth : (B ∩ H).card = 10 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
    omega
  have hOutside : (H \ B).card = 3 := by
    have h := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hWidth, hH] at h
    omega
  have hqOutside : q ∈ H \ B := mem_sdiff.mpr ⟨hqH, hqB⟩
  have hSub : H.filter (Bare G x) ⊆ (H \ B).erase q := by
    intro y hy
    have hyH := (mem_filter.mp hy).1
    have hxy := (mem_filter.mp hy).2.1
    have hyB : y ∉ B := fun hyB => hB hxB hyB hxy.ne hxy
    have hyq : y ≠ q := by
      intro he
      subst y
      exact hI hxI hqI hxy.ne hxy
    exact mem_erase.mpr ⟨hyq, mem_sdiff.mpr ⟨hyH, hyB⟩⟩
  have hHigh := card_le_card hSub
  change bareContacts G H x ≤ ((H \ B).erase q).card at hHigh
  rw [card_erase_of_mem hqOutside, hOutside] at hHigh
  have hCap := rank_twelve_eleven_one_neighbor_grade_le_nine c hH hAlpha hSpokes huH hu11 hu1 hxH hux
  by_contra! h
  have hx9 : bareDegree G x = 9 := by omega
  have hProfile := rank_twelve_eleven_one_grade_nine_neighbor_profile c hH hAlpha hSpokes
    huH hu11 hu1 hxH hux hx9
  omega

open Classical in
/-- With exactly one selected high outside the hub's bare row, and the hub
omitted, the raw bare-degree sum is at most 5n+3t+3. -/
theorem rank_twelve_eleven_one_single_external_raw_cap
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu1 : spokes G H u = 1)
    (hI : G.IsIndepSet I) (huI : u ∉ I) (hqI : q ∈ I) (hqH : q ∈ H)
    (hqB : q ∉ bareRow G u)
    (hOther : ∀ x ∈ I ∩ H, x ≠ q → x ∈ bareRow G u) :
    (∑ x ∈ I, bareDegree G x) ≤ 5 * I.card + 3 * (I ∩ H).card + 3 := by
  let S := I ∩ H
  have hqS : q ∈ S := mem_inter.mpr ⟨hqI, hqH⟩
  have hEach : ∀ x ∈ S, bareDegree G x ≤ 8 + (if x = q then 3 else 0) := by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    by_cases hxq : x = q
    · subst x
      have hb := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hqH
      simp only [ite_true]
      omega
    · have hxB := hOther x hx hxq
      have hux : Bare G u x := (mem_filter.mp hxB).2
      have h := rank_twelve_eleven_one_row_grade_le_eight_with_external_high c hH hAlpha hSpokes
        huH hu11 hu1 hI hqI hqH hqB (mem_inter.mp hx).1 hxH hux
      simp only [if_neg hxq, add_zero]
      exact h
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hHigh
  have hIte : (∑ x ∈ S, (if x = q then 3 else 0 : ℕ)) = 3 := by simp [hqS]
  rw [hIte] at hHigh
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hPart
  change (∑ x ∈ I, bareDegree G x) ≤ 5 * I.card + 3 * S.card + 3
  omega

open Classical in
/-- A width-six eleven retaining five bare contacts cannot select exactly one
high outside the (11,1) hub's bare row if that high is not the hub. -/
theorem rank_twelve_eleven_one_no_eleven_width_six_single_external
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u q v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu1 : spokes G H u = 1)
    (hvH : v ∈ H) (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card ≤ 6) (huI : u ∉ I) (hqI : q ∈ I) (hqH : q ∈ H)
    (hqB : q ∉ bareRow G u)
    (hOther : ∀ x ∈ I ∩ H, x ≠ q → x ∈ bareRow G u)
    (hRet : 5 ≤ bareContacts G (I \ H) v) : False := by
  have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hLocal : OrdinaryLocal G I := retained_contacts_local_of_successor_cap hvH hI (k := 2) (by omega)
    (fun J hJ hJsize hvJ => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hJ (by omega) hvJ)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hRawCap := rank_twelve_eleven_one_single_external_raw_cap c hH hAlpha hSpokes huH hu11 hu1
    hI huI hqI hqH hqB hOther
  have hContacts := bareContacts_partition (I := I) (H := H) (G := G) v
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  omega

open Classical in
/-- A narrow eleven retaining five low contacts is impossible if it selects an
external high and all selected external highs have grade at most nine. -/
theorem rank_twelve_eleven_one_no_narrow_eleven_low_external_grades
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u q v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu1 : spokes G H u = 1)
    (hvH : v ∈ H) (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card ≤ 6) (huI : u ∉ I) (hqI : q ∈ I) (hqH : q ∈ H)
    (hqB : q ∉ bareRow G u)
    (hGrade : ∀ x ∈ I ∩ H, x ∉ bareRow G u → bareDegree G x ≤ 9)
    (hRet : 5 ≤ bareContacts G (I \ H) v) : False := by
  let S := I ∩ H
  let B := bareRow G u
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hWidthB : (B ∩ H).card = 10 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
    omega
  have hOutside : (H \ B).card = 3 := by
    have h := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hWidthB, hH] at h
    omega
  have hExt : (S.filter (· ∉ B)).card ≤ 2 := by
    have hSub : S.filter (· ∉ B) ⊆ (H \ B).erase u := by
      intro x hx
      have hxS := (mem_filter.mp hx).1
      have hxB := (mem_filter.mp hx).2
      have hxu : x ≠ u := fun e => huI (e ▸ (mem_inter.mp hxS).1)
      exact mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨(mem_inter.mp hxS).2, hxB⟩⟩
    have h := card_le_card hSub
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside] at h
    omega
  have hEach : ∀ x ∈ S, bareDegree G x ≤ 8 + (if x ∉ B then 1 else 0) := by
    intro x hx
    by_cases hxB : x ∈ B
    · have hux : Bare G u x := (mem_filter.mp hxB).2
      have hb := rank_twelve_eleven_one_row_grade_le_eight_with_external_high c hH hAlpha hSpokes
        huH hu11 hu1 hI hqI hqH hqB (mem_inter.mp hx).1 (mem_inter.mp hx).2 hux
      simp only [not_false_eq_true, not_true_eq_false, hxB, ite_false, add_zero]
      exact hb
    · have hb := hGrade x hx hxB
      simp only [hxB, not_false_eq_true, ite_true]
      exact hb
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hHigh
  simp only [sum_const, smul_eq_mul, mul_one] at hHigh
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hPart
  have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hLocal : OrdinaryLocal G I := retained_contacts_local_of_successor_cap hvH hI (k := 2) (by omega)
    (fun J hJ hJsize hvJ => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hJ (by omega) hvJ)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hContacts := bareContacts_partition (I := I) (H := H) (G := G) v
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  change S.card ≤ 6 at hWidth
  rw [hI11] at hCards
  omega

open Classical in
/-- Every width-six eleven retaining five low contacts must select an external
high of grade at least ten. -/
theorem rank_twelve_eleven_one_narrow_eleven_forces_external_ten
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu1 : spokes G H u = 1)
    (hvH : v ∈ H) (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card ≤ 6) (hRet : 5 ≤ bareContacts G (I \ H) v) :
    ∃ q ∈ I ∩ H, q ∉ bareRow G u ∧ 10 ≤ bareDegree G q := by
  by_contra! hNone
  have huI : u ∉ I := rank_twelve_eleven_retaining_five_omits_eleven_one
    c hH hAlpha hSpokes huH hu1 hvH hI hI11 hRet
  have hSome : ∃ q ∈ I ∩ H, q ∉ bareRow G u := by
    by_contra! hn
    have hSelected : I ∩ H ⊆ bareRow G u := by
      intro x hx
      exact hn x hx
    have hLocal : OrdinaryLocal G I := retained_contacts_local_of_successor_cap hvH hI (k := 2) (by omega)
      (fun J hJ hJsize hvJ => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hJ (by omega) hvJ)
    exact rank_twelve_eleven_one_no_local_eleven_width_six_from_row c hH hSpokes hu11 hu1
      hI hLocal hI11 hWidth hSelected
  obtain ⟨q, hq, hqB⟩ := hSome
  have hGrade : ∀ x ∈ I ∩ H, x ∉ bareRow G u → bareDegree G x ≤ 9 := by
    intro x hx hxB
    have h := hNone x hx hxB
    omega
  exact rank_twelve_eleven_one_no_narrow_eleven_low_external_grades c hH hAlpha hSpokes huH hu11 hu1
    hvH hI hI11 hWidth huI (mem_inter.mp hq).1 (mem_inter.mp hq).2 hqB hGrade hRet

#print axioms rank_twelve_eleven_one_narrow_eleven_forces_external_ten
#print axioms rank_twelve_eleven_one_no_narrow_eleven_low_external_grades
#print axioms rank_twelve_eleven_one_single_external_raw_cap
#print axioms rank_twelve_eleven_one_no_eleven_width_six_single_external
#print axioms rank_twelve_eleven_one_row_grade_le_eight_with_external_high
#print axioms rank_twelve_eleven_one_selected_row_effective_cap
#print axioms rank_twelve_eleven_one_no_local_eleven_width_six_from_row
#print axioms rank_twelve_eleven_one_successor_has_seven_eight_seven_neighbors
end Erdos151.Order67
