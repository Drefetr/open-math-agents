import Order67ThirteenHighTwelveElevenOneExternal

/-! Near-ten obstructions for the rank-twelve (11,1) branch. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow spokeDeficit markedShortage)
open TwelveHighUpper (low_contacts_drop_at_most_one)

open Classical in
/-- A ten with at most four highs retaining six low contacts must be local in
the presence of an (11,1) hub. -/
theorem rank_twelve_eleven_one_ten_width_four_retaining_six_local
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu1 : spokes G H u = 1)
    (hvH : v ∈ H) (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 4) (hRet : 6 ≤ bareContacts G (I \ H) v) : OrdinaryLocal G I := by
  by_contra hNot
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
  have hJ11 : J.card = 11 := by rw [hStep.size, hI10]
  have hDrop := low_contacts_drop_at_most_one (H := H) v hStep
  have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
  have hWidthJ := enlargement_chain_high_count (H := H) hChain
  exact rank_twelve_eleven_one_no_eleven_width_six_retaining_five c hH hAlpha hSpokes
    huH hu11 hu1 hvH hJ hJ11 (by omega) (by omega)

open Classical in
/-- A narrow ten retaining six low and eight total contacts cannot contain
an (11,1) hub. -/
theorem rank_twelve_eleven_one_no_ten_width_four_retaining_six_with_hub
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu1 : spokes G H u = 1)
    (hvH : v ∈ H) (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 4) (huI : u ∈ I)
    (hRet : 6 ≤ bareContacts G (I \ H) v) (hTotal : 8 ≤ bareContacts G I v) : False := by
  have hLocal := rank_twelve_eleven_one_ten_width_four_retaining_six_local c hH hAlpha hSpokes
    huH hu11 hu1 hvH hI hI10 hWidth hRet
  have hWidth3 := rank_twelve_eleven_one_containing_set_width_le_three hH huH hu11 hu1 hI huI
  exact rank_twelve_no_local_ten_three_highs_six_low_eight_total c hH hAlpha hSpokes
    hvH hI hLocal hI10 hWidth3 hRet hTotal

open Classical in
/-- A narrow ten retaining eight total contacts cannot have all selected high
grades at most nine. -/
theorem rank_twelve_eleven_one_no_ten_width_four_retaining_eight_with_low_grades
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu1 : spokes G H u = 1)
    (hvH : v ∈ H) (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 4) (hRet : 6 ≤ bareContacts G (I \ H) v)
    (hTotal : 8 ≤ bareContacts G I v)
    (hGrade : ∀ x ∈ I ∩ H, bareDegree G x ≤ 9) : False := by
  have hLocal := rank_twelve_eleven_one_ten_width_four_retaining_six_local c hH hAlpha hSpokes
    huH hu11 hu1 hvH hI hI10 hWidth hRet
  have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := I) (r := 9) hGrade
  have hCards := card_sdiff_add_card_inter I H
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  omega

open Classical in
/-- A narrow ten retaining eight total contacts cannot select exactly one
non-hub high outside the hub's bare row. -/
theorem rank_twelve_eleven_one_no_ten_width_four_single_external
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u q v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu1 : spokes G H u = 1)
    (hvH : v ∈ H) (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 4) (huI : u ∉ I) (hqI : q ∈ I) (hqH : q ∈ H)
    (hqB : q ∉ bareRow G u)
    (hOther : ∀ x ∈ I ∩ H, x ≠ q → x ∈ bareRow G u)
    (hRet : 6 ≤ bareContacts G (I \ H) v) (hTotal : 8 ≤ bareContacts G I v) : False := by
  have hLocal := rank_twelve_eleven_one_ten_width_four_retaining_six_local c hH hAlpha hSpokes
    huH hu11 hu1 hvH hI hI10 hWidth hRet
  have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hUpper := rank_twelve_eleven_one_single_external_raw_cap c hH hAlpha hSpokes huH hu11 hu1
    hI huI hqI hqH hqB hOther
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  omega

open Classical in
/-- An external grade-eleven high with four low spokes has a high bare
neighbor outside the (11,1) hub's bare row. -/
theorem rank_twelve_eleven_one_external_eleven_four_requires_external_neighbor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu1 : spokes G H u = 1)
    (hqH : q ∈ H) (hqu : q ≠ u) (hqB : q ∉ bareRow G u)
    (hq11 : bareDegree G q = 11) (hqLow : 4 ≤ spokes G H q)
    (hSelected : bareRow G q ∩ H ⊆ bareRow G u) : False := by
  let C := bareRow G q
  let S := C ∩ H
  have hC : G.IsIndepSet C := TwelveHighUpper.bare_row_independent q
  have hC11 : C.card = 11 := (TwelveHighUpper.bare_row_card q).trans hq11
  have hqC : q ∉ C := fun h => (mem_filter.mp h).2.1.ne rfl
  have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) q).1
  change S.card + spokes G H q = bareDegree G q at hCut
  have hRet : bareContacts G (C \ H) q = spokes G H q := by
    unfold bareContacts spokes ElevenHighThirteen.lows
    congr 1
    ext x
    simp only [C, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  have hEach : ∀ x ∈ S, 1 ≤ 7 - spokes G H x := by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    have hqx : Bare G q x := (mem_filter.mp (mem_inter.mp hx).1).2
    have hux : Bare G u x := (mem_filter.mp (hSelected hx)).2
    have hs := rank_twelve_eleven_one_shared_external_neighbor_deficient c hH hAlpha hSpokes
      huH hu11 hu1 hqH hqu hxH hux hqx
    omega
  have hSum := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, mul_one] at hSum
  have hLocal : OrdinaryLocal G C := retained_contacts_local_of_successor_cap hqH hC (k := 2) (by omega)
    (fun J hJ hJsize hqJ => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hJ (by omega) hqJ)
  have hFloor : 74 ≤ effective G C := effective_floor_at_local_eleven c.fourFree c.no14 hC hLocal hC11
  have hCap := rank_twelve_eleven_one_row_marked_deficit_cap c hH hSpokes hu11 hu1 hqH hqC hqB hC hSelected
  change effective G C + bareContacts G (C \ H) q + (∑ x ∈ S, (7 - spokes G H x)) ≤
    5 * C.card + 2 * S.card + 6 at hCap
  omega

open Classical in
/-- With two selected external highs and a retained (8,7) leaf, neither
external high can have grade eleven. -/
theorem rank_twelve_eleven_one_near_ten_external_grade_le_ten
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u q r v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu1 : spokes G H u = 1)
    (hqI : q ∈ I) (hqH : q ∈ H) (hqB : q ∉ bareRow G u)
    (hrI : r ∈ I) (hrH : r ∈ H) (hrB : r ∉ bareRow G u) (hqr : q ≠ r)
    (hvH : v ∈ H) (huv : Bare G u v) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7)
    (hI : G.IsIndepSet I) (hWidth : (I ∩ H).card = 4) (huI : u ∉ I) (hvI : v ∉ I) :
    bareDegree G q ≤ 10 := by
  let B := bareRow G u
  let S := I ∩ H
  let T := S ∩ B
  let Q := bareRow G q ∩ H
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hvB : v ∈ B := mem_filter.mpr ⟨mem_univ _, huv⟩
  have hqIne : q ≠ u := fun e => huI (e ▸ hqI)
  have hrIne : r ≠ u := fun e => huI (e ▸ hrI)
  have hMiss : ¬ G.Adj q r := fun h => hI hqI hrI hqr h
  have hQsubB : Q ⊆ B := rank_twelve_eleven_one_nonadjacent_external_high_row_subset
    hH huH hu11 hu1 hqH hrH hqIne hrIne hqr hqB hrB hMiss
  have hBWidth : (B ∩ H).card = 10 := by
    have hc := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hc
    omega
  have hOutside : (H \ B).card = 3 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hBWidth, hH] at hc
    omega
  have hExt2 : (S \ B).card ≤ 2 := by
    have hs : S \ B ⊆ (H \ B).erase u := by
      intro x hx
      have hxS := (mem_sdiff.mp hx).1
      have hxB := (mem_sdiff.mp hx).2
      have hxu : x ≠ u := fun e => huI (e ▸ (mem_inter.mp hxS).1)
      exact mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨(mem_inter.mp hxS).2, hxB⟩⟩
    have hc := card_le_card hs
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside] at hc
    omega
  have hT2 : 2 ≤ T.card := by
    have hc := card_sdiff_add_card_inter S B
    change (S \ B).card + T.card = S.card at hc
    change S.card = 4 at hWidth
    omega
  have hvT : v ∉ T := fun h => hvI (mem_inter.mp (mem_inter.mp h).1).1
  have hQsub : Q ⊆ (B ∩ H) \ insert v T := by
    intro x hx
    have hxQ := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    have hqx := (mem_filter.mp hxQ).2
    have hxB := hQsubB hx
    have hxNot : x ∉ insert v T := by
      intro hxIns
      rcases mem_insert.mp hxIns with hxv | hxT
      · subst x
        have hx9 := rank_twelve_seven_spokes_two_high_neighbors_degree_nine c hH hAlpha hSpokes
          huH hqH hqIne hvH hv7 huv hqx
        omega
      · have hxI := (mem_inter.mp (mem_inter.mp hxT).1).1
        exact hI hqI hxI hqx.1.ne hqx.1
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxB, hxH⟩, hxNot⟩
  have hQT := card_le_card hQsub
  have hTSub : insert v T ⊆ B ∩ H := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hxT
    · exact mem_inter.mpr ⟨hvB, hvH⟩
    · exact mem_inter.mpr ⟨(mem_inter.mp hxT).2, (mem_inter.mp (mem_inter.mp hxT).1).2⟩
  have hPart := card_sdiff_add_card_inter (B ∩ H) (insert v T)
  rw [inter_eq_right.mpr hTSub, card_insert_of_notMem hvT, hBWidth] at hPart
  have hQ7 : Q.card ≤ 7 := by omega
  have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) q).1
  change Q.card + spokes G H q = bareDegree G q at hCut
  have hCap := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hqH
  by_contra! h
  have hq11 : bareDegree G q = 11 := by omega
  have hq4 : 4 ≤ spokes G H q := by omega
  exact rank_twelve_eleven_one_external_eleven_four_requires_external_neighbor c hH hAlpha hSpokes
    huH hu11 hu1 hqH hqIne hqB hq11 hq4 hQsubB

open Classical in
/-- The (8,7) leaf of an (11,1) hub has no narrow ten-set retaining six low
and eight total bare contacts. -/
theorem rank_twelve_eleven_one_leaf_no_ten_width_four_retaining_six_eight
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu1 : spokes G H u = 1)
    (hvH : v ∈ H) (huv : Bare G u v) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hWidth : (I ∩ H).card ≤ 4)
    (hRet : 6 ≤ bareContacts G (I \ H) v) (hTotal : 8 ≤ bareContacts G I v) : False := by
  have hLocal := rank_twelve_eleven_one_ten_width_four_retaining_six_local c hH hAlpha hSpokes
    huH hu11 hu1 hvH hI hI10 hWidth hRet
  have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have huI : u ∉ I := by
    intro huI
    exact rank_twelve_eleven_one_no_ten_width_four_retaining_six_with_hub c hH hAlpha hSpokes
      huH hu11 hu1 hvH hI hI10 hWidth huI hRet hTotal
  have hWidth4 : (I ∩ H).card = 4 := by
    by_contra hn
    exact rank_twelve_no_local_ten_three_highs_six_low_eight_total c hH hAlpha hSpokes
      hvH hI hLocal hI10 (by omega) hRet hTotal
  have hHigh : ∃ q ∈ I ∩ H, 10 ≤ bareDegree G q := by
    by_contra! hn
    exact rank_twelve_eleven_one_no_ten_width_four_retaining_eight_with_low_grades c hH hAlpha hSpokes
      huH hu11 hu1 hvH hI hI10 hWidth hRet hTotal (fun x hx => by have hh := hn x hx; omega)
  obtain ⟨q, hqIH, hqLarge⟩ := hHigh
  have hqI := (mem_inter.mp hqIH).1
  have hqH := (mem_inter.mp hqIH).2
  have hqB : q ∉ bareRow G u := by
    intro hqB
    have hux : Bare G u q := (mem_filter.mp hqB).2
    have hc := rank_twelve_eleven_one_neighbor_grade_le_nine c hH hAlpha hSpokes huH hu11 hu1 hqH hux
    omega
  have hOtherExists : ∃ r ∈ I ∩ H, r ≠ q ∧ r ∉ bareRow G u := by
    by_contra! hn
    exact rank_twelve_eleven_one_no_ten_width_four_single_external c hH hAlpha hSpokes
      huH hu11 hu1 hvH hI hI10 hWidth huI hqI hqH hqB hn hRet hTotal
  obtain ⟨r, hrIH, hrq, hrB⟩ := hOtherExists
  have hrI := (mem_inter.mp hrIH).1
  have hrH := (mem_inter.mp hrIH).2
  have hqr : q ≠ r := Ne.symm hrq
  have hqCap := rank_twelve_eleven_one_near_ten_external_grade_le_ten c hH hAlpha hSpokes
    huH hu11 hu1 hqI hqH hqB hrI hrH hrB hqr hvH huv hv8 hv7 hI hWidth4 huI hvI
  have hrCap := rank_twelve_eleven_one_near_ten_external_grade_le_ten c hH hAlpha hSpokes
    huH hu11 hu1 hrI hrH hrB hqI hqH hqB hrq hvH huv hv8 hv7 hI hWidth4 huI hvI
  let S := I ∩ H
  let B := bareRow G u
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hBWidth : (B ∩ H).card = 10 := by
    have hc := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hc
    omega
  have hOutside : (H \ B).card = 3 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hBWidth, hH] at hc
    omega
  have hExt2 : (S.filter (· ∉ B)).card ≤ 2 := by
    have hs : S.filter (· ∉ B) ⊆ (H \ B).erase u := by
      intro x hx
      have hxS := (mem_filter.mp hx).1
      have hxB := (mem_filter.mp hx).2
      have hxu : x ≠ u := fun e => huI (e ▸ (mem_inter.mp hxS).1)
      exact mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨(mem_inter.mp hxS).2, hxB⟩⟩
    have hc := card_le_card hs
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside] at hc
    omega
  have hExtEq : S.filter (· ∉ B) = {q, r} := by
    have hs : ({q, r} : Finset (Fin 67)) ⊆ S.filter (· ∉ B) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨hqIH, hqB⟩
      · exact mem_filter.mpr ⟨hrIH, hrB⟩
    have hc : ({q, r} : Finset (Fin 67)).card = 2 := by simp [hqr]
    exact (eq_of_subset_of_card_le hs (by omega)).symm
  have hEach : ∀ x ∈ S, bareDegree G x ≤ 8 + (if x ∉ B then 2 else 0) := by
    intro x hx
    by_cases hxB : x ∈ B
    · have hux : Bare G u x := (mem_filter.mp hxB).2
      have hb := rank_twelve_eleven_one_row_grade_le_eight_with_external_high c hH hAlpha hSpokes
        huH hu11 hu1 hI hqI hqH hqB (mem_inter.mp hx).1 (mem_inter.mp hx).2 hux
      simp only [hxB, not_true_eq_false, ite_false, add_zero]
      exact hb
    · have hxExt : x ∈ S.filter (· ∉ B) := mem_filter.mpr ⟨hx, hxB⟩
      simp only [if_pos hxB]
      rw [hExtEq] at hxExt
      simp only [mem_insert, mem_singleton] at hxExt
      rcases hxExt with rfl | rfl
      · omega
      · omega
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hSum
  simp only [sum_const, smul_eq_mul] at hSum
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hPart
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  change S.card = 4 at hWidth4
  rw [hI10] at hCards
  omega

open Classical in
/-- A width-four ten retaining six low contacts cannot contain the (11,1) hub. -/
theorem rank_twelve_eleven_one_no_ten_width_four_retaining_six_with_hub_strong
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu1 : spokes G H u = 1)
    (hvH : v ∈ H) (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 4) (huI : u ∈ I) (hRet : 6 ≤ bareContacts G (I \ H) v) : False := by
  let S := I ∩ H
  have huS : u ∈ S := mem_inter.mpr ⟨huI, huH⟩
  have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hLocal := rank_twelve_eleven_one_ten_width_four_retaining_six_local c hH hAlpha hSpokes
    huH hu11 hu1 hvH hI hI10 hWidth hRet
  have hSmall := rank_twelve_eleven_one_containing_set_width_le_three hH huH hu11 hu1 hI huI
  change S.card ≤ 3 at hSmall
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨hvH, hvI⟩)
  change effective G I + bareContacts G (I \ H) v + spokeDeficit G H I +
    markedShortage G H I v ≤ 5 * I.card + 2 * H.card + S.card at hBudget
  have hDef : spokeDeficit G H I = S.card + ∑ x ∈ S, (7 - spokes G H x) := by
    unfold spokeDeficit
    change (∑ x ∈ S, (8 - spokes G H x)) = _
    calc
      _ = ∑ x ∈ S, (1 + (7 - spokes G H x)) := by
        apply sum_congr rfl
        intro x hx
        have hs := hSpokes x (mem_inter.mp hx).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [hI10, hH, hDef] at hBudget
  have hEach : ∀ x ∈ S.erase u, bareDegree G x ≤ 9 + (7 - spokes G H x) := by
    intro x hx
    exact rank_twelve_no_eight_grade_deficit_bound c hH hAlpha hSpokes (mem_inter.mp (mem_of_mem_erase hx)).2
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hHigh
  have hHighSplit := sum_erase_add S (fun x => bareDegree G x) huS
  have hDeltaSplit := sum_erase_add S (fun x => 7 - spokes G H x) huS
  simp only [hu11, hu1] at hHighSplit hDeltaSplit
  have hSize : (S.erase u).card + 1 = S.card := card_erase_add_one huS
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  rw [hI10] at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hPart
  have hContacts := bareContacts_partition (I := I) (H := H) (G := G) v
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  omega

open Classical in
/-- No independent ten of width at most four retains six low bare contacts to
an (8,7) bare neighbor of an (11,1) hub. -/
theorem rank_twelve_eleven_one_leaf_no_ten_width_four_retaining_six
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu1 : spokes G H u = 1)
    (hvH : v ∈ H) (huv : Bare G u v) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hWidth : (I ∩ H).card ≤ 4)
    (hRet : 6 ≤ bareContacts G (I \ H) v) : False := by
  let S := I ∩ H
  let B := bareRow G u
  let E := S.filter (· ∉ B)
  have hLocal := rank_twelve_eleven_one_ten_width_four_retaining_six_local c hH hAlpha hSpokes
    huH hu11 hu1 hvH hI hI10 hWidth hRet
  have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have huI : u ∉ I := fun huI => rank_twelve_eleven_one_no_ten_width_four_retaining_six_with_hub_strong
    c hH hAlpha hSpokes huH hu11 hu1 hvH hI hI10 hWidth huI hRet
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hBWidth : (B ∩ H).card = 10 := by
    have hc := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hc
    omega
  have hOutside : (H \ B).card = 3 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hBWidth, hH] at hc
    omega
  have hE2 : E.card ≤ 2 := by
    have hs : E ⊆ (H \ B).erase u := by
      intro x hx
      have hxS := (mem_filter.mp hx).1
      have hxB := (mem_filter.mp hx).2
      have hxu : x ≠ u := fun e => huI (e ▸ (mem_inter.mp hxS).1)
      exact mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨(mem_inter.mp hxS).2, hxB⟩⟩
    have hc := card_le_card hs
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside] at hc
    omega
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hContacts := bareContacts_partition (I := I) (H := H) (G := G) v
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hPart
  change S.card ≤ 4 at hWidth
  rw [hI10] at hCards
  by_cases hEmpty : E = ∅
  · have hEach : ∀ x ∈ S, bareDegree G x ≤ 9 := by
      intro x hx
      have hxB : x ∈ B := by
        by_contra hn
        have hxE : x ∈ E := mem_filter.mpr ⟨hx, hn⟩
        rw [hEmpty] at hxE
        simp at hxE
      have hux : Bare G u x := (mem_filter.mp hxB).2
      exact rank_twelve_eleven_one_neighbor_grade_le_nine c hH hAlpha hSpokes huH hu11 hu1 (mem_inter.mp hx).2 hux
    have hSum := sum_le_sum hEach
    rw [sum_const, smul_eq_mul] at hSum
    omega
  · obtain ⟨q, hqE⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    have hqS := (mem_filter.mp hqE).1
    have hqB := (mem_filter.mp hqE).2
    have hqI := (mem_inter.mp hqS).1
    have hqH := (mem_inter.mp hqS).2
    by_cases hTight : S.card = 4 ∧ E.card = 2
    · obtain ⟨r, t, hrt, hPair⟩ := card_eq_two.mp hTight.2
      have hqPair : q ∈ ({r, t} : Finset (Fin 67)) := hPair ▸ hqE
      have hBoth (x : Fin 67) (hx : x ∈ E) : bareDegree G x ≤ 10 := by
        have hxPair : x ∈ ({r, t} : Finset (Fin 67)) := hPair ▸ hx
        have hxS := (mem_filter.mp hx).1
        have hxB := (mem_filter.mp hx).2
        simp only [mem_insert, mem_singleton] at hxPair
        have hrE : r ∈ E := by rw [hPair]; simp
        have htE : t ∈ E := by rw [hPair]; simp
        rcases hxPair with rfl | rfl
        · exact rank_twelve_eleven_one_near_ten_external_grade_le_ten c hH hAlpha hSpokes
            huH hu11 hu1 (mem_inter.mp (mem_filter.mp hrE).1).1 (mem_inter.mp (mem_filter.mp hrE).1).2
            (mem_filter.mp hrE).2 (mem_inter.mp (mem_filter.mp htE).1).1 (mem_inter.mp (mem_filter.mp htE).1).2
            (mem_filter.mp htE).2 hrt hvH huv hv8 hv7 hI hTight.1 huI hvI
        · exact rank_twelve_eleven_one_near_ten_external_grade_le_ten c hH hAlpha hSpokes
            huH hu11 hu1 (mem_inter.mp (mem_filter.mp htE).1).1 (mem_inter.mp (mem_filter.mp htE).1).2
            (mem_filter.mp htE).2 (mem_inter.mp (mem_filter.mp hrE).1).1 (mem_inter.mp (mem_filter.mp hrE).1).2
            (mem_filter.mp hrE).2 (Ne.symm hrt) hvH huv hv8 hv7 hI hTight.1 huI hvI
      have hEach : ∀ x ∈ S, bareDegree G x ≤ 8 + (if x ∉ B then 2 else 0) := by
        intro x hx
        by_cases hxB : x ∈ B
        · have hux : Bare G u x := (mem_filter.mp hxB).2
          have hb := rank_twelve_eleven_one_row_grade_le_eight_with_external_high c hH hAlpha hSpokes
            huH hu11 hu1 hI hqI hqH hqB (mem_inter.mp hx).1 (mem_inter.mp hx).2 hux
          simpa [hxB] using hb
        · have hb := hBoth x (mem_filter.mpr ⟨hx, hxB⟩)
          simp only [if_pos hxB]
          omega
      have hSum := sum_le_sum hEach
      rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hSum
      simp only [sum_const, smul_eq_mul] at hSum
      change (∑ x ∈ S, bareDegree G x) ≤ S.card * 8 + E.card * 2 at hSum
      omega
    · have hEach : ∀ x ∈ S, bareDegree G x ≤ 8 + (if x ∉ B then 3 else 0) := by
        intro x hx
        by_cases hxB : x ∈ B
        · have hux : Bare G u x := (mem_filter.mp hxB).2
          have hb := rank_twelve_eleven_one_row_grade_le_eight_with_external_high c hH hAlpha hSpokes
            huH hu11 hu1 hI hqI hqH hqB (mem_inter.mp hx).1 (mem_inter.mp hx).2 hux
          simpa [hxB] using hb
        · have hb := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes (mem_inter.mp hx).2
          simp only [if_pos hxB]
          omega
      have hSum := sum_le_sum hEach
      rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hSum
      simp only [sum_const, smul_eq_mul] at hSum
      change (∑ x ∈ S, bareDegree G x) ≤ S.card * 8 + E.card * 3 at hSum
      by_cases hs4 : S.card = 4
      · have he1 : E.card ≤ 1 := by omega
        omega
      · have hs3 : S.card ≤ 3 := by omega
        omega

#print axioms rank_twelve_eleven_one_leaf_no_ten_width_four_retaining_six
#print axioms rank_twelve_eleven_one_no_ten_width_four_retaining_six_with_hub_strong
#print axioms rank_twelve_eleven_one_leaf_no_ten_width_four_retaining_six_eight
#print axioms rank_twelve_eleven_one_near_ten_external_grade_le_ten
#print axioms rank_twelve_eleven_one_external_eleven_four_requires_external_neighbor
#print axioms rank_twelve_eleven_one_ten_width_four_retaining_six_local
#print axioms rank_twelve_eleven_one_no_ten_width_four_retaining_six_with_hub
#print axioms rank_twelve_eleven_one_no_ten_width_four_retaining_eight_with_low_grades
#print axioms rank_twelve_eleven_one_no_ten_width_four_single_external
end Erdos151.Order67
