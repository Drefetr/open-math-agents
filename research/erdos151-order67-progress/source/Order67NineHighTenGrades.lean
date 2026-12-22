import Order67NineHighTenSpokes
import Order67NineHighNineGrades

/-! Grade exclusions at independence ten with nine highs. -/
namespace Erdos151.Order67.NineHighTen

open Finset SimpleGraph
open AtMostFiveHigh (lows spokes ordinaryContacts step_high_bound fiber fiber_private
  swap_one enlargesIn induced_local_of_no_enlargement)

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.maximum_ten_width_ge_four_of_grade_nine (c : Context G H)
    (hGrade : ∀ v, bareDegree G v ≤ 9) {I : Finset (Fin 67)}
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) : 4 ≤ (I ∩ H).card := by
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI
    (ordinary_local_of_maximum_independent hI (hI10.trans c.alpha.symm)) hI10
  have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := I) (fun v _ => hGrade v)
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem Context.nine_width_at_most_one_impossible (c : Context G H)
    (hGrade : ∀ v, bareDegree G v ≤ 9) {I : Finset (Fin 67)}
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hWidth : (I ∩ H).card ≤ 1) : False := by
  have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := I) (fun v _ => hGrade v)
  have hPart := card_sdiff_add_card_inter I H
  obtain ⟨J, hJ, hStep⟩ := c.nine_grows hI hI9 (by omega)
  have hJ10 : J.card = 10 := by have := hStep.size; omega
  have hGain := step_high_bound (H := H) hStep
  have hLimit := c.maximum_ten_width_ge_four_of_grade_nine hGrade hJ hJ10
  omega

open Classical in
theorem Context.low_plus_center_independence_le_eight (c : Context G H)
    (hGrade : ∀ v, bareDegree G v ≤ 9) {u : Fin 67} {T : Finset (Fin 67)}
    (hTK : T ⊆ lows H ∪ {u}) (hT : G.IsIndepSet T) : T.card ≤ 8 := by
  by_contra! hLarge
  obtain ⟨I, hIT, hI9⟩ := exists_subset_card_eq (show 9 ≤ T.card by omega)
  have hI := hT.mono (coe_subset.mpr hIT)
  have hSub : I ∩ H ⊆ {u} := by
    intro v hv
    rcases mem_union.mp (hTK (hIT (mem_inter.mp hv).1)) with hvL | hvU
    · exact ((mem_sdiff.mp hvL).2 (mem_inter.mp hv).2).elim
    · exact hvU
  exact c.nine_width_at_most_one_impossible hGrade hI hI9
    (by simpa using card_le_card hSub)

open Classical in
theorem Context.low_eight_meets_high_of_grade_nine (c : Context G H)
    (hGrade : ∀ v, bareDegree G v ≤ 9) {T : Finset (Fin 67)}
    (hT : G.IsIndepSet T) (hTL : T ⊆ lows H) (hT8 : T.card = 8)
    (v : Fin 67) (hv : v ∈ H) : 0 < ordinaryContacts G T v := by
  by_contra! hNone
  have hMiss (x : Fin 67) (hx : x ∈ T) : ¬ G.Adj v x := by
    intro hEdge
    have hPos : 0 < ordinaryContacts G T v := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hEdge⟩⟩
    omega
  have hvT : v ∉ T := fun h => (mem_sdiff.mp (hTL h)).2 hv
  have hI := indep_insert_of_misses hT hMiss
  have hI9 : (insert v T).card = 9 := by rw [card_insert_of_notMem hvT, hT8]
  have hWidth : ((insert v T) ∩ H).card ≤ 1 := by
    have hSub : (insert v T) ∩ H ⊆ {v} := by
      intro x hx
      rcases mem_insert.mp (mem_inter.mp hx).1 with rfl | hxT
      · exact mem_singleton_self _
      · exact ((mem_sdiff.mp (hTL hxT)).2 (mem_inter.mp hx).2).elim
    simpa using card_le_card hSub
  exact c.nine_width_at_most_one_impossible hGrade hI hI9 hWidth

open Classical in
theorem Context.retaining_eight_meets_other_high_of_grade_nine (c : Context G H)
    (hGrade : ∀ v, bareDegree G v ≤ 9) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    {T : Finset (Fin 67)} {p v : Fin 67} (hT : G.IsIndepSet T) (hT8 : T.card = 8)
    (hWidth : (T ∩ H).card ≤ 1) (hp : p ∈ H) (hpT : p ∉ T)
    (hKeep : 5 ≤ bareContacts G T p) (hvT : v ∉ T) : 0 < ordinaryContacts G T v := by
  by_contra! hNone
  have hMiss (x : Fin 67) (hx : x ∈ T) : ¬ G.Adj v x := by
    intro hEdge
    have hPos : 0 < ordinaryContacts G T v := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hEdge⟩⟩
    omega
  have hpv : p ≠ v := by
    intro he
    subst v
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < bareContacts G T p by omega)
    exact hMiss a (mem_filter.mp ha).1 (mem_filter.mp ha).2.1
  let I := insert v T
  have hI : G.IsIndepSet I := indep_insert_of_misses hT hMiss
  have hI9 : I.card = 9 := by rw [show I = insert v T by rfl, card_insert_of_notMem hvT, hT8]
  have hpI : p ∉ I := fun h => (mem_insert.mp h).elim hpv hpT
  have hIWidth : (I ∩ H).card ≤ 2 := by
    have hSub : I ∩ H ⊆ insert v (T ∩ H) := by
      intro x hx
      rcases mem_insert.mp (mem_inter.mp hx).1 with rfl | hxT
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hxT, (mem_inter.mp hx).2⟩)
    have h := (card_le_card hSub).trans (card_insert_le _ _)
    omega
  have hIKeep : 5 ≤ bareContacts G I p := hKeep.trans
    (card_le_card (filter_subset_filter _ (subset_insert v T)))
  have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := I) (fun x _ => hGrade x)
  have hPart := card_sdiff_add_card_inter I H
  have hCharge := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ p, hpI⟩)
  obtain ⟨J, hJ, hStep⟩ := c.nine_grows hI hI9 (by omega)
  have hJ10 : J.card = 10 := by have := hStep.size; omega
  have hJWidth := c.maximum_ten_width_ge_four_of_grade_nine hGrade hJ hJ10
  let C := (T \ H).filter (Bare G p)
  have hC4 : 4 ≤ C.card := by
    have hSplit := bareContacts_partition (G := G) (I := T) (H := H) p
    have hHCap : bareContacts G (T ∩ H) p ≤ (T ∩ H).card := card_filter_le _ _
    change 4 ≤ bareContacts G (T \ H) p
    omega
  have hCL : C ⊆ lows H := fun x hx => mem_sdiff.mpr ⟨mem_univ x,
    (mem_sdiff.mp (mem_filter.mp hx).1).2⟩
  have hCI : C ⊆ I := fun x hx => mem_insert_of_mem (mem_sdiff.mp (mem_filter.mp hx).1).1
  have hKeepStep := kept_through_step (C := C) hStep
  rw [inter_eq_left.mpr hCI] at hKeepStep
  obtain ⟨hpJ, hJContact⟩ := retained_low_contacts hCL (fun x hx => (mem_filter.mp hx).2)
    hJ (by omega)
  have hJMarked := c.maximum_ten_budget (s := 6) hJ hJ10 hSpokes
  have hJCharge := single_le_sum (s := H \ J) (f := fun x => bareContacts G (J \ H) x)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hp, hpJ⟩)
  have hJPart := card_sdiff_add_card_inter J H
  have hJHigh := c.high_partition J
  omega

open Classical in
theorem Context.grade_le_eight_of_six_spokes (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (u : Fin 67) :
    bareDegree G u ≤ 8 := by
  by_contra! hBig
  have hGrade := c.grade_le_nine_of_six_spokes hSpokes
  have hCap := hGrade u
  have hu9 : bareDegree G u = 9 := by omega
  have huH : u ∈ H := by
    by_contra hOut
    have hLow := c.lowGrade u hOut
    omega
  have hPure := c.grade_nine_is_pure_of_six_spokes hSpokes hu9
  have hU9 : G.degree u = 9 := by rw [pure_vertex_degree_eq_bare_degree hPure, hu9]
  have hBareFloor := effective_floor_at_local_nine c.fourFree c.no14 (bareNeighbors_independent G univ u)
    (c.grade_nine_bare_neighborhood_is_local hSpokes hu9) hu9
  obtain ⟨p, hpH, hup, hSix⟩ := nine_high_grade_nine_has_six_spoke_peer_of_cap c.nine hGrade c.lowGrade
    hSpokes hBareFloor hu9
  have hpu : Bare G p u := ⟨hup.1.symm, fun ⟨z, hzp, hzu⟩ => hup.2 ⟨z, hzu, hzp⟩⟩
  have hG := c.fourFree
  have hH := c.nine
  have hDegree := c.degree
  let L := (univ : Finset (Fin 67)) \ H
  let D := H.erase u
  let K := L ∪ {u}
  let C := L.filter (Bare G p)
  let A := insert u C
  have hC6 : C.card = 6 := hSix
  have hCL : C ⊆ L := filter_subset _ _
  have huC : u ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 huH
  have hpK : p ∉ K := by
    intro hp
    rcases mem_union.mp hp with hpL | hpu'
    · exact (mem_sdiff.mp hpL).2 hpH
    · exact hup.1.ne (mem_singleton.mp hpu').symm
  have hD8 : D.card = 8 := by rw [show D = H.erase u by rfl, card_erase_of_mem huH, hH]
  have hKComp : K = univ \ D := by
    ext x
    simp [K, L, D] <;> tauto
  have hK59 : K.card = 59 := by rw [hKComp]; simp [card_sdiff, hD8]
  have hC : G.IsIndepSet C := bareNeighbors_independent G L p
  have hMiss (x : Fin 67) (hx : x ∈ C) : ¬ G.Adj u x := by
    intro hux
    exact hup.2 ⟨x, hux.symm, (mem_filter.mp hx).2.1.symm⟩
  have hA : G.IsIndepSet A := indep_insert_of_misses hC hMiss
  have hAK : A ⊆ K := insert_subset (mem_union_right _ (mem_singleton_self _)) (hCL.trans subset_union_left)
  have hA7 : A.card = 7 := by simp [A, card_insert_of_notMem huC, hC6]
  have huA : u ∈ A := mem_insert_self _ _
  have hCenter : ordinaryContacts G K u ≤ 8 := by
    have hSub : insert p (K.filter (G.Adj u)) ⊆ G.neighborFinset u := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact (G.mem_neighborFinset u _).mpr hup.1
      · exact (G.mem_neighborFinset u x).mpr (mem_filter.mp hx).2
    have hpOut : p ∉ K.filter (G.Adj u) := fun h => hpK (mem_filter.mp h).1
    have h := card_le_card hSub
    rw [card_insert_of_notMem hpOut, G.card_neighborFinset_eq_degree, hU9] at h
    change (K.filter (G.Adj u)).card ≤ 8
    omega
  have hOther (x : Fin 67) (hx : x ∈ A.erase u) : ordinaryContacts G K x ≤ 12 := by
    have hxC : x ∈ C := by
      have hxA := (mem_erase.mp hx).2
      rcases mem_insert.mp hxA with hxu | hxC
      · exact ((mem_erase.mp hx).1 hxu).elim
      · exact hxC
    have hxp : G.Adj x p := (mem_filter.mp hxC).2.1.symm
    have hSub : insert p (K.filter (G.Adj x)) ⊆ G.neighborFinset x := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact (G.mem_neighborFinset x _).mpr hxp
      · exact (G.mem_neighborFinset x y).mpr (mem_filter.mp hy).2
    have hpOut : p ∉ K.filter (G.Adj x) := fun h => hpK (mem_filter.mp h).1
    have h := card_le_card hSub
    rw [card_insert_of_notMem hpOut, G.card_neighborFinset_eq_degree] at h
    have hd := hDegree x
    change (K.filter (G.Adj x)).card ≤ 12
    omega
  obtain ⟨J, hJK, hJ, hJ8, huJ, hLost⟩ :=
    retained_anchor_induced_enlargement_59 hG hK59 hA hAK hA7 huA hCenter hOther
  have hCLost : (C \ J).card ≤ 1 := by
    have hSub : C \ J ⊆ A \ J := by
      intro x hx
      exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    exact (card_le_card hSub).trans hLost
  have hRetain : 5 ≤ (C ∩ J).card := by have h := card_sdiff_add_card_inter C J; omega
  have hpJ : p ∉ J := fun hpJ => hpK (hJK hpJ)
  have hContact : 6 ≤ bareContacts G J p := by
    have hSub : insert u (C ∩ J) ⊆ J.filter (Bare G p) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨huJ, hpu⟩
      · exact mem_filter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp hx).1).2⟩
    have huOut : u ∉ C ∩ J := fun h => huC (mem_inter.mp h).1
    have h := card_le_card hSub
    rw [card_insert_of_notMem huOut] at h
    change _ ≤ bareContacts G J p at h
    omega
  have hMax (T : Finset (Fin 67)) (hTK : T ⊆ K) (hT : G.IsIndepSet T) : T.card ≤ 8 :=
    c.low_plus_center_independence_le_eight hGrade hTK hT
  have hWidth (T : Finset (Fin 67)) (hTK : T ⊆ K) : (T ∩ H).card ≤ 1 := by
    have hSub : T ∩ H ⊆ {u} := by
      intro v hv
      rcases mem_union.mp (hTK (mem_inter.mp hv).1) with hvL | hvU
      · exact ((mem_sdiff.mp hvL).2 (mem_inter.mp hv).2).elim
      · exact hvU
    simpa using card_le_card hSub
  have hLink : G.IsIndepSet (K.filter (G.Adj u) : Finset (Fin 67)) := by
    have hSub : K.filter (G.Adj u) ⊆ univ.filter (Bare G u) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, hPure x (mem_filter.mp hx).2⟩
    exact (bareNeighbors_independent G univ u).mono (coe_subset.mpr hSub)
  have hDis : Disjoint D K := Finset.disjoint_left.mpr (by
    intro x hxD hxK
    rw [hKComp] at hxK
    exact (mem_sdiff.mp hxK).2 hxD)
  have hP : 5 ≤ ordinaryContacts G (J.erase u) p := by
    have hSub : C ∩ J ⊆ (J.erase u).filter (G.Adj p) := by
      intro x hx
      have hxC := (mem_inter.mp hx).1
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => huC (h ▸ hxC), (mem_inter.mp hx).2⟩,
        (mem_filter.mp hxC).2.1⟩
    exact hRetain.trans (card_le_card hSub)
  have hMeet (v : Fin 67) (hv : v ∈ H.erase u) (_ : ¬ G.Adj u v) :
      0 < ordinaryContacts G J v := by
    have hvJ : v ∉ J := fun hvJ => (Finset.disjoint_left.mp hDis) hv (hJK hvJ)
    exact c.retaining_eight_meets_other_high_of_grade_nine hGrade hSpokes hJ hJ8 (hWidth J hJK)
      hpH hpJ (by omega) hvJ
  have hInternal := nine_high_induced_row_contacts_upper hH huH hpH hup.1 hDegree hJ8 huJ hJK hP hMeet
  rw [hU9] at hInternal
  have hInternal87 : (∑ x ∈ J, ordinaryContacts G K x) ≤ 87 := by change _ ≤ 78 + 9 at hInternal; omega
  have hDegreeSum : (∑ x ∈ J, G.degree x) ≤ 100 := by
    have hErase := sum_le_sum (s := J.erase u) (fun x _ => hDegree x)
    simp only [sum_const, smul_eq_mul] at hErase
    rw [card_erase_of_mem huJ, hJ8] at hErase
    have hSplit := sum_erase_add J (fun x => G.degree x) huJ
    omega
  obtain ⟨hCenterFiber, hFull, hTotal⟩ := induced_eight_59_pure_anchor_ledger hG hK59 hKComp
    hJ hJK hJ8 huJ hMax hLink hInternal87 hDegreeSum
  have hNo : ¬ enlargesIn G J K := by
    rintro ⟨T, hTK, hT, hSize, _⟩
    have h := hMax T hTK hT
    omega
  obtain ⟨_, hFib⟩ := induced_local_of_no_enlargement hJ hJK hNo
  have hpD : p ∈ D := mem_erase.mpr ⟨hup.1.ne.symm, hpH⟩
  have hpSix : 6 ≤ ordinaryContacts G J p := by
    have hSub : J.filter (Bare G p) ⊆ J.filter (G.Adj p) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩
    have h := card_le_card hSub
    change bareContacts G J p ≤ ordinaryContacts G J p at h
    omega
  have hMeetD (v : Fin 67) (hv : v ∈ D) : 0 < ordinaryContacts G J v := by
    have hvJ : v ∉ J := fun hvJ => (Finset.disjoint_left.mp hDis) hv (hJK hvJ)
    exact c.retaining_eight_meets_other_high_of_grade_nine hGrade hSpokes hJ hJ8 (hWidth J hJK)
      hpH hpJ (by omega) hvJ
  have hSeeLow (a : Fin 67) (ha : a ∈ J.erase u) (v : Fin 67) (hv : v ∈ fiber G J D a)
      (x : Fin 67) (hx : x ∈ fiber G J (K \ J) a) : G.Adj v x := by
    have haJ := mem_of_mem_erase ha
    have hxK := (mem_sdiff.mp (mem_filter.mp hx).1).1
    have hxOut := (mem_sdiff.mp (mem_filter.mp hx).1).2
    let T := insert x (J.erase a)
    obtain ⟨hT, hSize⟩ := swap_one hJ haJ (fiber_private hx hxOut)
    have hTK : T ⊆ K := insert_subset hxK ((erase_subset _ _).trans hJK)
    have hT8 : T.card = 8 := hSize.trans hJ8
    have huT : u ∈ T := mem_insert_of_mem (mem_erase.mpr ⟨(ne_of_mem_erase ha).symm, huJ⟩)
    have hRetainT : 4 ≤ (C ∩ T).card := by
      have hSub : (C ∩ J).erase a ⊆ C ∩ T := by
        intro y hy
        have hyCJ := mem_of_mem_erase hy
        exact mem_inter.mpr ⟨(mem_inter.mp hyCJ).1,
          mem_insert_of_mem (mem_erase.mpr ⟨ne_of_mem_erase hy, (mem_inter.mp hyCJ).2⟩)⟩
      have h := card_le_card hSub
      by_cases haCJ : a ∈ C ∩ J
      · rw [card_erase_of_mem haCJ] at h
        omega
      · simp [erase_eq_of_notMem haCJ] at h
        omega
    have hPContact : 5 ≤ bareContacts G T p := by
      have hSub : insert u (C ∩ T) ⊆ T.filter (Bare G p) := by
        intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact mem_filter.mpr ⟨huT, hpu⟩
        · exact mem_filter.mpr ⟨(mem_inter.mp hy).2, (mem_filter.mp (mem_inter.mp hy).1).2⟩
      have huOut : u ∉ C ∩ T := fun h => huC (mem_inter.mp h).1
      have h := card_le_card hSub
      rw [card_insert_of_notMem huOut] at h
      change _ ≤ bareContacts G T p at h
      omega
    have hvD := (mem_filter.mp hv).1
    have hvT : v ∉ T := fun hvT => (Finset.disjoint_left.mp hDis) hvD (hTK hvT)
    have hpT : p ∉ T := fun hpT => hpK (hTK hpT)
    have hMeet := c.retaining_eight_meets_other_high_of_grade_nine hGrade hSpokes hT hT8
      (hWidth T hTK) hpH hpT hPContact hvT
    obtain ⟨y, hy⟩ := card_pos.mp hMeet
    obtain ⟨hyT, hvy⟩ := mem_filter.mp hy
    rcases mem_insert.mp hyT with rfl | hyJ
    · exact hvy
    · have hvJ : v ∉ J := fun hvJ => (Finset.disjoint_left.mp hDis) hvD (hJK hvJ)
      exact ((fiber_private hv hvJ).2.2 y (mem_of_mem_erase hyJ) (ne_of_mem_erase hyJ) hvy).elim
  have hSeeCenter (v : Fin 67) (hv : v ∈ fiber G J D u)
      (x : Fin 67) (hx : x ∈ fiber G J (K \ J) u) : G.Adj v x := by
    have hxK := (mem_sdiff.mp (mem_filter.mp hx).1).1
    have hxOut := (mem_sdiff.mp (mem_filter.mp hx).1).2
    let T := insert x (J.erase u)
    obtain ⟨hT, hSize⟩ := swap_one hJ huJ (fiber_private hx hxOut)
    have hxNe : x ≠ u := fun h => hxOut (h ▸ huJ)
    have hxL : x ∈ L := by
      rcases mem_union.mp hxK with hxL | hxu
      · exact hxL
      · exact (hxNe (mem_singleton.mp hxu)).elim
    have hJL : J.erase u ⊆ L := by
      intro y hy
      rcases mem_union.mp (hJK (mem_of_mem_erase hy)) with hyL | hyu
      · exact hyL
      · exact ((ne_of_mem_erase hy) (mem_singleton.mp hyu)).elim
    have hTL : T ⊆ L := insert_subset hxL hJL
    have hT8 : T.card = 8 := hSize.trans hJ8
    have hvD := (mem_filter.mp hv).1
    have hMeet := c.low_eight_meets_high_of_grade_nine hGrade hT hTL hT8
      v (mem_of_mem_erase hvD)
    obtain ⟨y, hy⟩ := card_pos.mp hMeet
    obtain ⟨hyT, hvy⟩ := mem_filter.mp hy
    rcases mem_insert.mp hyT with rfl | hyJ
    · exact hvy
    · have hvJ : v ∉ J := fun hvJ => (Finset.disjoint_left.mp hDis) hvD (hJK hvJ)
      exact ((fiber_private hv hvJ).2.2 y (mem_of_mem_erase hyJ) (ne_of_mem_erase hyJ) hvy).elim
  exact induced_eight_59_singleton_rotation_impossible_of_indep_le_thirteen hG
    (by have := c.alpha; omega) hJ hJK hJ8 huJ hDis hD8
    hCenterFiber hFull hFib hMeetD hTotal hpD hpSix hSeeLow hSeeCenter

#print axioms Context.grade_le_eight_of_six_spokes

open Classical in
theorem Context.maximum_ten_width_ge_five_of_grade_eight (c : Context G H)
    (hGrade : ∀ v, bareDegree G v ≤ 8) {I : Finset (Fin 67)}
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) : 5 ≤ (I ∩ H).card := by
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI
    (ordinary_local_of_maximum_independent hI (hI10.trans c.alpha.symm)) hI10
  have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := I) (fun v _ => hGrade v)
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem Context.grade_eight_ordinary_degree_le_ten (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {u : Fin 67}
    (huH : u ∈ H) (hu8 : bareDegree G u = 8) : G.degree u ≤ 10 := by
  let B := univ.filter (Bare G u)
  let N := G.neighborFinset u
  let E := N \ B
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB8 : B.card = 8 := hu8
  have hBN : B ⊆ N := fun x hx => (G.mem_neighborFinset u x).mpr (mem_filter.mp hx).2.1
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have huN : u ∉ N := fun h => G.irrefl ((G.mem_neighborFinset u u).mp h)
  have hExtraMiss (x : Fin 67) (hx : x ∈ E) (y : Fin 67) (hy : y ∈ B) : ¬ G.Adj x y := by
    intro hxy
    have hux := (G.mem_neighborFinset u x).mp (mem_sdiff.mp hx).1
    exact (mem_filter.mp hy).2.2 ⟨x, hux.symm, hxy⟩
  have hClique : G.IsClique (E : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hMiss
    have hxB := (mem_sdiff.mp hx).2
    have hyB := (mem_sdiff.mp hy).2
    let I := insert x (insert y B)
    have hyInd := indep_insert_of_misses hB (hExtraMiss y hy)
    have hI : G.IsIndepSet I := indep_insert_of_misses hyInd (by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hMiss
      · exact hExtraMiss x hx z hz)
    have hxOut : x ∉ insert y B := by simp [hxy, hxB]
    have hI10 : I.card = 10 := by
      rw [show I = insert x (insert y B) by rfl, card_insert_of_notMem hxOut,
        card_insert_of_notMem hyB, hB8]
    have huI : u ∉ I := by
      intro h
      rcases mem_insert.mp h with h | h
      · exact huN (h ▸ (mem_sdiff.mp hx).1)
      · rcases mem_insert.mp h with h | h
        · exact huN (h ▸ (mem_sdiff.mp hy).1)
        · exact huB h
    have hRetain : 8 ≤ bareContacts G I u := by
      rw [← hB8]
      exact card_le_card (fun v hv => mem_filter.mpr
        ⟨mem_insert_of_mem (mem_insert_of_mem hv), (mem_filter.mp hv).2⟩)
    have hSplit := bareContacts_partition (G := G) (I := I) (H := H) u
    have hHighCap : bareContacts G (I ∩ H) u ≤ (I ∩ H).card := card_filter_le _ _
    have hMark := c.maximum_ten_budget (s := 6) hI hI10 hSpokes
    have hCharge := single_le_sum (s := H \ I) (f := fun v => bareContacts G (I \ H) v)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨huH, huI⟩)
    have hPart := card_sdiff_add_card_inter I H
    have hHigh := c.high_partition I
    omega
  have hE : E.card ≤ 2 := by
    by_contra! hLarge
    obtain ⟨T, hTE, hT3⟩ := exists_subset_card_eq (show 3 ≤ E.card by omega)
    have hTri : G.IsNClique 3 T := ⟨hClique.subset (coe_subset.mpr hTE), hT3⟩
    exact c.fourFree _ (hTri.insert (a := u) fun x hx => (G.mem_neighborFinset u x).mp ((mem_sdiff.mp (hTE hx)).1))
  have hPart := card_sdiff_add_card_inter N B
  rw [inter_eq_right.mpr hBN, hB8] at hPart
  change E.card + 8 = G.degree u at hPart
  omega

open Classical in
theorem Context.grade_eight_induced_eight_meets_omitted_highs (c : Context G H)
    (hGrade : ∀ v, bareDegree G v ≤ 8) {u : Fin 67} {T : Finset (Fin 67)}
    (hTK : T ⊆ lows H ∪ {u}) (hT : G.IsIndepSet T) (hT8 : T.card = 8) :
    ∀ v ∈ H \ T, 0 < ordinaryContacts G T v := by
  intro v hv
  by_contra! hZero
  have hMiss (x : Fin 67) (hx : x ∈ T) : ¬ G.Adj v x := by
    intro hEdge
    have hPos : 0 < ordinaryContacts G T v := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hEdge⟩⟩
    omega
  have hvT := (mem_sdiff.mp hv).2
  let I := insert v T
  have hI : G.IsIndepSet I := indep_insert_of_misses hT hMiss
  have hI9 : I.card = 9 := by simp [I, hvT, hT8]
  have hWidth : (I ∩ H).card ≤ 2 := by
    have hSub : I ∩ H ⊆ {u, v} := by
      intro x hx
      obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxI with rfl | hxT
      · simp
      · rcases mem_union.mp (hTK hxT) with hxL | hxu
        · exact ((mem_sdiff.mp hxL).2 hxH).elim
        · have heq := mem_singleton.mp hxu
          subst x
          simp
    exact (card_le_card hSub).trans card_le_two
  have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := I) (fun x _ => hGrade x)
  have hPart := card_sdiff_add_card_inter I H
  obtain ⟨J, hJ, hStep⟩ := c.nine_grows hI hI9 (by omega)
  have hJ10 : J.card = 10 := by have := hStep.size; omega
  have hGain := step_high_bound (H := H) hStep
  have hLimit := c.maximum_ten_width_ge_five_of_grade_eight hGrade hJ hJ10
  omega

open Classical in
theorem Context.grade_eight_no_six_spoke_neighbor (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v, bareDegree G v ≤ 8)
    (u p : Fin 67) (huH : u ∈ H) (hpH : p ∈ H) (hu8 : bareDegree G u = 8)
    (hpSpokes : spokes G H p = 6) : ¬ Bare G u p := by
  intro hup
  have hUDegree := c.grade_eight_ordinary_degree_le_ten hSpokes huH hu8
  have hG := c.fourFree
  have hH9 := c.nine
  have hDegree := c.degree
  let L := (univ : Finset (Fin 67)) \ H
  let D := H.erase u
  let K := L ∪ {u}
  let C := L.filter (Bare G p)
  let A := insert u C
  have hC6 : C.card = 6 := hpSpokes
  have hCL : C ⊆ L := filter_subset _ _
  have huC : u ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 huH
  have hpK : p ∉ K := by
    intro hp
    rcases mem_union.mp hp with hpL | hpu'
    · exact (mem_sdiff.mp hpL).2 hpH
    · exact hup.1.ne (mem_singleton.mp hpu').symm
  have hD8 : D.card = 8 := by rw [show D = H.erase u by rfl, card_erase_of_mem huH, hH9]
  have hKComp : K = univ \ D := by
    ext x
    simp [K, L, D] <;> tauto
  have hK59 : K.card = 59 := by rw [hKComp]; simp [card_sdiff, hD8]
  have hC : G.IsIndepSet C := bareNeighbors_independent G L p
  have hMiss (x : Fin 67) (hx : x ∈ C) : ¬ G.Adj u x := by
    intro hux
    exact hup.2 ⟨x, hux.symm, (mem_filter.mp hx).2.1.symm⟩
  have hA : G.IsIndepSet A := indep_insert_of_misses hC hMiss
  have hAK : A ⊆ K := insert_subset (mem_union_right _ (mem_singleton_self _))
    (hCL.trans (subset_union_left))
  have hA7 : A.card = 7 := by simp [A, card_insert_of_notMem huC, hC6]
  have huA : u ∈ A := mem_insert_self _ _
  have hCenter : ordinaryContacts G K u ≤ 8 := by
    have hSpokeU := hSpokes u huH
    change bareContacts G (univ \ H) u ≤ 6 at hSpokeU
    have hBareSplit := eight_high_total_bare_degree_eq_low_add_high (G := G) H u
    have hBareHigh : 2 ≤ bareContacts G H u := by omega
    have hBareSub : H.filter (Bare G u) ⊆ D.filter (G.Adj u) := by
      intro x hx
      obtain ⟨hxH, hux⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hux.1.ne.symm, hxH⟩, hux.1⟩
    have h := card_le_card hBareSub
    change bareContacts G H u ≤ ordinaryContacts G D u at h
    have hSplit : ordinaryContacts G K u + ordinaryContacts G D u = G.degree u := by
      rw [hKComp]
      exact ordinary_degree_high_low_partition G D u
    omega
  have hOther (x : Fin 67) (hx : x ∈ A.erase u) : ordinaryContacts G K x ≤ 12 := by
    have hxC : x ∈ C := by
      have hxA := (mem_erase.mp hx).2
      rcases mem_insert.mp hxA with hxu | hxC
      · exact ((mem_erase.mp hx).1 hxu).elim
      · exact hxC
    have hxp : G.Adj x p := (mem_filter.mp hxC).2.1.symm
    have hSub : insert p (K.filter (G.Adj x)) ⊆ G.neighborFinset x := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact (G.mem_neighborFinset x _).mpr hxp
      · exact (G.mem_neighborFinset x y).mpr (mem_filter.mp hy).2
    have hpOut : p ∉ K.filter (G.Adj x) := fun h => hpK (mem_filter.mp h).1
    have h := card_le_card hSub
    rw [card_insert_of_notMem hpOut, G.card_neighborFinset_eq_degree] at h
    have hd := hDegree x
    change (K.filter (G.Adj x)).card ≤ 12
    omega
  obtain ⟨J, hJK, hJ, hJ8, huJ, hLost⟩ :=
    retained_anchor_induced_enlargement_59 hG hK59 hA hAK hA7 huA hCenter hOther
  have hCLost : (C \ J).card ≤ 1 := by
    have hSub : C \ J ⊆ A \ J := by
      intro x hx
      exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    exact (card_le_card hSub).trans hLost
  have hRetain : 5 ≤ (C ∩ J).card := by have h := card_sdiff_add_card_inter C J; omega
  have hMax (T : Finset (Fin 67)) (hTK : T ⊆ K) (hT : G.IsIndepSet T) : T.card ≤ 8 :=
    c.low_plus_center_independence_le_eight (fun v => (hGrade v).trans (by decide)) hTK hT
  have hDis : Disjoint D K := Finset.disjoint_left.mpr (by
    intro x hxD hxK
    rw [hKComp] at hxK
    exact (mem_sdiff.mp hxK).2 hxD)
  have hAllMeet (T : Finset (Fin 67)) (hTK : T ⊆ K) (hT : G.IsIndepSet T) (hT8 : T.card = 8)
      (v : Fin 67) (hv : v ∈ D) : 0 < ordinaryContacts G T v := by
    have hvT : v ∉ T := fun h => (Finset.disjoint_left.mp hDis) hv (hTK h)
    exact c.grade_eight_induced_eight_meets_omitted_highs hGrade hTK hT hT8
      v (mem_sdiff.mpr ⟨mem_of_mem_erase hv, hvT⟩)
  have hP : 5 ≤ ordinaryContacts G (J.erase u) p := by
    have hSub : C ∩ J ⊆ (J.erase u).filter (G.Adj p) := by
      intro x hx
      have hxC := (mem_inter.mp hx).1
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => huC (h ▸ hxC), (mem_inter.mp hx).2⟩,
        (mem_filter.mp hxC).2.1⟩
    exact hRetain.trans (card_le_card hSub)
  have hMeet (v : Fin 67) (hv : v ∈ H.erase u) (_ : ¬ G.Adj u v) :
      0 < ordinaryContacts G J v := hAllMeet J hJK hJ hJ8 v hv
  have hInternal := nine_high_induced_row_contacts_upper hH9 huH hpH hup.1 hDegree hJ8 huJ hJK hP hMeet
  change (∑ x ∈ J, ordinaryContacts G K x) ≤ 78 + G.degree u at hInternal
  have hInternal88 : (∑ x ∈ J, ordinaryContacts G K x) ≤ 88 := by omega
  have hDegreeSum : (∑ x ∈ J, G.degree x) ≤ 101 := by
    have hErase := sum_le_sum (s := J.erase u) (fun x _ => hDegree x)
    simp only [sum_const, smul_eq_mul] at hErase
    rw [card_erase_of_mem huJ, hJ8] at hErase
    have hSplit := sum_erase_add J (fun x => G.degree x) huJ
    omega
  obtain ⟨hQ, hTotal⟩ := induced_eight_59_private_contact_ledger hJ hJK hJ8 hK59 hKComp hMax
    hInternal88 hDegreeSum
  have hpD : p ∈ D := mem_erase.mpr ⟨hup.1.ne.symm, hpH⟩
  have hpSix : 6 ≤ ordinaryContacts G J p := by
    have hSub : insert u (C ∩ J) ⊆ J.filter (G.Adj p) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨huJ, hup.1.symm⟩
      · exact mem_filter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp hx).1).2.1⟩
    have huOut : u ∉ C ∩ J := fun h => huC (mem_inter.mp h).1
    have h := card_le_card hSub
    rw [card_insert_of_notMem huOut] at h
    change _ ≤ ordinaryContacts G J p at h
    omega
  have hJWidth : (J ∩ H).card ≤ 1 := by
    have hSub : J ∩ H ⊆ {u} := by
      intro v hv
      rcases mem_union.mp (hJK (mem_inter.mp hv).1) with hvL | hvU
      · exact ((mem_sdiff.mp hvL).2 (mem_inter.mp hv).2).elim
      · exact hvU
    simpa using card_le_card hSub
  have hNoThree (a : Fin 67) (ha : a ∈ J) (T : Finset (Fin 67)) (hTD : T ⊆ D)
      (hT3 : T.card = 3) (hI : G.IsIndepSet (J.erase a ∪ T : Finset (Fin 67))) : False := by
    have hDT : Disjoint (J.erase a) T := disjoint_left.mpr fun x hx hy =>
      (disjoint_left.mp hDis) (hTD hy) (hJK (mem_of_mem_erase hx))
    have hI10 : (J.erase a ∪ T).card = 10 := by
      rw [card_union_of_disjoint hDT, card_erase_of_mem ha, hJ8, hT3]
    have hSub : (J.erase a ∪ T) ∩ H ⊆ (J ∩ H) ∪ T := by
      intro x hx
      obtain ⟨hxU, hxH⟩ := mem_inter.mp hx
      rcases mem_union.mp hxU with hxJ | hxT
      · exact mem_union_left _ (mem_inter.mpr ⟨mem_of_mem_erase hxJ, hxH⟩)
      · exact mem_union_right _ hxT
    have hIWidth := (card_le_card hSub).trans (card_union_le _ _)
    have hMaxWidth := c.maximum_ten_width_ge_five_of_grade_eight hGrade hI hI10
    omega
  have hCap := induced_eight_59_private_singleton_cap_of_no_triple_replacement hG hNoThree
    hJ hJK hJ8 hDis hMax hAllMeet hQ
  exact induced_eight_59_private_singleton_conflict_of_cap hD8 (hAllMeet J hJK hJ hJ8)
    hCap hTotal hpD hpSix

#print axioms Context.grade_eight_no_six_spoke_neighbor

end
end Erdos151.Order67.NineHighTen
