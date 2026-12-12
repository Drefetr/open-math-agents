import Order67ThirteenHighTenLowTableLuna
import Order67DominatingEightPrivate

/-! Packing all ordinary-private fibers in the `(8,6)` row. -/
namespace Erdos151.Order67.RankTenLowDegreeLuna

open Finset SimpleGraph
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

/-- If an independent eight-row has two high anchors, its ordinary-private
vertices number at most 22. The bound uses the fiber weight inequality proved
for the dominated `(8,6)` bare row. -/
theorem grade_eight_six_private_total_upper
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (hAlpha : G.indepNum=10)
    (hGrade : ∀ v∈H, bareDegree G v≤8) {u : Fin 67} {J : Finset (Fin 67)}
    (hJ8 : J.card=8) (hJH : (J∩H).card=2)
    (hCenter : u∈H\J) (hBareCenter : ∀ a∈J, Bare G u a)
    (hGradeU : bareDegree G u=8) (hSpokesU : ElevenHighThirteen.spokes G H u=6) :
    (AtMostFiveHigh.oneContact G J (univ\J)).card≤22 := by
  classical
  have hJEq : J=univ.filter (Bare G u) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,hBareCenter x hx⟩
    · rw [hJ8]
      change (univ.filter (Bare G u)).card≤8
      simpa [bareDegree] using hGradeU.le
  let Fsum : ℕ := ∑ a ∈ J, (AtMostFiveHigh.fiber G J (univ\J) a).card
  let Qsum : ℕ := ∑ a ∈ J, ((AtMostFiveHigh.fiber G J (univ\J) a)∩H).card
  have hWeight (a : Fin 67) (ha : a∈J) :
      5*(AtMostFiveHigh.fiber G J (univ\J) a).card ≤
        10+3*((AtMostFiveHigh.fiber G J (univ\J) a)∩H).card := by
    have hau : a∈univ.filter (Bare G u) := mem_filter.mpr ⟨mem_univ _,hBareCenter a ha⟩
    rw [hJEq] at ha ⊢
    simpa [hJEq] using grade_eight_six_private_fiber_weight_bound
      ctx hH hAlpha hGrade hGradeU hSpokesU hau
  have hSumWeight : 5*Fsum≤10*J.card+3*Qsum := by
    dsimp [Fsum,Qsum]
    calc
      5*(∑ a ∈ J, (AtMostFiveHigh.fiber G J (univ\J) a).card) ≤
          ∑ a ∈ J, (10+3*((AtMostFiveHigh.fiber G J (univ\J) a)∩H).card) := by
            calc
              5*(∑ a ∈ J, (AtMostFiveHigh.fiber G J (univ\J) a).card) =
                  ∑ a ∈ J, 5*(AtMostFiveHigh.fiber G J (univ\J) a).card := by simp [Finset.mul_sum]
              _ ≤ ∑ a ∈ J, (10+3*((AtMostFiveHigh.fiber G J (univ\J) a)∩H).card) :=
                sum_le_sum (fun a ha => hWeight a ha)
      _ = 10*J.card+3*(∑ a ∈ J, ((AtMostFiveHigh.fiber G J (univ\J) a)∩H).card) := by
            simp [Finset.sum_add_distrib, Finset.mul_sum, Nat.mul_comm]
  have hQeq : Qsum=(AtMostFiveHigh.oneContact G J (H\J)).card := by
    dsimp [Qsum]
    have hFib (a : Fin 67) :
        (AtMostFiveHigh.fiber G J (univ\J) a)∩H =
          AtMostFiveHigh.fiber G J (H\J) a := by
      ext x
      simp [AtMostFiveHigh.fiber, and_assoc, and_left_comm, and_comm]
    simp_rw [hFib]
    exact AtMostFiveHigh.sum_fiber_sizes G J (H\J)
  have huNot : u∉AtMostFiveHigh.oneContact G J (H\J) := by
    intro huP
    have hOne := (mem_filter.mp huP).2
    have hEight : AtMostFiveHigh.ordinaryContacts G J u=8 := by
      change (J.filter (G.Adj u)).card=8
      have hAll : J.filter (G.Adj u)=J := by
        apply filter_eq_self.mpr
        intro a ha
        exact (hBareCenter a ha).1
      rw [hAll,hJ8]
    omega
  have hAvail : (H\J).card=11 := by
    have hCard := card_sdiff_add_card_inter H J
    have hJH' : (H∩J).card=2 := by simpa [inter_comm] using hJH
    rw [hJH',hH] at hCard
    omega
  have hQcap : Qsum≤10 := by
    rw [hQeq]
    have hSub : AtMostFiveHigh.oneContact G J (H\J)⊆(H\J).erase u := by
      intro x hx
      exact mem_erase.mpr ⟨by intro e; subst x; exact huNot hx,filter_subset _ _ hx⟩
    have hCard := card_le_card hSub
    have huAvail : u∈H\J := hCenter
    rw [card_erase_of_mem huAvail,hAvail] at hCard
    exact hCard
  have hFsum : Fsum=(AtMostFiveHigh.oneContact G J (univ\J)).card := by
    dsimp [Fsum]
    exact AtMostFiveHigh.sum_fiber_sizes G J (univ\J)
  have hBound : 5*Fsum≤110 := by
    rw [hJ8] at hSumWeight
    omega
  rw [hFsum] at hBound
  omega

#print axioms grade_eight_six_private_total_upper

/-- Domination plus the `(8,6)` fiber cap forces the two old high anchors to
have combined ordinary degree at least 24. -/
theorem grade_eight_six_anchor_degree_sum_lower
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (hAlpha : G.indepNum=10)
    (hGrade : ∀ v∈H, bareDegree G v≤8) {u : Fin 67} {J : Finset (Fin 67)}
    (hJ8 : J.card=8) (hJH : (J∩H).card=2) (hJind : G.IsIndepSet J)
    (hCenter : u∈H\J)
    (hBareCenter : ∀ a∈J, Bare G u a)
    (hGradeU : bareDegree G u=8) (hSpokesU : ElevenHighThirteen.spokes G H u=6)
    (hLowDegree : ∀ a∈J\H, G.degree a≤13) :
    24≤(∑ a ∈ J∩H, G.degree a) := by
  classical
  have hPrivateUp := grade_eight_six_private_total_upper ctx hH hAlpha hGrade
    hJ8 hJH hCenter hBareCenter hGradeU hSpokesU
  have hJEq : J=univ.filter (Bare G u) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,hBareCenter x hx⟩
    · rw [hJ8]
      change (univ.filter (Bare G u)).card≤8
      simpa [bareDegree] using hGradeU.le
  have hDomActual := grade_eight_six_bare_row_dominates ctx hH hAlpha hGrade
    (mem_sdiff.mp hCenter).1 hGradeU hSpokesU
  have hDom : ∀ x∉J, ∃ a∈J, G.Adj x a := by
    intro x hx
    have hx' : x∉univ.filter (Bare G u) := by simpa [hJEq] using hx
    obtain ⟨a,ha,hadj⟩ := hDomActual x hx'
    exact ⟨a,by simpa [hJEq] using ha,hadj⟩
  have hOrd := Erdos151.Order67.ordinary_private_card_add_degree_sum hJind hDom
  change (∑ a ∈ J, G.degree a) +
      (AtMostFiveHigh.oneContact G J (univ\J)).card =
    2*(67-J.card)+∑ x ∈ univ\J, ((J.filter (G.Adj x)).card-2) at hOrd
  have hCenterOutside : u∈univ\J :=
    mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hCenter).2⟩
  have hAllCenter : J.filter (G.Adj u)=J := by
    apply filter_eq_self.mpr
    intro a ha
    exact (hBareCenter a ha).1
  have hExcess : 6≤∑ x ∈ univ\J, ((J.filter (G.Adj x)).card-2) := by
    have h := single_le_sum (f:=fun x => (J.filter (G.Adj x)).card-2)
      (fun _ _ => Nat.zero_le _) hCenterOutside
    simpa [hAllCenter,hJ8] using h
  have hCardLow : (J\H).card=6 := by
    have hSplit := card_sdiff_add_card_inter J H
    rw [hJ8,hJH] at hSplit
    omega
  have hLowSum : (∑ a ∈ J\H, G.degree a)≤78 := by
    calc
      _ ≤ ∑ _a ∈ J\H, (13:Nat) := sum_le_sum (fun a ha => hLowDegree a ha)
      _ = 78 := by simp [hCardLow]
  have hDegreeSplit : (∑ a ∈ J, G.degree a) =
      (∑ a ∈ J\H, G.degree a)+(∑ a ∈ J∩H, G.degree a) := by
    have h := sum_sdiff (f:=fun a => G.degree a) (show J∩H⊆J from inter_subset_left)
    rw [sdiff_inter_self_left] at h
    exact h.symm
  have hTotalLower : 124≤(∑ a ∈ J, G.degree a)+
      (AtMostFiveHigh.oneContact G J (univ\J)).card := by
    rw [hJ8] at hOrd
    omega
  rw [hDegreeSplit] at hTotalLower
  have hHighPlusPrivate : 46≤(∑ a ∈ J∩H, G.degree a)+
      (AtMostFiveHigh.oneContact G J (univ\J)).card := by omega
  omega

#print axioms grade_eight_six_anchor_degree_sum_lower

/-- The anchor degree lower bound and the ordinary high-row inequality rule out
grade eight at either of the two high anchors. -/
theorem grade_eight_six_old_anchors_grade_le_seven
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (hAlpha : G.indepNum=10)
    (hGrade : ∀ v∈H, 6≤bareDegree G v ∧ bareDegree G v≤8)
    (hDegreeEight : ∀ v∈H, bareDegree G v=8→G.degree v≤10)
    {u : Fin 67} {J : Finset (Fin 67)} (hJ8 : J.card=8) (hJH : (J∩H).card=2)
    (hJind : G.IsIndepSet J) (hCenter : u∈H\J)
    (hBareCenter : ∀ a∈J, Bare G u a)
    (hGradeU : bareDegree G u=8) (hSpokesU : ElevenHighThirteen.spokes G H u=6) :
    ∀ a∈J∩H, bareDegree G a≤7 := by
  classical
  have hLowDegree (a : Fin 67) (ha : a∈J\H) : G.degree a≤13 := by
    simpa using ctx.no14 (G.neighborFinset a)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G ctx.fourFree a)
  have hSumLower := grade_eight_six_anchor_degree_sum_lower ctx hH hAlpha
    (fun v hv => (hGrade v hv).2) hJ8 hJH hJind hCenter hBareCenter hGradeU hSpokesU hLowDegree
  have hD13 (x : Fin 67) : G.degree x≤13 := by
    simpa using ctx.no14 (G.neighborFinset x)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G ctx.fourFree x)
  intro a ha
  have haHigh : a∈H := (mem_inter.mp ha).2
  have hEraseSum : (∑ x ∈ (J∩H).erase a, G.degree x)≤13 := by
    calc
      _ ≤ ∑ _x ∈ (J∩H).erase a, (13:Nat) :=
        sum_le_sum (fun x hx => hD13 x)
      _ = 13 := by rw [sum_const,smul_eq_mul,card_erase_of_mem ha,hJH]
  have hEraseCut := sum_erase_add (J∩H) (fun x => G.degree x) ha
  have hAdegree : 11≤G.degree a := by omega
  have hGradeA := hGrade a haHigh
  by_contra! hb7
  have hb8 : bareDegree G a=8 := by omega
  have hDegEight := hDegreeEight a haHigh hb8
  omega

private theorem raw_sum_bound_with_two_old_highs
    (ctx : ManyHigh.Context G H) (hGrade : ∀ v∈H, bareDegree G v≤8)
    {S Old : Finset (Fin 67)} (hOld : Old⊆S∩H) (hOld2 : Old.card=2)
    (hOldGrade : ∀ v∈Old, bareDegree G v≤7) :
    (∑ v∈S, bareDegree G v)+2≤5*S.card+3*(S∩H).card := by
  classical
  have hLow : ∀ v∉H, bareDegree G v≤5 := ctx.lowGrade
  have hOldHi : Old⊆S∩H := hOld
  have hOldInS : Old⊆S := hOld.trans inter_subset_left
  have hOldInH : Old⊆H := hOld.trans inter_subset_right
  have hLowSum : (∑ v∈S\H, bareDegree G v)≤5*(S\H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s:=S\H)
      (fun v hv => hLow v (mem_sdiff.mp hv).2)
  have hOldSum : (∑ v∈Old, bareDegree G v)≤7*Old.card := by
    simpa [Nat.mul_comm] using sum_le_sum (s:=Old) hOldGrade
  have hRestHigh : (∑ v∈(S∩H)\Old, bareDegree G v)≤8*((S∩H)\Old).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s:=(S∩H)\Old)
      (fun v hv => hGrade v (mem_inter.mp (mem_sdiff.mp hv).1).2)
  have hHighSum : (∑ v∈S∩H, bareDegree G v)≤
      7*Old.card+8*((S∩H)\Old).card := by
    have hCut := sum_sdiff (f:=bareDegree G) (show Old⊆S∩H from hOld)
    omega
  have hDegreeSplit : (∑ v∈S, bareDegree G v)=
      (∑ v∈S\H, bareDegree G v)+(∑ v∈S∩H, bareDegree G v) := by
    have hCut := sum_sdiff (f:=bareDegree G) (show S∩H⊆S from inter_subset_left)
    rw [sdiff_inter_self_left] at hCut
    exact hCut.symm
  have hCardLow : (S\H).card+(S∩H).card=S.card := card_sdiff_add_card_inter S H
  have hCardHigh : Old.card+((S∩H)\Old).card=(S∩H).card := by
    have h := card_sdiff_add_card_inter (S∩H) Old
    have hEq : (S∩H)∩Old=Old := inter_eq_right.mpr hOld
    rw [hEq] at h
    omega
  omega

private theorem raw_sum_bound_under_grade_eight
    (ctx : ManyHigh.Context G H) (hGrade : ∀ v∈H, bareDegree G v≤8)
    (S : Finset (Fin 67)) :
    (∑ v∈S, bareDegree G v)≤5*S.card+3*(S∩H).card := by
  have hLowSum : (∑ v∈S\H, bareDegree G v)≤5*(S\H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s:=S\H)
      (fun v hv => ctx.lowGrade v (mem_sdiff.mp hv).2)
  have hHighSum : (∑ v∈S∩H, bareDegree G v)≤8*(S∩H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s:=S∩H)
      (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hSplit := sum_sdiff (f:=bareDegree G) (show S∩H⊆S from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hCard := card_sdiff_add_card_inter S H
  omega

/-- Every ordinary-private fiber in the `(8,6)` row is a clique once its two
old high anchors have dropped to grade seven. -/
theorem grade_eight_six_private_fibers_clique
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (hAlpha : G.indepNum=10)
    (hGrade : ∀ v∈H, bareDegree G v≤8)
    {u : Fin 67} {J : Finset (Fin 67)}
    (hOldGrade : ∀ v∈J∩H, bareDegree G v≤7)
    (hJ8 : J.card=8) (hJH : (J∩H).card=2) (hJind : G.IsIndepSet J)
    (hCenter : u∈H\J) (hBareCenter : ∀ a∈J, Bare G u a)
    (hGradeU : bareDegree G u=8) (hSpokesU : ElevenHighThirteen.spokes G H u=6) :
    ∀ a∈J, ∀ x∈AtMostFiveHigh.fiber G J (univ\J) a,
      ∀ y∈AtMostFiveHigh.fiber G J (univ\J) a, x≠y→G.Adj x y := by
  classical
  have hJEq : J=univ.filter (Bare G u) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,hBareCenter x hx⟩
    · rw [hJ8]
      change (univ.filter (Bare G u)).card≤8
      simpa [bareDegree] using hGradeU.le
  have hCenterBare := grade_eight_six_bare_row_dominates ctx hH hAlpha hGrade
    (mem_sdiff.mp hCenter).1 hGradeU hSpokesU
  intro a ha x hx y hy hxy
  have hxOut : x∉J := (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hyOut : y∉J := (mem_sdiff.mp (mem_filter.mp hy).1).2
  have hPrivX := AtMostFiveHigh.fiber_private hx hxOut
  have hPrivY := AtMostFiveHigh.fiber_private hy hyOut
  by_contra hNot
  by_cases hLow : x∉H ∨ y∉H
  · have hPair := grade_eight_six_private_pair_high ctx hH hAlpha hGrade
      (by simpa [hJEq] using hJind)
      hGradeU hSpokesU (by simpa [hJEq] using ha)
      (by simpa [hJEq] using hPrivX) (by simpa [hJEq] using hPrivY) hxy hNot hLow
    rcases hLow with hxLow|hyLow
    · exact hxLow hPair.1
    · exact hyLow hPair.2
  · have hxHigh : x∈H := by tauto
    have hyHigh : y∈H := by tauto
    let I := insert x (insert y (J.erase a))
    have hIind : G.IsIndepSet I := by
      have h := AtMostFiveHigh.swap_two (G:=G) hJind ha hPrivX hPrivY hxy
        (by intro hadj; exact hNot hadj)
      simpa [I] using h.1
    have hI9 : I.card=9 := by
      have hJ' : J.card=8 := hJ8
      obtain ⟨_,hsz⟩ := AtMostFiveHigh.swap_two (G:=G) hJind ha
        hPrivX hPrivY hxy (by intro hadj; exact hNot hadj)
      dsimp [I]
      rw [hsz,hJ']
    have hOldInI (z : Fin 67) (hz : z∈J∩H) (hza : z≠a) : z∈I := by
      exact mem_insert_of_mem (mem_insert_of_mem
        (mem_erase.mpr ⟨hza,(mem_inter.mp hz).1⟩))
    have hIwidth : (I∩H).card≤4 := by
      have hSub : I∩H⊆(J∩H)∪({x,y}∩H) := by
        intro z hz
        obtain ⟨hzI,hzH⟩ := mem_inter.mp hz
        simp only [I,mem_insert] at hzI
        rcases hzI with rfl|hzI
        · exact mem_union_right _ (mem_inter.mpr ⟨by simp,hzH⟩)
        rcases hzI with rfl|hzJ
        · exact mem_union_right _ (mem_inter.mpr ⟨by simp,hzH⟩)
        · exact mem_union_left _ (mem_inter.mpr ⟨mem_of_mem_erase hzJ,hzH⟩)
      calc
        (I∩H).card≤((J∩H)∪({x,y}∩H)).card := card_le_card hSub
        _ ≤ (J∩H).card+({x,y}∩H).card := card_union_le _ _
        _ ≤ 4 := by
          have hp : ({x,y}∩H).card≤2 :=
            (card_le_card inter_subset_left).trans (by simp [hxy])
          omega
    have hKeepI : 7≤bareContacts G I u := by
      have hSub : J.erase a⊆I.filter (Bare G u) := by
        intro z hz
        have hzJ : z∈J := mem_of_mem_erase hz
        exact mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hz),hBareCenter z hzJ⟩
      have hErase : (J.erase a).card=7 := by rw [card_erase_of_mem (by simpa using ha),hJ8]
      change 7≤(I.filter (Bare G u)).card
      rw [← hErase]
      exact card_le_card hSub
    by_cases haHigh : a∈H
    · have haIH : a∈J∩H := mem_inter.mpr ⟨ha,haHigh⟩
      have hEraseEq : (J.erase a)∩H=(J∩H).erase a := by ext z; simp [and_comm]
      have hOldRemain : ((J.erase a)∩H).card≤1 := by
        rw [hEraseEq,card_erase_of_mem haIH,hJH]
      have hPairHi : ({x,y}∩H).card≤2 := by calc
        _ ≤ ({x,y}:Finset (Fin 67)).card := card_le_card inter_subset_left
        _ = 2 := by simp [hxy]
      have hSub : I∩H⊆((J.erase a)∩H)∪({x,y}∩H) := by
        intro z hz
        obtain ⟨hzI,hzH⟩ := mem_inter.mp hz
        simp only [I,mem_insert] at hzI
        rcases hzI with rfl|hzI
        · exact mem_union_right _ (mem_inter.mpr ⟨by simp,hzH⟩)
        rcases hzI with rfl|hzJ
        · exact mem_union_right _ (mem_inter.mpr ⟨by simp,hzH⟩)
        · exact mem_union_left _ (mem_inter.mpr ⟨hzJ,hzH⟩)
      have hWidth3 : (I∩H).card≤3 := by
        calc
          _ ≤ (((J.erase a)∩H)∪({x,y}∩H)).card := card_le_card hSub
          _ ≤ ((J.erase a)∩H).card+({x,y}∩H).card := card_union_le _ _
          _ ≤ 3 := by omega
      exact False.elim (nine_width_three_retaining_seven_impossible ctx hH hAlpha hGrade
        hIind hI9 hWidth3 hKeepI)
    · have hOldSub : J∩H⊆I∩H := by
        intro z hz
        have hza : z≠a := by intro e; subst z; exact haHigh (mem_inter.mp hz).2
        exact mem_inter.mpr ⟨hOldInI z hz hza,(mem_inter.mp hz).2⟩
      have hRawI : (∑ z∈I,bareDegree G z)+2≤5*I.card+3*(I∩H).card :=
        raw_sum_bound_with_two_old_highs ctx hGrade hOldSub hJH hOldGrade
      have hIRaw : (∑ z∈I,bareDegree G z)≤55 := by omega
      have hRootOut : u∉I := by
        intro huI
        have hPos : 0<bareContacts G I u := by omega
        obtain ⟨z,hz⟩ := card_pos.mp (by simpa [bareContacts] using hPos)
        have hAdj := (mem_filter.mp hz).2.1
        exact hIind huI (mem_filter.mp hz).1
          (by intro e; subst z; exact G.loopless.irrefl _ hAdj) hAdj
      have hExI : 5≤∑ z∈univ\I,(bareContacts G I z-2) := by
        have h := single_le_sum (f:=fun z=>bareContacts G I z-2)
          (fun _ _=>Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hRootOut⟩)
        omega
      have hNotLocal : ¬OrdinaryLocal G I := by
        intro hLoc
        have hFloor := effective_floor_at_local_nine ctx.fourFree ctx.no14 hIind hLoc hI9
        have hEq := bareDegree_sum_eq_effective_add_excess hIind
        change (∑ z∈I,bareDegree G z)=
          (∑ z∈univ\I,min (bareContacts G I z) 2)+
            ∑ z∈univ\I,(bareContacts G I z-2) at hEq
        omega
      obtain ⟨K,hKind,hStep⟩ := exists_ordinary_enlargement_step hIind hNotLocal
      have hK10 : K.card=10 := by rw [hStep.size,hI9]
      have hKLoc := ordinary_local_of_maximum_independent hKind (hK10.trans hAlpha.symm)
      have hKFloor := effective_floor_at_local_ten ctx.fourFree ctx.no14 hKind hKLoc hK10
      have hKWidth : (K∩H).card≤6 := by
        have hStepWidth := AtMostFiveHigh.step_high_bound (H:=H) hStep
        omega
      have hKKeep : 6≤bareContacts G K u := by
        let C := I.filter (Bare G u)
        have hC7 : C.card≥7 := by simpa [C,bareContacts] using hKeepI
        have hLost : (C\K).card≤1 := by
          have hSub : C\K⊆I\K := by
            intro z hz
            exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hz).1).1,(mem_sdiff.mp hz).2⟩
          exact (card_le_card hSub).trans hStep.lost
        have hCut := card_sdiff_add_card_inter C K
        have hSubBare : C∩K⊆K.filter (Bare G u) := by
          intro z hz
          exact mem_filter.mpr ⟨(mem_inter.mp hz).2,(mem_filter.mp (mem_inter.mp hz).1).2⟩
        change 6≤(K.filter (Bare G u)).card
        have hInter : (C∩K).card≤(K.filter (Bare G u)).card := card_le_card hSubBare
        omega
      have hKOutside : u∉K := by
        intro huK
        have hPos : 0<bareContacts G K u := by omega
        obtain ⟨z,hz⟩ := card_pos.mp (by simpa [bareContacts] using hPos)
        have hAdj := (mem_filter.mp hz).2.1
        exact hKind huK (mem_filter.mp hz).1
          (by intro e; subst z; exact G.loopless.irrefl _ hAdj) hAdj
      have hKEx : 4≤∑ z∈univ\K,(bareContacts G K z-2) := by
        have h := single_le_sum (f:=fun z=>bareContacts G K z-2)
          (fun _ _=>Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hKOutside⟩)
        omega
      have hKRaw : (∑ z∈K,bareDegree G z)≤66 := by
        by_cases hKWidth5 : (K∩H).card≤5
        · have hRaw := raw_sum_bound_under_grade_eight ctx hGrade K
          omega
        · have hKOld : J∩H⊆K∩H := by
            by_contra hFail
            obtain ⟨v,hv,hvK⟩ := not_subset.mp hFail
            have hNew : (K\I).card≤2 := by
              have hCardKI := card_sdiff_add_card_inter K I
              have hCardIK := card_sdiff_add_card_inter I K
              rw [inter_comm K I] at hCardKI
              have hLost := hStep.lost
              rw [hK10] at hCardKI
              rw [hI9] at hCardIK
              omega
            have hSub : K∩H⊆((I∩H).erase v)∪(K\I) := by
              intro z hz
              by_cases hzI : z∈I
              · have hzIH : z∈I∩H := mem_inter.mpr ⟨hzI,(mem_inter.mp hz).2⟩
                have hzv : z≠v := by intro e; subst z; exact hvK hz
                exact mem_union_left _ (mem_erase.mpr ⟨hzv,hzIH⟩)
              · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hz).1,hzI⟩)
            have hEraseCard : ((I∩H).erase v).card≤3 := by
              have hvIH : v∈I∩H := hOldSub hv
              rw [card_erase_of_mem hvIH]
              omega
            have hContr : (K∩H).card≤5 := by
              calc
                _≤(((I∩H).erase v)∪(K\I)).card := card_le_card hSub
                _≤((I∩H).erase v).card+(K\I).card := card_union_le _ _
                _≤5 := by omega
            omega
          have hRaw := raw_sum_bound_with_two_old_highs ctx hGrade hKOld hJH hOldGrade
          omega
      have hKRawEq := bareDegree_sum_eq_effective_add_excess hKind
      change (∑ z∈K,bareDegree G z)=
        (∑ z∈univ\K,min (bareContacts G K z) 2)+
          ∑ z∈univ\K,(bareContacts G K z-2) at hKRawEq
      omega

#print axioms grade_eight_six_private_fibers_clique

/-- The all-old `(8,6)` profile is impossible: its private fibers are cliques,
so they hold at most sixteen vertices, while domination requires at least twenty. -/
theorem grade_eight_six_impossible
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (hAlpha : G.indepNum=10)
    (hGrade : ∀ v∈H, 6≤bareDegree G v ∧ bareDegree G v≤8)
    (hDegreeEight : ∀ v∈H, bareDegree G v=8→G.degree v≤10)
    {u : Fin 67} {J : Finset (Fin 67)}
    (hJ8 : J.card=8) (hJH : (J∩H).card=2) (hJind : G.IsIndepSet J)
    (hCenter : u∈H\J) (hBareCenter : ∀ a∈J, Bare G u a)
    (hGradeU : bareDegree G u=8) (hSpokesU : ElevenHighThirteen.spokes G H u=6) : False := by
  classical
  have hOldGrade : ∀ v∈J∩H, bareDegree G v≤7 :=
    grade_eight_six_old_anchors_grade_le_seven ctx hH hAlpha hGrade hDegreeEight
      hJ8 hJH hJind hCenter hBareCenter hGradeU hSpokesU
  have hClique := grade_eight_six_private_fibers_clique ctx hH hAlpha
    (fun v hv => (hGrade v hv).2) hOldGrade hJ8 hJH hJind hCenter
    hBareCenter hGradeU hSpokesU
  have hFibCap (a : Fin 67) (ha : a∈J) :
      (AtMostFiveHigh.fiber G J (univ\J) a).card≤2 :=
    AtMostFiveHigh.fiber_card_le_two ctx.fourFree (hClique a ha)
  have hPrivateUpper : (AtMostFiveHigh.oneContact G J (univ\J)).card≤16 := by
    rw [← AtMostFiveHigh.sum_fiber_sizes]
    calc
      _ ≤ ∑ _a ∈ J, (2:Nat) := sum_le_sum (fun a ha => hFibCap a ha)
      _ = 16 := by simp [hJ8]
  have hJEq : J=univ.filter (Bare G u) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,hBareCenter x hx⟩
    · rw [hJ8]
      change (univ.filter (Bare G u)).card≤8
      simpa [bareDegree] using hGradeU.le
  have hDomActual := grade_eight_six_bare_row_dominates ctx hH hAlpha
    (fun v hv => (hGrade v hv).2) (mem_sdiff.mp hCenter).1 hGradeU hSpokesU
  have hDom : ∀ x∉J, ∃ a∈J, G.Adj x a := by
    intro x hx
    have hx' : x∉univ.filter (Bare G u) := by simpa [hJEq] using hx
    obtain ⟨a,ha,hadj⟩ := hDomActual x hx'
    exact ⟨a,by simpa [hJEq] using ha,hadj⟩
  have hDegreeCap (a : Fin 67) : G.degree a≤13 := by
    simpa using ctx.no14 (G.neighborFinset a)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G ctx.fourFree a)
  have hPrivateLower := Erdos151.Order67.dominating_eight_private_holders
    hJ8 hJind (mem_sdiff.mp hCenter).2 hDom (fun a ha => (hBareCenter a ha).1)
    (fun a _ => hDegreeCap a)
  change 20≤(AtMostFiveHigh.oneContact G J (univ\J)).card at hPrivateLower
  omega

#print axioms grade_eight_six_impossible

/-- Actual-graph specialization for a high vertex in the `(8,6)` row. -/
theorem no_high_grade_eight_six
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (hAlpha : G.indepNum=10)
    (hHigh : ∀ v∈H, 6≤bareDegree G v)
    (hGrade : ∀ v∈H, bareDegree G v≤8)
    (hDegreeEight : ∀ v∈H, bareDegree G v=8→G.degree v≤10)
    {u : Fin 67} (hu : u∈H) (hb : bareDegree G u=8)
    (hc : ElevenHighThirteen.spokes G H u=6) : False := by
  classical
  let J : Finset (Fin 67) := univ.filter (Bare G u)
  have hJ8 : J.card=8 := by simpa [J,bareDegree] using hb
  have hJind : G.IsIndepSet J := by simpa [J] using bareNeighbors_independent G univ u
  have hCenter : u∈H\J := by
    apply mem_sdiff.mpr
    refine ⟨hu,?_⟩
    intro huJ
    exact G.loopless.irrefl _ (mem_filter.mp huJ).2.1
  have hBare (a : Fin 67) (ha : a∈J) : Bare G u a := (mem_filter.mp ha).2
  have hJH : (J∩H).card=2 := by
    have hEq : (J∩H).card=bareContacts G H u := by
      have hSet : J∩H=H.filter (Bare G u) := by ext x; simp [J,and_comm]
      rw [hSet]
      rfl
    have hSplit := ElevenHighThirteen.bare_grade_spoke_split (G:=G) (H:=H) u
    rw [hb,hc] at hSplit
    rw [hEq]
    omega
  exact grade_eight_six_impossible ctx hH hAlpha
    (fun v hv => ⟨hHigh v hv,hGrade v hv⟩) hDegreeEight hJ8 hJH hJind
    hCenter hBare hb hc

#print axioms no_high_grade_eight_six

#print axioms raw_sum_bound_with_two_old_highs

#print axioms grade_eight_six_old_anchors_grade_le_seven

end Erdos151.Order67.RankTenLowDegreeLuna
