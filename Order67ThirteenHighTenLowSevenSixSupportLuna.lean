import Order67ThirteenHighTenLowDegreeGraphLuna
import Order67ThirteenHighNineGradeSevenSpokesFive

/-! Low-seven domination and incidence support for the thirteen-high branch. -/
namespace Erdos151.Order67.RankTenLowDegreeLuna

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private fiber_card_le_two oneContact ordinaryContacts sum_fiber_sizes swap_two)
open ElevenHighThirteen (effective lows)
open Erdos151.Order67.ThirteenHighTen
open Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem low_grade_eight_bare_sum_cap
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 8) (I : Finset (Fin 67)) :
    (∑ v ∈ I, bareDegree G v) ≤ 5*I.card+3*(I∩H).card := by
  have hHighSum : (∑ v ∈ I∩H, bareDegree G v) ≤ 8*(I∩H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := I∩H) (fun v hv => hHigh v (mem_inter.mp hv).2)
  have hLowSum : (∑ v ∈ I\H, bareDegree G v) ≤ 5*(I\H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := I\H) (fun v hv => hLow v (mem_sdiff.mp hv).2)
  have hSplit := sum_sdiff (f := bareDegree G) (show I∩H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hCard := card_sdiff_add_card_inter I H
  omega

theorem nine_width_two_retaining_six_impossible
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {J : Finset (Fin 67)} {u : Fin 67} (hJ : G.IsIndepSet J) (hJ9 : J.card=9)
    (hWidth : (J∩H).card≤2) (hKeep : 6≤bareContacts G J u) : False := by
  have hLow : ∀ v ∉ H, bareDegree G v≤5 := ctx.lowGrade
  have huJ : u∉J := by
    intro huJ
    have hpos : 0<(J.filter (Bare G u)).card := by change 0<bareContacts G J u; omega
    obtain ⟨z,hz⟩ := card_pos.mp hpos
    exact hJ huJ (mem_filter.mp hz).1 ((mem_filter.mp hz).2.1).ne ((mem_filter.mp hz).2.1)
  have hLocal : ¬ OrdinaryLocal G J := by
    intro hLoc
    have hFloor := effective_floor_at_local_nine ctx.fourFree ctx.no14 hJ hLoc hJ9
    have hRaw := low_grade_eight_bare_sum_cap hLow hGrade J
    have hRawEq := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ v ∈ J,bareDegree G v)=
      (∑ z ∈ univ\J,min (bareContacts G J z) 2)+∑ z ∈ univ\J,(bareContacts G J z-2) at hRawEq
    omega
  obtain ⟨K,hK,hStep⟩ := exists_ordinary_enlargement_step hJ hLocal
  have hK10 : K.card=10 := by rw [hStep.size,hJ9]
  have hKLoc := ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
  have hFloor := effective_floor_at_local_ten ctx.fourFree ctx.no14 hK hKLoc hK10
  have hWidthK : (K∩H).card≤4 := by
    have hw := AtMostFiveHigh.step_high_bound (H:=H) hStep
    omega
  let C := J.filter (Bare G u)
  have hKeepK : 5≤bareContacts G K u := by
    have hC : 6≤C.card := by simpa [C,bareContacts] using hKeep
    have hLost : (C\K).card≤1 :=
      (card_le_card (sdiff_subset_sdiff_left K (filter_subset (Bare G u) J))).trans hStep.lost
    have hpart : (C\K).card+(C∩K).card=C.card := card_sdiff_add_card_inter C K
    have hinter : (C∩K).card≤bareContacts G K u := by
      change (C∩K).card≤(K.filter (Bare G u)).card
      apply card_le_card
      intro z hz
      have hzC : z∈C := (mem_inter.mp hz).1
      have hzBare : Bare G u z := by simpa [C] using (mem_filter.mp hzC).2
      exact mem_filter.mpr ⟨(mem_inter.mp hz).2,hzBare⟩
    change 5≤(K.filter (Bare G u)).card
    have hinter' : (C∩K).card≤(K.filter (Bare G u)).card := by simpa [bareContacts] using hinter
    have hFive : 5≤(K.filter (Bare G u)).card := by omega
    simpa [bareContacts] using hFive
  have huK : u∉K := by
    intro h
    have hpos : 0<(K.filter (Bare G u)).card := by change 0<bareContacts G K u; omega
    obtain ⟨z,hz⟩ := card_pos.mp hpos
    exact hK h (mem_filter.mp hz).1 ((mem_filter.mp hz).2.1).ne ((mem_filter.mp hz).2.1)
  have hExcess : 3≤∑ z ∈ univ\K,(bareContacts G K z-2) := by
    have hsingle := single_le_sum (s:=univ\K) (f:=fun z=>bareContacts G K z-2)
      (fun _ _=>Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,huK⟩)
    omega
  have hRawK := low_grade_eight_bare_sum_cap hLow hGrade K
  have hRawEq := bareDegree_sum_eq_effective_add_excess hK
  change (∑ z ∈ K,bareDegree G z)=
    (∑ z ∈ univ\K,min (bareContacts G K z) 2)+∑ z ∈ univ\K,(bareContacts G K z-2) at hRawEq
  omega

/-- A low independent seven retaining six bare spokes is impossible.  If it
cannot be enlarged among lows, low-private fibres have size at most two; their
incidence count, together with high contacts, exceeds seven times the degree cap. -/
theorem low_seven_no_six_spokes
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (hAlpha : G.indepNum=10)
    (hGrade : ∀ v∈H, bareDegree G v≤8)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ7 : J.card=7)
    (hJL : J⊆lows H) {u : Fin 67} (huH : u∈H) (hKeep : 6≤bareContacts G J u) : False := by
  classical
  let O : Finset (Fin 67) := lows H \ J
  have hLow : ∀ v∉H, bareDegree G v≤5 := ctx.lowGrade
  have hDegree (v : Fin 67) : G.degree v≤13 := by
    simpa using ctx.no14 (G.neighborFinset v)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G ctx.fourFree v)
  have hDom (x : Fin 67) (hx : x∈O) : ∃ a∈J, G.Adj x a := by
    change x∈lows H\J at hx
    by_contra hmiss
    push Not at hmiss
    have hIns : G.IsIndepSet (↑(insert x J) : Set (Fin 67)) := by
      simpa using indep_insert_of_misses hJ hmiss
    have hxJ : x∉J := (mem_sdiff.mp hx).2
    have hIns8 : (insert x J).card=8 := by
      rw [card_insert_of_notMem hxJ,hJ7]
    have hInsLow : insert x J⊆lows H := insert_subset (mem_sdiff.mp hx).1 hJL
    have hKeepIns : 5≤bareContacts G (insert x J) u := by
      have hsub : J.filter (Bare G u)⊆(insert x J).filter (Bare G u) := by
        intro z hz
        exact mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
      have hOld : 6≤(J.filter (Bare G u)).card := by simpa [bareContacts] using hKeep
      have hNew : 6≤((insert x J).filter (Bare G u)).card := hOld.trans (card_le_card hsub)
      simpa [bareContacts] using (show 5≤((insert x J).filter (Bare G u)).card by omega)
    exact low_eight_no_five_spokes ctx hH hAlpha hGrade hIns hIns8 hInsLow huH hKeepIns
  have hPrivAdj {a x y : Fin 67} (ha : a∈J) (hxO : x∈O) (hyO : y∈O)
      (hx : OrdinaryPrivateAt G J a x) (hy : OrdinaryPrivateAt G J a y)
      (hxy : x≠y) : G.Adj x y := by
    by_contra hNot
    let I := insert x (insert y (J.erase a))
    obtain ⟨hI,hSize⟩ := swap_two hJ ha hx hy hxy hNot
    have hI8 : I.card=8 := by dsimp [I]; rw [hSize,hJ7]
    have hILow : I⊆lows H := by
      intro z hz
      dsimp [I] at hz
      rcases mem_insert.mp hz with rfl | hz
      · exact (mem_sdiff.mp hxO).1
      rcases mem_insert.mp hz with rfl | hz
      · exact (mem_sdiff.mp hyO).1
      · exact hJL (mem_of_mem_erase hz)
    have hKeepI : 5≤bareContacts G I u := by
      let C := J.filter (Bare G u)
      have hC6 : 6≤C.card := by simpa [C,bareContacts] using hKeep
      have hDrop : (C \ I).card≤1 := by
        have hsub : (C \ I)⊆{a} := by
          intro z hz
          have hzNotI : z∉I := (mem_sdiff.mp hz).2
          have hzC : z∈J.filter (Bare G u) := by simpa [C] using (mem_sdiff.mp hz).1
          have hzJ : z∈J := (mem_filter.mp hzC).1
          have hzEq : z=a := by
            by_contra hza
            apply hzNotI
            exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hza,hzJ⟩))
          exact mem_singleton.mpr hzEq
        exact (card_le_card hsub).trans (by simp)
      have hpart := card_sdiff_add_card_inter C I
      have hinter : (C∩I).card≤(I.filter (Bare G u)).card := by
        apply card_le_card
        intro z hz
        have hzC : z∈J.filter (Bare G u) := by simpa [C] using (mem_inter.mp hz).1
        exact mem_filter.mpr ⟨(mem_inter.mp hz).2,(mem_filter.mp hzC).2⟩
      have hFive : 5≤(I.filter (Bare G u)).card := by omega
      simpa [bareContacts] using hFive
    exact low_eight_no_five_spokes ctx hH hAlpha hGrade hI hI8 hILow huH hKeepI
  have hFib (a : Fin 67) (ha : a∈J) : (fiber G J O a).card≤2 := by
    apply fiber_card_le_two ctx.fourFree
    intro x hx y hy hxy
    exact hPrivAdj ha (mem_filter.mp hx).1 (mem_filter.mp hy).1
      (fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2)
      (fiber_private hy (mem_sdiff.mp (mem_filter.mp hy).1).2) hxy
  have hPriv : (oneContact G J O).card≤14 := by
    rw [← sum_fiber_sizes]
    simpa [hJ7] using sum_le_sum (s:=J) hFib
  have hOCard : O.card=47 := by
    have hLows : (lows H).card=54 := by
      simp [lows,card_sdiff,hH]
    have hInt : (J∩lows H).card=7 := by rw [inter_eq_left.mpr hJL,hJ7]
    dsimp [O]
    rw [card_sdiff,hInt]
    omega
  have hOneSub : oneContact G J O⊆O := filter_subset _ _
  have hLowInc : 80≤∑ x∈O,ordinaryContacts G J x := by
    have hEach (x : Fin 67) (hx : x∈O) :
        2≤ordinaryContacts G J x+(if ordinaryContacts G J x=1 then 1 else 0) := by
        obtain ⟨a,ha,hadj⟩ := hDom x hx
        have hpos : 0<ordinaryContacts G J x := by
          change 0 < (J.filter (G.Adj x)).card
          exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hadj⟩⟩
        split <;> omega
    have hsum := sum_le_sum (s:=O) hEach
    simp only [sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,mul_one] at hsum
    change O.card*2≤(∑ x∈O,ordinaryContacts G J x)+(oneContact G J O).card at hsum
    omega
  have hHighCard : (H\(H.filter fun x=>ordinaryContacts G J x=0)).card≥10 := by
    let M := H.filter fun x=>ordinaryContacts G J x=0
    have hM : M.card≤3 := by
      by_contra hBig
      obtain ⟨x,hx,y,hy,hxy,hNA⟩ :=
        ElevenHighThirteen.exists_nonadjacent_pair_of_four_le_card ctx.fourFree (by omega : 4≤M.card)
      have hxH : x∈H := (mem_filter.mp hx).1
      have hyH : y∈H := (mem_filter.mp hy).1
      have hxZero : ordinaryContacts G J x=0 := (mem_filter.mp hx).2
      have hyZero : ordinaryContacts G J y=0 := (mem_filter.mp hy).2
      have hxMiss : ∀ a∈J,¬G.Adj x a := by
        intro a ha hadj
        have hpos : 0<ordinaryContacts G J x := by
          change 0<(J.filter (G.Adj x)).card
          exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hadj⟩⟩
        omega
      have hyMiss : ∀ a∈J,¬G.Adj y a := by
        intro a ha hadj
        have hpos : 0<ordinaryContacts G J y := by
          change 0<(J.filter (G.Adj y)).card
          exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hadj⟩⟩
        omega
      have hmissX : ∀ a∈insert y J,¬G.Adj x a := by
        intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · exact hNA
        · exact hxMiss a ha
      let J' := insert x (insert y J)
      have hyJ : y∉J := fun hyJ => (mem_sdiff.mp (hJL hyJ)).2 hyH
      have hxIns : x∉insert y J := by
        intro hxIn
        rcases mem_insert.mp hxIn with hxy' | hxJ
        · exact hxy hxy'
        · exact (mem_sdiff.mp (hJL hxJ)).2 hxH
      have hInner : G.IsIndepSet (↑(insert y J) : Set (Fin 67)) := by
        simpa using indep_insert_of_misses hJ hyMiss
      have hJ' : G.IsIndepSet J' := by
        simpa [J'] using indep_insert_of_misses hInner hmissX
      have hJ'9 : J'.card=9 := by
        dsimp [J']
        rw [card_insert_of_notMem hxIns,card_insert_of_notMem hyJ,hJ7]
      have hWidth : (J'∩H).card≤2 := by
        have hsub : J'∩H⊆{x,y} := by
          intro z hz
          rcases mem_inter.mp hz with ⟨hzJ,hzH⟩
          rcases mem_insert.mp hzJ with rfl | hzJ
          · simp
          rcases mem_insert.mp hzJ with rfl | hzJ
          · simp
          · exact ((mem_sdiff.mp (hJL hzJ)).2 hzH).elim
        have := card_le_card hsub
        simpa [hxy] using this
      have hKeepJ' : 6≤bareContacts G J' u := by
        have hsub : J.filter (Bare G u)⊆J'.filter (Bare G u) := by
          intro z hz
          simp [J',mem_filter.mp hz]
        have hOld : 6≤(J.filter (Bare G u)).card := by simpa [bareContacts] using hKeep
        have hNew : 6≤(J'.filter (Bare G u)).card := hOld.trans (card_le_card hsub)
        simpa [bareContacts] using hNew
      exact nine_width_two_retaining_six_impossible ctx hH hAlpha hGrade hJ' hJ'9 hWidth hKeepJ'
    have hMsub : (H.filter fun x=>ordinaryContacts G J x=0)⊆H := filter_subset _ _
    have hMCard : (H.filter fun x=>ordinaryContacts G J x=0).card≤3 := by simpa [M] using hM
    rw [card_sdiff_of_subset hMsub]
    omega
  let K := H\(H.filter fun x=>ordinaryContacts G J x=0)
  have huK : u∈K := by
    have hbarepos : 0<bareContacts G J u := by omega
    have hpos : 0<ordinaryContacts G J u := by
      have hsub : J.filter (Bare G u)⊆J.filter (G.Adj u) := fun z hz =>
        mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1⟩
      change 0<(J.filter (G.Adj u)).card
      have hb : 0<(J.filter (Bare G u)).card := by simpa [bareContacts] using hbarepos
      exact Nat.lt_of_lt_of_le hb (card_le_card hsub)
    have hnot : ordinaryContacts G J u≠0 := by omega
    apply mem_sdiff.mpr
    constructor
    · exact huH
    · intro huM
      exact hnot (mem_filter.mp huM).2
  have hHighInc : 15≤∑ x∈H,ordinaryContacts G J x := by
    have hKCard : 10≤K.card := by simpa [K] using hHighCard
    have hPos (x : Fin 67) (hx : x∈K) : 1≤ordinaryContacts G J x := by
      have hxH : x∈H := (mem_sdiff.mp hx).1
      have hxNotM : x∉H.filter (fun y=>ordinaryContacts G J y=0) := (mem_sdiff.mp hx).2
      have hne : ordinaryContacts G J x≠0 := fun h => hxNotM (mem_filter.mpr ⟨hxH,h⟩)
      omega
    have hU := sum_erase_add K (fun x=>ordinaryContacts G J x) huK
    have hCard : 9≤(K.erase u).card := by rw [card_erase_of_mem huK]; omega
    have hRest : (K.erase u).card≤∑ x∈K.erase u,ordinaryContacts G J x := by
      simpa [Nat.mul_comm] using sum_le_sum (s:=K.erase u) (fun x hx=>hPos x (mem_of_mem_erase hx))
    have hroot : 6≤ordinaryContacts G J u := by
      have hsub : J.filter (Bare G u)⊆J.filter (G.Adj u) := fun z hz=>
        mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1⟩
      have hc : 6≤(J.filter (Bare G u)).card := by simpa [bareContacts] using hKeep
      exact hc.trans (card_le_card hsub)
    have hKsum : 15≤∑ x∈K,ordinaryContacts G J x := by rw [← hU]; omega
    exact hKsum.trans (sum_le_sum_of_subset_of_nonneg (show K⊆H from sdiff_subset)
      (fun _ _ _=>Nat.zero_le _))
  have hOHigh : O∪H=univ\J := by
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with hxO|hxH
      · have hxOJ : x∈lows H\J := by simpa [O] using hxO
        exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hxOJ).2⟩
      · have hxJ : x∉J := by
          intro hxJ
          exact (mem_sdiff.mp (hJL hxJ)).2 hxH
        exact mem_sdiff.mpr ⟨mem_univ _,hxJ⟩
    · intro hx
      have hxNotJ : x∉J := (mem_sdiff.mp hx).2
      by_cases hxH : x∈H
      · exact mem_union.mpr (Or.inr hxH)
      · have hxLow : x∈lows H := mem_sdiff.mpr ⟨mem_univ _,hxH⟩
        exact mem_union.mpr (Or.inl (by simpa [O] using mem_sdiff.mpr ⟨hxLow,hxNotJ⟩))
  have hDeg (a : Fin 67) (ha : a∈J) : G.degree a=ordinaryContacts G (O∪H) a := by
    have haOutside : a∉univ\J := by simpa using ha
    have hNeighbor : G.neighborFinset a⊆univ\J := by
      intro z hz
      have hadj : G.Adj a z := (G.mem_neighborFinset a z).mp hz
      have hzJ : z∉J := fun hzJ => hJ hzJ ha (Ne.symm hadj.ne) hadj.symm
      exact mem_sdiff.mpr ⟨mem_univ _,hzJ⟩
    have hEq : (univ\J).filter (G.Adj a)=G.neighborFinset a := by
      ext z
      simp only [mem_filter,mem_sdiff,mem_univ,true_and,G.mem_neighborFinset]
      constructor
      · exact And.right
      · intro hz
        have hzJ : z∉J := by
          intro hzJ
          exact hJ hzJ ha (Ne.symm hz.ne) hz.symm
        exact ⟨hzJ,hz⟩
    rw [hOHigh]
    change G.degree a=((univ\J).filter (G.Adj a)).card
    rw [hEq]
    simp
  have hDegreeSum : ∑ a∈J,G.degree a=∑ a∈O,ordinaryContacts G J a+∑ a∈H,ordinaryContacts G J a := by
    calc
      ∑ a∈J,G.degree a = ∑ a∈J,ordinaryContacts G (O∪H) a := by
        apply sum_congr rfl
        intro a ha
        exact hDeg a ha
      _ = ∑ z∈O∪H,ordinaryContacts G J z :=
        ElevenHighThirteen.sum_ordinaryContacts_comm J (O∪H)
      _ = _ := by
        have hDisj : Disjoint O H := by
          apply Finset.disjoint_left.mpr
          intro z hzO hzH
          have hzOJ : z∈lows H\J := by simpa [O] using hzO
          exact (mem_sdiff.mp (mem_sdiff.mp hzOJ).1).2 hzH
        rw [sum_union hDisj]
  have hDegCap : ∑ a∈J,G.degree a≤7*13 := by
    have := sum_le_sum (s:=J) (fun a ha=>hDegree a)
    simpa [hJ7] using this
  omega

/-- At a grade-eight high with six bare low spokes, no extra ordinary low
neighbour exists: the six bare leaves plus that neighbour form the forbidden
low independent seven. -/
theorem grade_eight_six_spokes_force_low_contacts_eq_six
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (hAlpha : G.indepNum=10)
    (hGrade : ∀ v∈H, bareDegree G v≤8)
    {u : Fin 67} (huH : u∈H) (hc : ElevenHighThirteen.spokes G H u=6) :
    ordinaryContacts G (lows H) u=6 := by
  classical
  let C := (lows H).filter (Bare G u)
  have hC : C.card=6 := by simpa [C,ElevenHighThirteen.spokes,bareContacts] using hc
  have hCL : C⊆lows H := filter_subset _ _
  have hCind : G.IsIndepSet C := by
    exact bareNeighbors_independent G (lows H) u
  have hCsub : C⊆(lows H).filter (G.Adj u) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
  have hBase : 6≤ordinaryContacts G (lows H) u := by
    have h := card_le_card hCsub
    change 6≤((lows H).filter (G.Adj u)).card
    simpa [ordinaryContacts] using (show 6≤((lows H).filter (G.Adj u)).card by omega)
  have hNoExtra : ordinaryContacts G (lows H) u≤6 := by
    by_contra hBig
    have hCne : C.card≤((lows H).filter (G.Adj u)).card := card_le_card hCsub
    have hExtra : ∃ y∈(lows H).filter (G.Adj u), y∉C := by
      by_contra hNo
      have hsub : (lows H).filter (G.Adj u)⊆C := by
        intro y hy
        by_contra hyC
        exact hNo ⟨y,hy,hyC⟩
      have := card_le_card hsub
      simp [ordinaryContacts] at hBig
      omega
    obtain ⟨y,hyAdj,hyC⟩ := hExtra
    have hMiss : ∀ z∈C,¬G.Adj y z := by
      intro z hz hadj
      have hBare := (mem_filter.mp hz).2
      exact hBare.2 ⟨y,(mem_filter.mp hyAdj).2.symm,hadj⟩
    have hJset : G.IsIndepSet (↑(insert y C) : Set (Fin 67)) := by
      simpa using indep_insert_of_misses hCind hMiss
    have hJ7 : (insert y C).card=7 := by rw [card_insert_of_notMem hyC,hC]
    have hJLow : insert y C⊆lows H := insert_subset (mem_filter.mp hyAdj).1 hCL
    have hKeep : 6≤bareContacts G (insert y C) u := by
      have hsub : C.filter (Bare G u)⊆(insert y C).filter (Bare G u) := by
        intro z hz
        exact mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
      have hCfilter : C.filter (Bare G u)=C := by ext z; simp [C]
      have hOld : 6≤(C.filter (Bare G u)).card := by rw [hCfilter,hC]
      have hNew : 6≤((insert y C).filter (Bare G u)).card := hOld.trans (card_le_card hsub)
      simpa [bareContacts] using hNew
    exact low_seven_no_six_spokes ctx hH hAlpha hGrade hJset hJ7 hJLow huH hKeep
  exact Nat.le_antisymm hNoExtra hBase

end Erdos151.Order67.RankTenLowDegreeLuna
