import Order67ThirteenHighTenLowSevenSixSupportLuna
import Order67ThirteenHighTenLowDegreeArithmeticLuna

/-! Small-width local exclusions and the graph-derived first row bounds. -/
namespace Erdos151.Order67.RankTenLowDegreeLuna

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (lows)
open Erdos151.Order67.ThirteenHighTen
open Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

noncomputable def low_ordinary_extra_neighbors (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67))
    (u : Fin 67) : Finset (Fin 67) :=
  (lows H).filter (G.Adj u) \ (lows H).filter (Bare G u)

/-- Adjoining independent ordinary-low extras to the full bare neighborhood
preserves independence and records the exact high width. -/
theorem bare_neighborhood_augmented_by_low_extras
    {u : Fin 67} (hu : u∈H) {T : Finset (Fin 67)}
    (hT : T⊆low_ordinary_extra_neighbors G H u) (hTind : G.IsIndepSet T) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card=bareDegree G u+T.card ∧
      (J∩H).card=bareContacts G H u ∧ bareDegree G u≤bareContacts G J u := by
  classical
  let A := univ.filter (Bare G u)
  let J := A∪T
  have hAind : G.IsIndepSet A := by
    simpa [A] using bareNeighbors_independent G univ u
  have hTlow (x : Fin 67) (hx : x∈T) : x∈lows H := by
    have hxN : x∈(lows H).filter (G.Adj u) := (mem_sdiff.mp (hT hx)).1
    exact (mem_filter.mp hxN).1
  have hTadj (x : Fin 67) (hx : x∈T) : G.Adj u x := by
    have := hT hx
    exact (mem_filter.mp (mem_sdiff.mp this).1).2
  have hTnotBare (x : Fin 67) (hx : x∈T) : ¬ Bare G u x := by
    have := hT hx
    exact fun hxb => (mem_sdiff.mp this).2 (mem_filter.mpr ⟨hTlow x hx,hxb⟩)
  have hDisj : Disjoint A T := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxT
    exact hTnotBare x hxT (mem_filter.mp hxA).2
  have hCross (x y : Fin 67) (hx : x∈T) (hy : y∈A) : ¬ G.Adj x y := by
    intro hxy
    have hyBare := (mem_filter.mp hy).2
    exact hyBare.2 ⟨x,(hTadj x hx).symm,hxy⟩
  have hJind : G.IsIndepSet J := by
    intro x hx y hy hne hxy
    rcases mem_union.mp hx with hxA|hxT <;>
      rcases mem_union.mp hy with hyA|hyT
    · exact hAind hxA hyA hne hxy
    · exact (hCross y x hyT hxA) hxy.symm
    · exact (hCross x y hxT hyA) hxy
    · exact hTind hxT hyT hne hxy
  have hJcard : J.card=bareDegree G u+T.card := by
    dsimp [J]
    rw [card_union_of_disjoint hDisj]
    simp [A,bareDegree]
  have hTH : Disjoint T H := by
    apply Finset.disjoint_left.mpr
    intro x hxT hxH
    exact (mem_sdiff.mp (hTlow x hxT)).2 hxH
  have hWidth : (J∩H).card=bareContacts G H u := by
    have hEq : J∩H=A∩H := by
      ext x
      simp only [J,mem_inter,mem_union]
      constructor
      · rintro ⟨hxA|hxT,hxH⟩
        · exact ⟨hxA,hxH⟩
        · exact (Finset.disjoint_left.mp hTH hxT hxH).elim
      · exact fun ⟨hxA,hxH⟩=>⟨Or.inl hxA,hxH⟩
    rw [hEq]
    have hAhigh : A∩H=H.filter (Bare G u) := by
      ext x
      simp only [A, mem_inter, mem_filter, mem_univ, true_and]
      tauto
    rw [hAhigh]
    simp [bareContacts]
  have hKeep : bareDegree G u≤bareContacts G J u := by
    have hsub : A⊆J.filter (Bare G u) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_union_left T hx,by simpa [A] using hx⟩
    change bareDegree G u≤(J.filter (Bare G u)).card
    have hCardA : A.card=bareDegree G u := by simp [A,bareDegree]
    rw [← hCardA]
    exact card_le_card hsub
  exact ⟨J,hJind,hJcard,hWidth,hKeep⟩

private theorem low_table_raw_cap
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 8) (I : Finset (Fin 67)) :
    (∑ v ∈ I, bareDegree G v) ≤ 5*I.card+3*(I∩H).card := by
  have hHi : (∑ v ∈ I∩H, bareDegree G v) ≤ 8*(I∩H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s:=I∩H) (fun v hv=>hHigh v (mem_inter.mp hv).2)
  have hLo : (∑ v ∈ I\H, bareDegree G v) ≤ 5*(I\H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s:=I\H) (fun v hv=>hLow v (mem_sdiff.mp hv).2)
  have hSplit := sum_sdiff (f:=bareDegree G) (show I∩H⊆I from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hCard := card_sdiff_add_card_inter I H
  omega

private theorem omit_root_of_positive_bare_contacts
    {J : Finset (Fin 67)} {u : Fin 67} (hJ : G.IsIndepSet J)
    (hPos : 0 < bareContacts G J u) : u ∉ J := by
  intro hu
  have hThere : ∃ z, z ∈ J ∧ Bare G u z := by
    have : 0 < (J.filter (Bare G u)).card := by simpa [bareContacts] using hPos
    obtain ⟨z,hz⟩ := card_pos.mp this
    exact ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
  obtain ⟨z,hzJ,hzBare⟩ := hThere
  exact hJ hu hzJ hzBare.1.ne hzBare.1

/-- A locally maximal nine with width at most three cannot retain seven bare
contacts of an omitted root, under the grade-eight raw degree cap. -/
theorem nine_width_three_retaining_seven_impossible
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (hAlpha : G.indepNum=10)
    (hGrade : ∀ v∈H, bareDegree G v≤8)
    {J : Finset (Fin 67)} {u : Fin 67}
    (hJ : G.IsIndepSet J) (hJ9 : J.card=9) (hWidth : (J∩H).card≤3)
    (hKeep : 7≤bareContacts G J u) : False := by
  have hLow : ∀ v∉H, bareDegree G v≤5 := ctx.lowGrade
  have hu : u∉J := omit_root_of_positive_bare_contacts hJ (by omega)
  by_cases hLoc : OrdinaryLocal G J
  · have hFloor := effective_floor_at_local_nine ctx.fourFree ctx.no14 hJ hLoc hJ9
    have hFloor' : 52 ≤ ∑ z∈univ\J,min (bareContacts G J z) 2 := hFloor
    have hRaw := low_table_raw_cap hLow hGrade J
    have hRaw' : (∑ v∈J,bareDegree G v)≤54 := by omega
    have hEq := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ v∈J,bareDegree G v)=
      (∑ z∈univ\J,min (bareContacts G J z) 2)+
        ∑ z∈univ\J,(bareContacts G J z-2) at hEq
    have hEx : 5≤∑ z∈univ\J,(bareContacts G J z-2) := by
      have hsingle := single_le_sum (s:=univ\J) (f:=fun z=>bareContacts G J z-2)
        (fun _ _=>Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hu⟩)
      omega
    omega
  · obtain ⟨K,hK,hStep⟩ := exists_ordinary_enlargement_step hJ hLoc
    have hK10 : K.card=10 := by rw [hStep.size,hJ9]
    have hKLoc := ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
    have hFloor := effective_floor_at_local_ten ctx.fourFree ctx.no14 hK hKLoc hK10
    have hFloor' : 63 ≤ ∑ z∈univ\K,min (bareContacts G K z) 2 := hFloor
    have hWidthK : (K∩H).card≤5 := by
      have hw := AtMostFiveHigh.step_high_bound (H:=H) hStep
      omega
    have hRaw := low_table_raw_cap hLow hGrade K
    have hRaw' : (∑ v∈K,bareDegree G v)≤65 := by omega
    have hEq := bareDegree_sum_eq_effective_add_excess hK
    change (∑ v∈K,bareDegree G v)=
      (∑ z∈univ\K,min (bareContacts G K z) 2)+
        ∑ z∈univ\K,(bareContacts G K z-2) at hEq
    have hC : 6≤bareContacts G K u := by
      let C := J.filter (Bare G u)
      have hC0 : 7≤C.card := by simpa [C,bareContacts] using hKeep
      have hLost : (C\K).card≤1 :=
        (card_le_card (sdiff_subset_sdiff_left K (filter_subset (Bare G u) J))).trans hStep.lost
      have hPart := card_sdiff_add_card_inter C K
      have hInter : (C∩K).card≤(K.filter (Bare G u)).card := by
        apply card_le_card
        intro z hz
        have hzC : z∈C := (mem_inter.mp hz).1
        exact mem_filter.mpr ⟨(mem_inter.mp hz).2,(mem_filter.mp hzC).2⟩
      have hInter6 : 6≤(C∩K).card := by omega
      have : 6≤(K.filter (Bare G u)).card := hInter6.trans hInter
      simpa [bareContacts] using this
    have hEx : 4≤∑ z∈univ\K,(bareContacts G K z-2) := by
      have huK : u∉K := by
        intro huK
        have hp : 0 < (K.filter (Bare G u)).card := by
          change 0 < bareContacts G K u
          omega
        obtain ⟨z,hz⟩ := card_pos.mp hp
        exact hK huK (mem_filter.mp hz).1 ((mem_filter.mp hz).2.1).ne ((mem_filter.mp hz).2.1)
      have hsingle := single_le_sum (s:=univ\K) (f:=fun z=>bareContacts G K z-2)
        (fun _ _=>Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,huK⟩)
      omega
    omega

/-- A maximum ten cannot retain eight contacts with width at most five. -/
theorem ten_width_five_retaining_eight_impossible
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (hAlpha : G.indepNum=10)
    (hGrade : ∀ v∈H, bareDegree G v≤8)
    {J : Finset (Fin 67)} {u : Fin 67}
    (hJ : G.IsIndepSet J) (hJ10 : J.card=10) (hWidth : (J∩H).card≤5)
    (hKeep : 8≤bareContacts G J u) : False := by
  have hLow : ∀ v∉H, bareDegree G v≤5 := ctx.lowGrade
  have hLoc := ordinary_local_of_maximum_independent hJ (hJ10.trans hAlpha.symm)
  have hFloor := effective_floor_at_local_ten ctx.fourFree ctx.no14 hJ hLoc hJ10
  have hFloor' : 63 ≤ ∑ z∈univ\J,min (bareContacts G J z) 2 := hFloor
  have hu := omit_root_of_positive_bare_contacts hJ
    (Nat.lt_of_lt_of_le (by decide : 0<8) hKeep)
  have hEx : 6≤∑ z∈univ\J,(bareContacts G J z-2) := by
    have hsingle := single_le_sum (s:=univ\J) (f:=fun z=>bareContacts G J z-2)
      (fun _ _=>Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hu⟩)
    omega
  have hRaw := low_table_raw_cap hLow hGrade J
  have hRaw' : (∑ v∈J,bareDegree G v)≤65 := by omega
  have hEq := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ v∈J,bareDegree G v)=
    (∑ z∈univ\J,min (bareContacts G J z) 2)+
      ∑ z∈univ\J,(bareContacts G J z-2) at hEq
  omega

theorem ten_width_five_retaining_seven_impossible
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (hAlpha : G.indepNum=10)
    (hGrade : ∀ v∈H, bareDegree G v≤8)
    {J : Finset (Fin 67)} {u : Fin 67}
    (hJ : G.IsIndepSet J) (hJ10 : J.card=10) (hWidth : (J∩H).card≤5)
    (hKeep : 7≤bareContacts G J u) : False := by
  have hLow : ∀ v∉H, bareDegree G v≤5 := ctx.lowGrade
  have hLoc := ordinary_local_of_maximum_independent hJ (hJ10.trans hAlpha.symm)
  have hFloor := effective_floor_at_local_ten ctx.fourFree ctx.no14 hJ hLoc hJ10
  have hFloor' : 63≤∑ z∈univ\J,min (bareContacts G J z) 2 := hFloor
  have hu := omit_root_of_positive_bare_contacts hJ
    (Nat.lt_of_lt_of_le (by decide : 0<7) hKeep)
  have hEx : 5≤∑ z∈univ\J,(bareContacts G J z-2) := by
    have hsingle := single_le_sum (s:=univ\J) (f:=fun z=>bareContacts G J z-2)
      (fun _ _=>Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hu⟩)
    omega
  have hRaw := low_table_raw_cap hLow hGrade J
  have hRaw' : (∑ v∈J,bareDegree G v)≤65 := by omega
  have hEq := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ v∈J,bareDegree G v)=
    (∑ z∈univ\J,min (bareContacts G J z) 2)+
      ∑ z∈univ\J,(bareContacts G J z-2) at hEq
  omega

theorem grade_six_extra_independent_triple_impossible
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (hAlpha : G.indepNum=10)
    (hGrade : ∀ v∈H, bareDegree G v≤8) {u : Fin 67} (hu : u∈H)
    (hb : bareDegree G u=6) (hc : 4≤ElevenHighThirteen.spokes G H u)
    {T : Finset (Fin 67)} (hT : T⊆low_ordinary_extra_neighbors G H u)
    (hTind : G.IsIndepSet T) (hT3 : T.card=3) : False := by
  obtain ⟨J,hJ,hJcard,hWidthEq,hKeep⟩ := bare_neighborhood_augmented_by_low_extras hu hT hTind
  have hSplit := ElevenHighThirteen.bare_grade_spoke_split (G:=G) (H:=H) u
  have hWidth : (J∩H).card≤2 := by rw [hWidthEq]; omega
  have hJ9 : J.card=9 := by rw [hJcard,hb,hT3]
  have hKeep' : 6≤bareContacts G J u := by omega
  exact nine_width_two_retaining_six_impossible ctx hH hAlpha hGrade hJ hJ9 hWidth hKeep'

theorem grade_seven_eight_extra_independent_pair_impossible
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (hAlpha : G.indepNum=10)
    (hGrade : ∀ v∈H, bareDegree G v≤8) {u : Fin 67} (hu : u∈H)
    (hProfile : (bareDegree G u=7 ∧ 4≤ElevenHighThirteen.spokes G H u ∧
                    ElevenHighThirteen.spokes G H u≤5) ∨
                (bareDegree G u=8 ∧ 3≤ElevenHighThirteen.spokes G H u ∧
                    ElevenHighThirteen.spokes G H u≤4))
    {T : Finset (Fin 67)} (hT : T⊆low_ordinary_extra_neighbors G H u)
    (hTind : G.IsIndepSet T) (hT2 : T.card=2) : False := by
  obtain ⟨J,hJ,hJcard,hWidthEq,hKeep⟩ := bare_neighborhood_augmented_by_low_extras hu hT hTind
  have hSplit := ElevenHighThirteen.bare_grade_spoke_split (G:=G) (H:=H) u
  rcases hProfile with ⟨hb,hc,hc5⟩|⟨hb,hc,hc4⟩
  · have hJ9 : J.card=9 := by rw [hJcard,hb,hT2]
    have hWidth : (J∩H).card≤3 := by rw [hWidthEq]; omega
    have hKeep' : 7≤bareContacts G J u := by omega
    exact nine_width_three_retaining_seven_impossible ctx hH hAlpha hGrade hJ hJ9 hWidth hKeep'
  · have hJ10 : J.card=10 := by rw [hJcard,hb,hT2]
    have hWidth : (J∩H).card≤5 := by rw [hWidthEq]; omega
    have hKeep' : 8≤bareContacts G J u := by omega
    exact ten_width_five_retaining_eight_impossible ctx hH hAlpha hGrade hJ hJ10 hWidth hKeep'

theorem grade_eight_five_extra_single_impossible
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (hAlpha : G.indepNum=10)
    (hGrade : ∀ v∈H, bareDegree G v≤8) {u : Fin 67} (hu : u∈H)
    (hb : bareDegree G u=8) (hc : ElevenHighThirteen.spokes G H u=5)
    {T : Finset (Fin 67)} (hT : T⊆low_ordinary_extra_neighbors G H u)
    (hTind : G.IsIndepSet T) (hT1 : T.card=1) : False := by
  obtain ⟨J,hJ,hJcard,hWidthEq,hKeep⟩ := bare_neighborhood_augmented_by_low_extras hu hT hTind
  have hSplit := ElevenHighThirteen.bare_grade_spoke_split (G:=G) (H:=H) u
  have hJ9 : J.card=9 := by rw [hJcard,hb,hT1]
  have hWidth : (J∩H).card≤3 := by rw [hWidthEq]; omega
  have hKeep' : 7≤bareContacts G J u := by omega
  exact nine_width_three_retaining_seven_impossible ctx hH hAlpha hGrade hJ hJ9 hWidth hKeep'

/-- The extra low-neighbor link has the bounds needed for the initial table. -/
theorem initial_extra_low_table
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (hAlpha : G.indepNum=10)
    (hGrade : ∀ v∈H, bareDegree G v≤8) {u : Fin 67} (hu : u∈H)
    (hb : bareDegree G u≥6) :
    let b := bareDegree G u
    let c := ElevenHighThirteen.spokes G H u
    let ell := ordinaryContacts G (lows H) u
    let E := low_ordinary_extra_neighbors G H u
    (b=6 ∧ 4≤c ∧ c≤5 → E.card≤5 ∧ ell≤c+5) ∧
    (b=7 ∧ 4≤c ∧ c≤5 → E.card≤2 ∧ ell≤c+2) ∧
    (b=8 ∧ 3≤c ∧ c≤4 → E.card≤2 ∧ ell≤c+2) ∧
    (b=8 ∧ c=5 → E.card=0 ∧ ell=5) ∧
    (b=8 ∧ c=6 → E.card=0 ∧ ell=6) := by
  classical
  dsimp
  let c := ElevenHighThirteen.spokes G H u
  let ell := ordinaryContacts G (lows H) u
  let E := low_ordinary_extra_neighbors G H u
  have hEadj (x : Fin 67) (hx : x∈E) : G.Adj u x := by
    have hxN : x∈(lows H).filter (G.Adj u) := (mem_sdiff.mp hx).1
    exact (mem_filter.mp hxN).2
  have hTri : G.CliqueFreeOn (E:Set (Fin 67)) 3 := by
    intro T hTE hTC
    exact ctx.fourFree _ (hTC.insert (a:=u) fun x hx => hEadj x (hTE hx))
  have hC : ((lows H).filter (Bare G u)).card=c := by
    change bareContacts G (lows H) u=c
    simp [c,ElevenHighThirteen.spokes,bareContacts]
  have hN : ((lows H).filter (G.Adj u)).card=ell := by
    rfl
  have hPart : ell = c + E.card := by
    have hSubset : (lows H).filter (Bare G u) ⊆ (lows H).filter (G.Adj u) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
    have h := card_sdiff_add_card_eq_card hSubset
    change (((lows H).filter (G.Adj u)) \ ((lows H).filter (Bare G u))).card +
      ((lows H).filter (Bare G u)).card = ((lows H).filter (G.Adj u)).card at h
    rw [hC,hN] at h
    simpa [E,low_ordinary_extra_neighbors, Nat.add_comm] using h.symm
  have hNoTriple (hb6 : bareDegree G u=6) (hc4 : 4≤c) (hc5 : c≤5) :
      ∀ T, T⊆E → G.IsIndepSet T → T.card≤2 := by
    intro T hTE hTI
    by_contra! hBig
    obtain ⟨R,hRT,hR3⟩ := exists_subset_card_eq (show 3≤T.card by omega)
    exact grade_six_extra_independent_triple_impossible ctx hH hAlpha hGrade hu hb6 hc4
      (hRT.trans hTE) (hTI.mono (coe_subset.mpr hRT)) hR3
  have hNoPair (hProf : (bareDegree G u=7 ∧ 4≤c ∧ c≤5) ∨
                       (bareDegree G u=8 ∧ 3≤c ∧ c≤4)) :
      ∀ T, T⊆E → G.IsIndepSet T → T.card≤1 := by
    intro T hTE hTI
    by_contra! hBig
    obtain ⟨R,hRT,hR2⟩ := exists_subset_card_eq (show 2≤T.card by omega)
    exact grade_seven_eight_extra_independent_pair_impossible ctx hH hAlpha hGrade hu hProf
      (hRT.trans hTE) (hTI.mono (coe_subset.mpr hRT)) hR2
  have hNoSingle85 (hb8 : bareDegree G u=8) (hc5 : c=5) : E.card=0 := by
    by_contra hne
    have hpos : 0<E.card := Nat.pos_of_ne_zero hne
    obtain ⟨R,hRE,hR1⟩ := exists_subset_card_eq (show 1≤E.card by omega)
    have hRind : G.IsIndepSet R := by
      intro x hx y hy hne hadj
      have hPair : ({x,y} : Finset (Fin 67)).card=2 := by simp [hne]
      have hSub : ({x,y} : Finset (Fin 67))⊆R := by
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact hx
        · exact hy
      have := card_le_card hSub
      omega
    exact grade_eight_five_extra_single_impossible ctx hH hAlpha hGrade hu hb8 hc5
      hRE hRind hR1
  have hEllPart : ell=c+E.card := hPart
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro ⟨hb6,hc4,hc5⟩
    have hSmall := Erdos151.Order67.triangleFree_independentTwo_card_le_five hTri
      (hNoTriple hb6 hc4 hc5)
    exact ⟨hSmall,by omega⟩
  · rintro ⟨hb7,hc4,hc5⟩
    have hClique : G.IsClique (E:Set (Fin 67)) := by
      intro x hx y hy hxy
      by_contra hNot
      let R : Finset (Fin 67) := {x,y}
      have hRsub : R⊆E := by
        intro z hz
        have hz' : z=x ∨ z=y := by simpa [R] using hz
        rcases hz' with hz'|hz'
        · subst z; exact hx
        · subst z; exact hy
      have hRind : G.IsIndepSet R := by
        intro a ha b hb _ hab
        have ha' : a=x ∨ a=y := by simpa [R] using ha
        have hb' : b=x ∨ b=y := by simpa [R] using hb
        rcases ha' with rfl|rfl <;> rcases hb' with rfl|rfl
        · exact G.irrefl hab
        · exact hNot hab
        · exact hNot hab.symm
        · exact G.irrefl hab
      have hRcard : R.card=2 := by simp [R,hxy]
      have := hNoPair (Or.inl ⟨hb7,hc4,hc5⟩) R hRsub hRind
      omega
    have hE2 : E.card≤2 := by
      by_contra! hBig
      obtain ⟨R,hRE,hR3⟩ := exists_subset_card_eq (show 3≤E.card by omega)
      have hRC : G.IsClique (R:Set (Fin 67)) := by
        intro x hx y hy hne
        exact hClique (hRE hx) (hRE hy) hne
      exact hTri (coe_subset.mpr hRE) ⟨hRC,hR3⟩
    exact ⟨hE2,by omega⟩
  · rintro ⟨hb8,hc3,hc4⟩
    have hClique : G.IsClique (E:Set (Fin 67)) := by
      intro x hx y hy hxy
      by_contra hNot
      let R : Finset (Fin 67) := {x,y}
      have hRsub : R⊆E := by
        intro z hz
        have hz' : z=x ∨ z=y := by simpa [R] using hz
        rcases hz' with hz'|hz'
        · subst z; exact hx
        · subst z; exact hy
      have hRind : G.IsIndepSet R := by
        intro a ha b hb _ hab
        have ha' : a=x ∨ a=y := by simpa [R] using ha
        have hb' : b=x ∨ b=y := by simpa [R] using hb
        rcases ha' with rfl|rfl <;> rcases hb' with rfl|rfl
        · exact G.irrefl hab
        · exact hNot hab
        · exact hNot hab.symm
        · exact G.irrefl hab
      have hRcard : R.card=2 := by simp [R,hxy]
      have := hNoPair (Or.inr ⟨hb8,hc3,hc4⟩) R hRsub hRind
      omega
    have hE2 : E.card≤2 := by
      by_contra! hBig
      obtain ⟨R,hRE,hR3⟩ := exists_subset_card_eq (show 3≤E.card by omega)
      have hRC : G.IsClique (R:Set (Fin 67)) := by
        intro x hx y hy hne
        exact hClique (hRE hx) (hRE hy) hne
      exact hTri (coe_subset.mpr hRE) ⟨hRC,hR3⟩
    exact ⟨hE2,by omega⟩
  · rintro ⟨hb8,hc5⟩
    have hE0 := hNoSingle85 hb8 hc5
    exact ⟨hE0,by omega⟩
  · rintro ⟨hb8,hc6⟩
    have hEll : ell=6 := by
      unfold ell
      exact grade_eight_six_spokes_force_low_contacts_eq_six ctx hH hAlpha hGrade hu hc6
    have hE0 : E.card=0 := by omega
    exact ⟨hE0,hEll⟩

/-- The full eight-neighbor row of an `(8,6)` high dominates the graph. -/
theorem grade_eight_six_bare_row_dominates
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (hAlpha : G.indepNum=10)
    (hGrade : ∀ v∈H, bareDegree G v≤8) {u : Fin 67} (hu : u∈H)
    (hb : bareDegree G u=8) (hc : ElevenHighThirteen.spokes G H u=6) :
    ∀ x∉(univ.filter (Bare G u)), ∃ a∈(univ.filter (Bare G u)), G.Adj x a := by
  classical
  let A := univ.filter (Bare G u)
  have hAind : G.IsIndepSet A := by simpa [A] using bareNeighbors_independent G univ u
  have hA8 : A.card=8 := by simpa [A,bareDegree] using hb
  have hHigh : (A∩H).card=2 := by
    have hEq : (A∩H).card=bareContacts G H u := by
      change ((univ.filter (Bare G u))∩H).card=(H.filter (Bare G u)).card
      rw [inter_comm]
      have hSet : H∩(univ.filter (Bare G u))=H.filter (Bare G u) := by
        ext z
        simp only [mem_inter,mem_filter,mem_univ,true_and]
      rw [hSet]
    have hSplit := ElevenHighThirteen.bare_grade_spoke_split (G:=G) (H:=H) u
    rw [hb,hc] at hSplit
    rw [hEq]
    omega
  intro x hxA
  by_contra hmiss
  push Not at hmiss
  have hIns : G.IsIndepSet (insert x A) := by
    simpa using indep_insert_of_misses hAind hmiss
  have hIns9 : (insert x A).card=9 := by rw [card_insert_of_notMem hxA,hA8]
  have hWidth : ((insert x A)∩H).card≤3 := by
    have hSub : (insert x A)∩H⊆{x}∪(A∩H) := by
      intro z hz
      obtain ⟨hzI,hzH⟩ := mem_inter.mp hz
      rcases mem_insert.mp hzI with rfl|hzA
      · exact mem_union_left _ (mem_singleton_self z)
      · exact mem_union_right _ (mem_inter.mpr ⟨hzA,hzH⟩)
    calc
      ((insert x A)∩H).card ≤ ({x}∪(A∩H)).card := card_le_card hSub
      _ ≤ ({x} : Finset (Fin 67)).card+(A∩H).card := card_union_le _ _
      _ = 3 := by simp [hHigh]
  have hKeep : 7≤bareContacts G (insert x A) u := by
    have hSub : A.filter (Bare G u)⊆(insert x A).filter (Bare G u) := by
      intro z hz
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
    have hAfilter : A.filter (Bare G u)=A := by ext z; simp [A]
    have hOld : bareContacts G A u=8 := by change (A.filter (Bare G u)).card=8; rw [hAfilter,hA8]
    have hNew : bareContacts G A u≤bareContacts G (insert x A) u := by
      change (A.filter (Bare G u)).card≤((insert x A).filter (Bare G u)).card
      exact card_le_card hSub
    omega
  have hIns' : G.IsIndepSet (insert x A : Finset (Fin 67)) := by simpa using hIns
  exact nine_width_three_retaining_seven_impossible ctx hH hAlpha hGrade hIns' hIns9 hWidth hKeep

/-- A nonadjacent private pair in the `(8,6)` bare row must be two highs.
Otherwise swapping it for its anchor makes a forbidden narrow nine. -/
theorem grade_eight_six_private_pair_high
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (hAlpha : G.indepNum=10)
    (hGrade : ∀ v∈H, bareDegree G v≤8) {u a x y : Fin 67}
    (hJ : G.IsIndepSet (univ.filter (Bare G u)))
    (hb : bareDegree G u=8) (hc : ElevenHighThirteen.spokes G H u=6)
    (ha : a∈univ.filter (Bare G u))
    (hx : OrdinaryPrivateAt G (univ.filter (Bare G u)) a x)
    (hy : OrdinaryPrivateAt G (univ.filter (Bare G u)) a y)
    (hxy : x≠y) (hNot : ¬G.Adj x y)
    (hLow : x∉H ∨ y∉H) : x∈H ∧ y∈H := by
  classical
  let J := univ.filter (Bare G u)
  let I := insert x (insert y (J.erase a))
  have hIind : G.IsIndepSet I := by
    have h := AtMostFiveHigh.swap_two (G:=G) hJ ha hx hy hxy hNot
    simpa [J,I] using h.1
  have hI9 : I.card=9 := by
    have hJ8 : J.card=8 := by change bareDegree G u=8; exact hb
    obtain ⟨_,hsize⟩ := AtMostFiveHigh.swap_two (G:=G) hJ ha hx hy hxy hNot
    dsimp [I]
    rw [hsize,hJ8]
  have hPairWidth : ({x,y}∩H).card≤1 := by
    rcases hLow with hxLow|hyLow
    · have hSub : ({x,y}∩H)⊆{y} := by
        intro z hz
        rcases mem_inter.mp hz with ⟨hzPair,hzH⟩
        have hzEq : z=x ∨ z=y := by simpa using hzPair
        rcases hzEq with rfl|rfl
        · exact (hxLow hzH).elim
        · exact mem_singleton_self _
      exact card_le_card hSub |>.trans (by simp)
    · have hSub : ({x,y}∩H)⊆{x} := by
        intro z hz
        rcases mem_inter.mp hz with ⟨hzPair,hzH⟩
        have hzEq : z=x ∨ z=y := by simpa using hzPair
        rcases hzEq with rfl|rfl
        · exact mem_singleton_self _
        · exact (hyLow hzH).elim
      exact card_le_card hSub |>.trans (by simp)
  have hJwidth : (J∩H).card=2 := by
    have hSplit := ElevenHighThirteen.bare_grade_spoke_split (G:=G) (H:=H) u
    have hEq : (J∩H).card=bareContacts G H u := by
      change ((univ.filter (Bare G u))∩H).card=(H.filter (Bare G u)).card
      rw [inter_comm]
      have hs : H∩(univ.filter (Bare G u))=H.filter (Bare G u) := by
        ext z
        simp only [mem_inter,mem_filter,mem_univ,true_and]
      rw [hs]
    rw [hEq]
    omega
  have hIWidth : (I∩H).card≤3 := by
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
      _ ≤ 3 := by omega
  have hKeep : 7≤bareContacts G I u := by
    have hBare (z : Fin 67) (hz : z∈J.erase a) : Bare G u z := by
      exact (mem_filter.mp (mem_of_mem_erase hz)).2
    have hSub : (J.erase a)⊆I.filter (Bare G u) := by
      intro z hz
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hz),hBare z hz⟩
    have hErase : (J.erase a).card=7 := by
      have hJ8 : J.card=8 := by change bareDegree G u=8; exact hb
      rw [card_erase_of_mem ha,hJ8]
    change 7≤(I.filter (Bare G u)).card
    rw [← hErase]
    exact card_le_card hSub
  have hIind' : G.IsIndepSet I := hIind
  have hFalse := nine_width_three_retaining_seven_impossible ctx hH hAlpha hGrade hIind' hI9 hIWidth hKeep
  exact False.elim hFalse

/-- No independent triple lies in any private fiber of the dominated `(8,6)` row. -/
theorem grade_eight_six_private_fiber_independence_two
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (hAlpha : G.indepNum=10)
    (hGrade : ∀ v∈H, bareDegree G v≤8) {u a : Fin 67}
    (hb : bareDegree G u=8) (hc : ElevenHighThirteen.spokes G H u=6)
    {T : Finset (Fin 67)} (hTind : G.IsIndepSet T) (hT3 : T.card=3)
    (hTpriv : ∀ x∈T, OrdinaryPrivateAt G (univ.filter (Bare G u)) a x)
    (ha : a∈univ.filter (Bare G u)) : False := by
  classical
  let J := univ.filter (Bare G u)
  let I := J.erase a ∪ T
  have hJind : G.IsIndepSet J := by simpa [J] using bareNeighbors_independent G univ u
  have hJ8 : J.card=8 := by change bareDegree G u=8; exact hb
  have hDisj : Disjoint (J.erase a) T := by
    apply Finset.disjoint_left.mpr
    intro x hxJ hxT
    exact (hTpriv x hxT).1 (mem_of_mem_erase hxJ)
  have hIind : G.IsIndepSet I := by
    intro x hx y hy hne hxy
    rcases mem_union.mp hx with hxJ|hxT
    · rcases mem_union.mp hy with hyJ|hyT
      · exact hJind (mem_of_mem_erase hxJ) (mem_of_mem_erase hyJ) hne hxy
      · exact (hTpriv y hyT).2.2 x (mem_of_mem_erase hxJ) (ne_of_mem_erase hxJ) hxy.symm
    · rcases mem_union.mp hy with hyJ|hyT
      · exact (hTpriv x hxT).2.2 y (mem_of_mem_erase hyJ) (ne_of_mem_erase hyJ) hxy
      · exact hTind hxT hyT hne hxy
  have hI10 : I.card=10 := by
    have hErase : (J.erase a).card=7 := by rw [card_erase_of_mem ha,hJ8]
    rw [card_union_of_disjoint hDisj,hErase,hT3]
  have hIWidth : (I∩H).card≤5 := by
    have hSub : I∩H⊆(J∩H)∪T := by
      intro x hx
      rcases mem_inter.mp hx with ⟨hxI,hxH⟩
      rcases mem_union.mp hxI with hxJ|hxT
      · exact mem_union_left _ (mem_inter.mpr ⟨mem_of_mem_erase hxJ,hxH⟩)
      · exact mem_union_right _ hxT
    have hJWidth : (J∩H).card≤2 := by
      have hEq : (J∩H).card=bareContacts G H u := by
        change ((univ.filter (Bare G u))∩H).card=(H.filter (Bare G u)).card
        rw [inter_comm]
        have hSet : H∩(univ.filter (Bare G u))=H.filter (Bare G u) := by
          ext z
          simp only [mem_inter,mem_filter,mem_univ,true_and]
        rw [hSet]
      have hSplit := ElevenHighThirteen.bare_grade_spoke_split (G:=G) (H:=H) u
      rw [hb,hc] at hSplit
      rw [hEq]
      omega
    have := card_le_card hSub
    have := card_union_le (J∩H) T
    omega
  have hKeep : 7≤bareContacts G I u := by
    have hSub : (J.erase a)⊆I.filter (Bare G u) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_union_left T hx,(mem_filter.mp (show x∈J from mem_of_mem_erase hx)).2⟩
    change 7≤(I.filter (Bare G u)).card
    have hErase : (J.erase a).card=7 := by rw [card_erase_of_mem ha,hJ8]
    rw [← hErase]
    exact card_le_card hSub
  exact ten_width_five_retaining_seven_impossible ctx hH hAlpha hGrade hIind hI10 hIWidth hKeep

/-- Every ordinary private fiber of the dominated `(8,6)` bare row has size at most five. -/
theorem grade_eight_six_private_fiber_card_le_five
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (hAlpha : G.indepNum=10)
    (hGrade : ∀ v∈H, bareDegree G v≤8) {u a : Fin 67}
    (hb : bareDegree G u=8) (hc : ElevenHighThirteen.spokes G H u=6)
    (ha : a∈univ.filter (Bare G u)) :
    (AtMostFiveHigh.fiber G (univ.filter (Bare G u)) (univ \ (univ.filter (Bare G u))) a).card≤5 := by
  classical
  let J := univ.filter (Bare G u)
  let O := univ \ J
  let F := AtMostFiveHigh.fiber G J O a
  have hTri : G.CliqueFreeOn (F:Set (Fin 67)) 3 := by
    intro T hTF hTC
    exact ctx.fourFree _ (hTC.insert (a:=a) fun x hx => by
      have hxF : x∈F := hTF hx
      exact (AtMostFiveHigh.fiber_private hxF
        (mem_sdiff.mp (mem_filter.mp hxF).1).2).2.1.symm)
  have hSmall (T : Finset (Fin 67)) (hTF : T⊆F) (hTind : G.IsIndepSet T) : T.card≤2 := by
    by_contra! hBig
    obtain ⟨R,hRT,hR3⟩ := exists_subset_card_eq (show 3≤T.card by omega)
    have hRsub : R⊆F := hRT.trans hTF
    have hRpriv (x : Fin 67) (hx : x∈R) :
        OrdinaryPrivateAt G J a x := by
      have hxF : x∈F := hRsub hx
      exact AtMostFiveHigh.fiber_private hxF (mem_sdiff.mp (mem_filter.mp hxF).1).2
    exact grade_eight_six_private_fiber_independence_two ctx hH hAlpha hGrade hb hc
      (hTind.mono (coe_subset.mpr hRT)) hR3 hRpriv ha
  exact Erdos151.Order67.triangleFree_independentTwo_card_le_five hTri hSmall

/-- Refined private-fiber packing: the low/high composition satisfies
`5|F| ≤ 10 + 3|F∩H|`. -/
theorem grade_eight_six_private_fiber_weight_bound
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (hAlpha : G.indepNum=10)
    (hGrade : ∀ v∈H, bareDegree G v≤8) {u a : Fin 67}
    (hb : bareDegree G u=8) (hc : ElevenHighThirteen.spokes G H u=6)
    (ha : a∈univ.filter (Bare G u)) :
    let F := AtMostFiveHigh.fiber G (univ.filter (Bare G u))
      (univ \ (univ.filter (Bare G u))) a
    5*F.card≤10+3*(F∩H).card := by
  classical
  let J := univ.filter (Bare G u)
  let O := univ\J
  let F := AtMostFiveHigh.fiber G J O a
  let L := F\H
  let Q := F∩H
  change 5*F.card≤10+3*Q.card
  have hJind : G.IsIndepSet J := by simpa [J] using bareNeighbors_independent G univ u
  have hFcard := grade_eight_six_private_fiber_card_le_five ctx hH hAlpha hGrade hb hc ha
  change F.card≤5 at hFcard
  have hPriv (x : Fin 67) (hx : x∈F) : OrdinaryPrivateAt G J a x :=
    AtMostFiveHigh.fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hPairAdj {x y : Fin 67} (hx : x∈F) (hy : y∈F) (hxy : x≠y)
      (hLow : x∉H ∨ y∉H) : G.Adj x y := by
    by_contra hN
    have hBoth := grade_eight_six_private_pair_high ctx hH hAlpha hGrade hJind hb hc ha
      (hPriv x hx) (hPriv y hy) hxy hN hLow
    rcases hLow with hxLow|hyLow
    · exact hxLow hBoth.1
    · exact hyLow hBoth.2
  have hTri : G.CliqueFreeOn (F:Set (Fin 67)) 3 := by
    intro T hTF hTC
    exact ctx.fourFree _ (hTC.insert (a:=a) fun x hx => by
      have hxF : x∈F := hTF hx
      exact (AtMostFiveHigh.fiber_private hxF
        (mem_sdiff.mp (mem_filter.mp hxF).1).2).2.1.symm)
  have hSmall (T : Finset (Fin 67)) (hTF : T⊆F) (hTind : G.IsIndepSet T) : T.card≤2 := by
    by_contra! hBig
    obtain ⟨R,hRT,hR3⟩ := exists_subset_card_eq (show 3≤T.card by omega)
    have hRsub : R⊆F := hRT.trans hTF
    have hRpriv (x : Fin 67) (hx : x∈R) : OrdinaryPrivateAt G J a x := by
      have hxF : x∈F := hRsub hx
      exact AtMostFiveHigh.fiber_private hxF (mem_sdiff.mp (mem_filter.mp hxF).1).2
    exact grade_eight_six_private_fiber_independence_two ctx hH hAlpha hGrade hb hc
      (hTind.mono (coe_subset.mpr hRT)) hR3 hRpriv ha
  have hNoTriangle {x y z : Fin 67} (hx : x∈F) (hy : y∈F) (hz : z∈F)
      (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
      (hxyAdj : G.Adj x y) (hxzAdj : G.Adj x z) (hyzAdj : G.Adj y z) : False := by
    let R : Finset (Fin 67) := {x,y,z}
    have hRsub : R⊆F := by
      intro w hw
      simp only [R,mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl
      · exact hx
      · exact hy
      · exact hz
    have hRcard : R.card=3 := by simp [R,hxy,hxz,hyz]
    have hRclique : G.IsClique (R:Set (Fin 67)) := by
      intro s hs t ht hst
      have hs' : s=x ∨ s=y ∨ s=z := by simpa [R] using hs
      have ht' : t=x ∨ t=y ∨ t=z := by simpa [R] using ht
      rcases hs' with rfl|rfl|rfl <;> rcases ht' with rfl|rfl|rfl
      · exact (hst rfl).elim
      · exact hxyAdj
      · exact hxzAdj
      · exact hxyAdj.symm
      · exact (hst rfl).elim
      · exact hyzAdj
      · exact hxzAdj.symm
      · exact hyzAdj.symm
      · exact (hst rfl).elim
    have hTR : G.IsNClique 3 R := ⟨hRclique,hRcard⟩
    exact hTri (coe_subset.mpr hRsub) hTR
  have hLcard : L.card≤2 := by
    by_contra! hBig
    obtain ⟨R,hRL,hR3⟩ := exists_subset_card_eq (show 3≤L.card by omega)
    have hRlow (x : Fin 67) (hx : x∈R) : x∉H := (mem_sdiff.mp (hRL hx)).2
    have hRsub : R⊆F := by intro x hx; exact (mem_sdiff.mp (hRL hx)).1
    have hRclique : G.IsClique (R:Set (Fin 67)) := by
      intro x hx y hy hxy
      exact hPairAdj (hRsub hx) (hRsub hy) hxy (Or.inl (hRlow x hx))
    exact hTri (coe_subset.mpr hRsub) ⟨hRclique,hR3⟩
  have hSplit : L.card+Q.card=F.card := card_sdiff_add_card_inter F H
  by_cases hL0 : L.card=0
  · have hQ : Q.card=F.card := by omega
    rw [hQ]
    omega
  · by_cases hL1 : L.card=1
    · have hQind : G.IsIndepSet Q := by
        obtain ⟨z,hzL⟩ := card_eq_one.mp hL1
        have hzMem : z∈L := by rw [hzL]; simp
        have hzF : z∈F := (mem_sdiff.mp hzMem).1
        have hzLow : z∉H := (mem_sdiff.mp hzMem).2
        intro x hxQ y hyQ hxy hxyAdj
        have hxF : x∈F := (mem_inter.mp hxQ).1
        have hyF : y∈F := (mem_inter.mp hyQ).1
        have hxH : x∈H := (mem_inter.mp hxQ).2
        have hyH : y∈H := (mem_inter.mp hyQ).2
        have hzx : z≠x := by intro e; subst x; exact hzLow hxH
        have hzy : z≠y := by intro e; subst y; exact hzLow hyH
        have hzxAdj := hPairAdj hzF hxF hzx (Or.inl hzLow)
        have hzyAdj := hPairAdj hzF hyF hzy (Or.inl hzLow)
        exact hNoTriangle hzF hxF hyF hzx hzy hxy hzxAdj hzyAdj hxyAdj
      have hQsub : Q⊆F := inter_subset_left
      have hQ2 := hSmall Q hQsub hQind
      rw [hL1] at hSplit
      have hF : F.card=1+Q.card := by omega
      rw [hF]
      omega

    · have hL2 : L.card=2 := by omega
      have hQ0 : Q.card=0 := by
        by_contra hne
        obtain ⟨q,hq⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
        have hqQ : q∈Q := hq
        have hqF : q∈F := (mem_inter.mp hqQ).1
        have hqH : q∈H := (mem_inter.mp hqQ).2
        obtain ⟨R,hRL,hR2⟩ := exists_subset_card_eq (show 2≤L.card by omega)
        obtain ⟨x,y,hxy,hR⟩ := card_eq_two.mp hR2
        have hxF : x∈F := (mem_sdiff.mp (hRL (by rw [hR]; simp))).1
        have hyF : y∈F := (mem_sdiff.mp (hRL (by rw [hR]; simp))).1
        have hxLow : x∉H := (mem_sdiff.mp (hRL (by rw [hR]; simp))).2
        have hyLow : y∉H := (mem_sdiff.mp (hRL (by rw [hR]; simp))).2
        have hxq : x≠q := by intro e; subst q; exact hxLow hqH
        have hyq : y≠q := by intro e; subst q; exact hyLow hqH
        have hxqAdj := hPairAdj hxF hqF hxq (Or.inl hxLow)
        have hyqAdj := hPairAdj hyF hqF hyq (Or.inl hyLow)
        exact hNoTriangle hxF hyF hqF hxy hxq hyq
          (hPairAdj hxF hyF hxy (Or.inl hxLow)) hxqAdj hyqAdj
      rw [hQ0] at hSplit
      have hF : F.card=L.card := by omega
      rw [hF,hL2]
      omega

/-- The finite spoke restriction under the all-grade-eight cap. -/
theorem initial_grade_spoke_bounds
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (hAlpha : G.indepNum=10)
    (hGrade : ∀ v∈H, bareDegree G v≤8) {u : Fin 67} (hu : u∈H) :
    ElevenHighThirteen.spokes G H u≤6 :=
  ElevenHighThirteen.ten_spokes_le_six_of_thirteen_highs_of_bare_le_eight
    ctx.fourFree ctx.no14 hAlpha ctx.lowGrade hH hGrade hu

theorem initial_vertex_low_degree_bounds
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (hAlpha : G.indepNum=10)
    (hGrade : ∀ v∈H, bareDegree G v≤8) {u : Fin 67} (hu : u∈H)
    (hb : 5≤bareDegree G u) :
    let b := bareDegree G u
    let c := ElevenHighThirteen.spokes G H u
    let ell := ordinaryContacts G (lows H) u
    let d := G.degree u
    c≤6 ∧ d≤13 ∧ b+ell≤d+c ∧ (c=6→ell≤6) ∧ ell≤13-b+c := by
  classical
  dsimp
  let c := ElevenHighThirteen.spokes G H u
  let ell := ordinaryContacts G (lows H) u
  let d := G.degree u
  have hc : c≤6 := initial_grade_spoke_bounds ctx hH hAlpha hGrade hu
  have hd : d≤13 := by
    have hSafe := Erdos151.Pack_Clique151Pivot_good_neighborhood G ctx.fourFree u
    have h := ctx.no14 (G.neighborFinset u) hSafe
    simpa [d] using h
  have hDegPart : ell + ordinaryContacts G H u = d := by
    let V := univ.filter (G.Adj u)
    have hL : V\H = (lows H).filter (G.Adj u) := by
      ext x
      simp only [V, mem_sdiff, mem_filter, mem_univ, true_and, lows]
      tauto
    have hHi : V∩H = H.filter (G.Adj u) := by
      ext x
      simp only [V, mem_inter, mem_filter, mem_univ, true_and]
      tauto
    have h := card_sdiff_add_card_inter V H
    rw [hL,hHi] at h
    have hVcard : V.card=G.degree u := by
      change (univ.filter (G.Adj u)).card=G.degree u
      rw [← G.card_neighborFinset_eq_degree]
      congr 1
      ext x
      simp only [mem_filter,mem_univ,true_and,G.mem_neighborFinset]
    rw [hVcard] at h
    simpa [ell,d,ordinaryContacts,V] using h
  have hBarePart : bareDegree G u = c + bareContacts G H u :=
    ElevenHighThirteen.bare_grade_spoke_split (G:=G) (H:=H) u
  have hBareLe : bareContacts G H u ≤ ordinaryContacts G H u := by
    change (H.filter (Bare G u)).card ≤ (H.filter (G.Adj u)).card
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
  have hSum : bareDegree G u + ell ≤ d+c := by omega
  have hEll : c=6→ell≤6 := by
    intro hc6
    exact grade_eight_six_spokes_force_low_contacts_eq_six ctx hH hAlpha hGrade hu hc6 |>.le
  refine ⟨hc,hd,hSum,hEll,?_⟩
  omega

end Erdos151.Order67.RankTenLowDegreeLuna
