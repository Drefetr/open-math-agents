import Order67ThirteenHighTenSelectedMateDeltaFiveOutsideHighsRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveWSelectedNonbareLocatedRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveSparseOldLowCutRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveSparseLowNonbareRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveHighRowsZeroOldLowRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveAddedNineMateRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveFourRowsSaturateRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveFourColumnsExactRound4
/-! The unique grade-nine replacement is an actual full omitted high column. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_delta_five_w_selected_common_witness_class_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v w z u y a x q : Fin 67} (hv : v ∈ H \ K) (hv9 : bareDegree G v = 9) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hKeep8 : 8 ≤ bareContacts G K v) (hw : w ∈ K ∩ H)
    (hw8 : bareDegree G w = 8) (hw7 : spokes G H w = 7)
    (hOther : ∀ t ∈ K ∩ H, t ≠ w → bareDegree G t = 9)
    (hDelta : (∑ t ∈ K ∩ H, (7 - spokes G H t)) = 5)
    (hz : z ∈ (H.filter (fun t => spokes G H t = 7)) \ K)
    (hzContact : bareContacts G (K ∩ H) z = 0)
    (hu : u ∈ ((H \ K).erase v).erase z) (hwu : Bare G w u)
    (huContact : bareContacts G (K ∩ H) u = 1) (huGrade : bareDegree G u ≤ 8)
    (hy : y ∈ (K ∩ H).erase w) (hy5 : spokes G H y = 5)
    (hNoVY : ¬ G.Adj v y) (ha : a ∈ bareRow G y \ H)
    (hxH : x ∈ H) (hqH : q ∈ H) (hxv : x ≠ v) (hqv : q ≠ v)
    (hx : OrdinaryPrivateAt G (bareRow G y) a x)
    (hq : OrdinaryPrivateAt G (bareRow G y) a q)
    (hPair : (bareDegree G x = 8 ∧ bareDegree G q = 9) ∨
      (bareDegree G x = 9 ∧ bareDegree G q = 8))    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    (hJwidth : (J ∩ H).card = 6) (hJlocal : OrdinaryLocal G J) (hwJ : w ∈ J)
    (hJshape : J = insert x (insert q ((bareRow G y).erase a)))
    {b : Fin 67} (hbJ : b ∈ J) (hbH : b ∉ H) (hPriv : OrdinaryPrivateAt G J b v) :
    ∃ l ∈ K \ H, ∃ t ∈ ((bareRow G y).erase a).erase b,
      G.Adj l t ∧ ¬ Bare G l t ∧
      ∃ c, G.Adj c l ∧ G.Adj c t ∧ ¬ G.Adj c y ∧ ¬ G.Adj c v ∧
        c ∉ K ∧ c ∉ insert v (J.erase b) ∧
        (c ∈ H → c = z ∨ c = u) := by
  let L := K \ H
  let R := bareRow G y ∩ H
  let I := insert v (J.erase b)
  let U := I.erase v
  have hyT := mem_of_mem_erase hy
  have hyK := (mem_inter.mp hyT).1
  have hvK := (mem_sdiff.mp hv).2
  have hvH := (mem_sdiff.mp hv).1
  have hRootLowAll := thirteen_ten_grade_nine_root_low_anchors_round4
    hG hNo14 hAlpha hLow hGrade hK hK10 hvK hKeep8 hKeep (mem_inter.mp hw).1 (mem_inter.mp hw).2 hw8 hWidth
  have hL5 : L.card = 5 := by
    have hh := card_sdiff_add_card_inter K H
    change L.card + (K ∩ H).card = K.card at hh
    omega
  have hLind : G.IsIndepSet L := hK.mono (coe_subset.mpr (sdiff_subset))
  have hSwap := Erdos151.Order67.AtMostFiveHigh.swap_one hJ hbJ hPriv
  have hIind : G.IsIndepSet I := hSwap.1
  have hI10 : I.card = 10 := by change (insert v (J.erase b)).card = 10; omega
  have hIloc := ordinary_local_of_maximum_independent hIind (hI10.trans hAlpha.symm)
  have hLout : ∀ l ∈ L, l ∉ I :=
    thirteen_ten_original_low_vertices_outside_root_swap_round4 hK hyK hvH hxH hqH hJshape
  have hLv : ∀ l ∈ L, Bare G l v := by
    intro l hl
    have hh := (hRootLowAll.1 l hl).2
    exact ⟨ hh.1.symm,fun ⟨ r,hrl,hrv⟩ => hh.2 ⟨ r,hrv,hrl⟩⟩
  have hJL4 : (J \ H).card = 4 := by
    have hh := card_sdiff_add_card_inter J H
    omega
  have hbJL : b ∈ J \ H := mem_sdiff.mpr ⟨ hbJ,hbH⟩
  have hUlowEq : U \ H = (J \ H).erase b := by
    ext t
    simp only [U,I,mem_sdiff,mem_erase,mem_insert]
    by_cases htv : t = v
    · subst t; simp [hvH]
    · simp [htv,and_left_comm,and_comm]
  have hLow3 : (U \ H).card = 3 := by
    rw [hUlowEq,card_erase_of_mem hbJL,hJL4]
  have hYrowNoK (t : Fin 67) (htRow : t ∈ bareRow G y) : t ∉ K := by
    intro htK
    have hyt := (mem_filter.mp htRow).2
    exact hK hyK htK hyt.1.ne hyt.1
  have hWpair : w = x ∨ w = q := by
    have hwJ' := hwJ
    rw [hJshape] at hwJ'
    rcases mem_insert.mp hwJ' with he | hwJ'
    · exact Or.inl he
    rcases mem_insert.mp hwJ' with he | hwJ'
    · exact Or.inr he
    · exact False.elim (hYrowNoK w (mem_of_mem_erase hwJ') (mem_inter.mp hw).1)
  have hxJ : x ∈ J := by rw [hJshape]; simp
  have hqJ : q ∈ J := by rw [hJshape]; simp
  have hRowsub : R ⊆ J := by
    intro r hr
    have hrRow := (mem_inter.mp hr).1
    have hrH := (mem_inter.mp hr).2
    have hrA : r ≠ a := by intro he; subst r; exact (mem_sdiff.mp ha).2 hrH
    rw [hJshape]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨ hrA,hrRow⟩))
  obtain ⟨ p,hpX,hp9,hpFull,hp2,hp0,hp6,hpPure,hpu⟩ :=
    thirteen_ten_delta_five_added_nine_has_mate_round4 hG hNo14 hAlpha hLow hGrade
      hH hSpokes hK hK10 hv hv9 hv6 hWidth hKeep hKeep8 hw hw8 hw7 hOther hDelta
      hz hzContact hu hwu huContact huGrade hy hy5 hNoVY ha hxH hqH hxv hqv hx hq hPair
      hJ hRowsub hxJ hqJ
  have hpK : p ∉ K := (mem_sdiff.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hpFull).2).2).2).2
  have hpw : p ≠ w := by intro he; subst p; exact hpK (mem_inter.mp hw).1
  have hWcut : bareContacts G L w = 0 := by
    have hempty : L.filter (Bare G w) = ∅ := by
      ext t
      constructor
      · intro ht
        have htK := (mem_sdiff.mp (mem_filter.mp ht).1).1
        have hwt := (mem_filter.mp ht).2
        exact False.elim (hK (mem_inter.mp hw).1 htK hwt.1.ne hwt.1)
      · intro ht; simp at ht
    change (L.filter (Bare G w)).card = 0
    rw [hempty]
    simp
  have hPairCases : (x = w ∨ x = p) ∧ (q = w ∨ q = p) := by
    rcases hpX with hpx | hpq <;> rcases hWpair with hwx | hwq <;> simp_all
  have hx0 : bareContacts G L x = 0 := by rcases hPairCases.1 with rfl | rfl <;> assumption
  have hq0 : bareContacts G L q = 0 := by rcases hPairCases.2 with rfl | rfl <;> assumption
  have hR0 := thirteen_ten_delta_five_high_rows_zero_old_low_round4
    hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8
      hw hw8 hw7 hOther hDelta hz hzContact hu hwu huContact hy hy5 hNoVY
  have hHigh0 : ∀ t ∈ U ∩ H, bareContacts G L t = 0 := by
    intro t ht
    have htU := (mem_inter.mp ht).1
    have htH := (mem_inter.mp ht).2
    have htv := (mem_erase.mp htU).1
    have htI := (mem_erase.mp htU).2
    have htJ : t ∈ J := by
      change t ∈ insert v (J.erase b) at htI
      rcases mem_insert.mp htI with he | he
      · exact False.elim (htv he)
      · exact mem_of_mem_erase he
    rw [hJshape] at htJ
    rcases mem_insert.mp htJ with he | htJ
    · subst t; exact hx0
    rcases mem_insert.mp htJ with he | htJ
    · subst t; exact hq0
    exact hR0 t (mem_inter.mpr ⟨ mem_of_mem_erase htJ,htH⟩)
  have hLow1 : ∀ t ∈ U \ H, bareContacts G L t ≤ 1 := by
    intro t ht
    have htU := (mem_sdiff.mp ht).1
    have htLow := (mem_sdiff.mp ht).2
    have htv := (mem_erase.mp htU).1
    have htI := (mem_erase.mp htU).2
    have htJ : t ∈ J := by
      change t ∈ insert v (J.erase b) at htI
      rcases mem_insert.mp htI with he | he
      · exact False.elim (htv he)
      · exact mem_of_mem_erase he
    rw [hJshape] at htJ
    rcases mem_insert.mp htJ with he | htJ
    · subst t; exact False.elim (htLow hxH)
    rcases mem_insert.mp htJ with he | htJ
    · subst t; exact False.elim (htLow hqH)
    have htRow := mem_of_mem_erase htJ
    have htK := hYrowNoK t htRow
    have hCap := hRootLowAll.2.2 t htK htv
    have hyt := (mem_filter.mp htRow).2
    have hty : Bare G t y := ⟨ hyt.1.symm,fun ⟨ r,hrt,hry⟩ => hyt.2 ⟨ r,hry,hrt⟩⟩
    have hyF : y ∈ (K ∩ H).filter (Bare G t) := mem_filter.mpr ⟨ hyT,hty⟩
    have hp : 0 < bareContacts G (K ∩ H) t := card_pos.mpr ⟨ y,hyF⟩
    have hPart := bareContacts_partition (G := G) (I := K) (H := H) t
    change bareContacts G L t + bareContacts G (K ∩ H) t = bareContacts G K t at hPart
    omega
  have hCut := thirteen_ten_sparse_old_low_cut_round4 (I := I) (H := H) (L := L) (v := v) hLow3 hHigh0 hLow1
  obtain ⟨ l,hl,t,ht,hlt,hNot⟩ := thirteen_ten_local_five_sparse_force_nonbare_round4
    hIloc hLind hL5 (mem_insert_self v (J.erase b)) hLout hLv hCut
  have hWitness : ∃ t ∈ insert v (J.erase b), G.Adj l t ∧ ¬ Bare G l t :=
    ⟨ t,ht,hlt,hNot⟩
  have hvl := (hRootLowAll.1 l hl).2
  obtain ⟨ t,ht,hlt,hNot,c,hcl,hct,hcy,hcv,hcK,hcI⟩ :=
    thirteen_ten_w_selected_nonbare_located_round4 hK hIind (mem_inter.mp hw).1 (mem_sdiff.mp hl).1
      hpPure hvl hJshape hPairCases hWitness
  have hpJ : p ∈ J := by rcases hpX with rfl | rfl <;> assumption
  have hpNotRow : p ∉ bareRow G y := by
    rcases hpX with rfl | rfl
    · exact hx.1
    · exact hq.1
  have htJ : t ∈ J := by
    rw [hJshape]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_of_mem_erase ht))
  have hcJ : c ∉ J := by
    intro hcJ
    exact hJ hcJ htJ hct.ne hct
  have hOutside := thirteen_ten_delta_five_actual_successor_outside_highs_round4
    hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv9 hv6 hWidth hKeep hKeep8
      hw hw8 hw7 hOther hDelta hz hzContact hu hwu huContact huGrade hy hy5 hNoVY
      hJ hRowsub hpFull hpJ hpNotRow hp9
  have hClass : c ∈ H → c = z ∨ c = u := by
    intro hcH
    rcases hOutside c hcH hcK hcJ with he | he | he
    · subst c; exact False.elim (hcI (mem_insert_self v (J.erase b)))
    · exact Or.inl he
    · exact Or.inr he
  exact ⟨ l,hl,t,ht,hlt,hNot,c,hcl,hct,hcy,hcv,hcK,hcI,hClass⟩

#print axioms thirteen_ten_delta_five_w_selected_common_witness_class_round4
end
end Erdos151.Order67.ElevenHighThirteen
