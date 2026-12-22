import Order67ThirteenHighTenSelectedMateDeltaFiveAddedNineProfileRound4
/-! The unique grade-nine replacement is an actual full omitted high column. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_delta_five_root_private_low_successor_round4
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
      (bareDegree G x = 9 ∧ bareDegree G q = 8))    {J : Finset (Fin 67)} (hJlocal : OrdinaryLocal G J) (hvJ : v ∉ J)
    (hJshape : J = insert x (insert q ((bareRow G y).erase a))) :
    ∃ b ∈ ((bareRow G y).erase a) \ H,
      Bare G v b ∧ OrdinaryPrivateAt G J b v := by
  have hNoK (r : Fin 67) (hrH : r ∈ H) (hrv : r ≠ v)
      (hrPriv : OrdinaryPrivateAt G (bareRow G y) a r) (hr9 : bareDegree G r = 9) : r ∉ K := by
    have hf := thirteen_ten_delta_five_grade_nine_private_is_full_column_round4
      hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8
      hw hw8 hw7 hOther hDelta hz hzContact hu hwu huContact huGrade hy hy5 hNoVY ha hrH hr9 hrv hrPriv
    exact (mem_sdiff.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hf.1).2).2).2).2
  have hInsK (r : Fin 67) (hrH : r ∈ H) (hrv : r ≠ v)
      (hrPriv : OrdinaryPrivateAt G (bareRow G y) a r) (hrK : r ∈ K) : r = w := by
    by_contra hne
    have hr9 := hOther r (mem_inter.mpr ⟨ hrK,hrH⟩) hne
    exact hNoK r hrH hrv hrPriv hr9 hrK
  have hRowNoK (r : Fin 67) (hrRow : r ∈ bareRow G y) : r ∉ K := by
    intro hrK
    have hyr := (mem_filter.mp hrRow).2
    exact hK (mem_inter.mp (mem_of_mem_erase hy)).1 hrK hyr.1.ne hyr.1
  have hJK (r : Fin 67) (hrJ : r ∈ J) (hrK : r ∈ K) : r = w := by
    rw [hJshape] at hrJ
    rcases mem_insert.mp hrJ with he | hrJ
    · subst r; exact hInsK x hxH hxv hx hrK
    rcases mem_insert.mp hrJ with he | hrJ
    · subst r; exact hInsK q hqH hqv hq hrK
    exact False.elim (hRowNoK r (mem_erase.mp hrJ).2 hrK)
  obtain ⟨ hRootSelected,b,hbProps,hbUnique⟩ :=
    thirteen_ten_grade_nine_root_high_neighbors_selected_round4 hG hNo14 hAlpha hLow hGrade
      hK hK10 (mem_sdiff.mp hv).2 hv9 hv6 hKeep8 hKeep (mem_inter.mp hw).1
      (mem_inter.mp hw).2 hw8 hWidth
  have hvPure := thirteen_ten_nine_six_pure hG hNo14 hAlpha hLow hGrade hv9 hv6
  have hVw : ¬ G.Adj v w := by
    intro hvw
    have hwRow : w ∈ bareRow G v ∩ H :=
      mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _,hvPure w hvw⟩,(mem_inter.mp hw).2⟩
    exact thirteen_ten_grade_nine_bare_row_no_seven_mark_round4 hG hNo14 hAlpha hLow hGrade hH
      (mem_sdiff.mp hv).1 hv9 w hwRow hw7
  have hContactLow (r : Fin 67) (hrJ : r ∈ J) (hvr : G.Adj v r) : r ∉ H ∧ r ∉ K := by
    have hrH : r ∉ H := by
      intro hrH
      have hrK := hRootSelected r hrH hvr
      have hrw := hJK r hrJ hrK
      subst r; exact hVw hvr
    have hrK : r ∉ K := by
      intro hrK
      have hrw := hJK r hrJ hrK
      subst r; exact hrH (mem_inter.mp hw).2
    exact ⟨ hrH,hrK⟩
  obtain ⟨ c,hcJ,hvc⟩ := hJlocal.1 v hvJ
  have hcLow := hContactLow c hcJ hvc
  have hcb : c = b := hbUnique c ⟨ hcLow.1,hcLow.2,hvPure c hvc⟩
  subst c
  have hbRow : b ∈ ((bareRow G y).erase a) \ H := by
    have hbJ := hcJ
    rw [hJshape] at hbJ
    rcases mem_insert.mp hbJ with he | hbJ
    · subst b; exact False.elim (hcLow.1 hxH)
    rcases mem_insert.mp hbJ with he | hbJ
    · subst b; exact False.elim (hcLow.1 hqH)
    exact mem_sdiff.mpr ⟨ hbJ,hcLow.1⟩
  have hPriv : OrdinaryPrivateAt G J b v := by
    refine ⟨ hvJ,hvc,?_⟩
    intro r hrJ hrb hvr
    have hrLow := hContactLow r hrJ hvr
    exact hrb (hbUnique r ⟨ hrLow.1,hrLow.2,hvPure r hvr⟩)
  exact ⟨ b,hbRow,hvPure b hvc,hPriv⟩

#print axioms thirteen_ten_delta_five_root_private_low_successor_round4
end
end Erdos151.Order67.ElevenHighThirteen
