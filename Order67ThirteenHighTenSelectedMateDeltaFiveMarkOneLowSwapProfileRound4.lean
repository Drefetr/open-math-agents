import Order67ThirteenHighTenSelectedMateDeltaFiveOmittedMarkExactRootRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveMarkSwapMateColumnRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveWidthSixResidualExcessRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveMateUniqueColumnRound4
/-! The omitted mark's unique-low swap either repairs the mate or uses one more excess unit. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H K : Finset (Fin 67)} {v w z u : Fin 67}
open Classical in
theorem thirteen_ten_deficient_mate_mark_one_low_swap_profile_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    (hv : v ∈ H \ K) (hv9 : bareDegree G v = 9) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hKeep8 : 8 ≤ bareContacts G K v) (hw : w ∈ K ∩ H) (hw8 : bareDegree G w = 8)
    (hOther : ∀ t ∈ K ∩ H, t ≠ w → bareDegree G t = 9)
    (hDelta : (∑ t ∈ K ∩ H, (7 - spokes G H t)) = 5)
    (hz : z ∈ (H.filter (fun t => spokes G H t = 7)) \ K)
    (hzContact : bareContacts G (K ∩ H) z = 0)
    (hz8 : bareDegree G z = 8) (hzPure : PureAt G z)
    (hu : u ∈ ((H \ K).erase v).erase z) (huContact : bareContacts G (K ∩ H) u = 1)
    (hzLow1 : bareContacts G (K \ H) z = 1) :
    ∃ b ∈ K \ H, Bare G z b ∧ OrdinaryPrivateAt G K b z ∧
      (∀ r, OrdinaryPrivateAt G K b r → r = z) ∧
      let J := insert z (K.erase b)
      G.IsIndepSet J ∧ J.card = 10 ∧ OrdinaryLocal G J ∧
      (J ∩ H).card = 6 ∧ bareContacts G J v = 7 ∧
      (∑ t ∈ J, bareDegree G t) = 72 ∧ v ∉ J ∧
      ∃ m ∈ ((H \ K).erase v).erase z, Bare G z m ∧ m ∉ J ∧
        (m = u ∨ (3 ≤ bareContacts G J m ∧
          (∑ t ∈ (univ \ J) \ ({v,m} : Finset (Fin 67)), (bareContacts G J t - 2)) ≤ 3)) := by
  have hvH := (mem_sdiff.mp hv).1
  have hvK := (mem_sdiff.mp hv).2
  have hzH := (mem_filter.mp (mem_sdiff.mp hz).1).1
  have hz7 := (mem_filter.mp (mem_sdiff.mp hz).1).2
  have hzK := (mem_sdiff.mp hz).2
  have hzv : z ≠ v := fun he => by subst z; omega
  obtain ⟨_,_,hSwap⟩ := thirteen_ten_omitted_seven_mark_exact_root_swap_round4
    hG hNo14 hAlpha hLow hGrade hH hK hK10 hWidth hvH hvK hv9 hKeep8 hKeep hw hw8 hOther
      hzH hzK hzv hz7 hz8 hzPure hzContact
  obtain ⟨b,hb,hzb,hPriv,hUnique,hJ,hJ10,hJlocal,hJ6,hJ7,hJraw⟩ := hSwap hzLow1
  let J := insert z (K.erase b)
  have hzJ : z ∈ J := mem_insert_self _ _
  have hvJ : v ∉ J := by
    intro hvJ
    change v ∈ insert z (K.erase b) at hvJ
    rcases mem_insert.mp hvJ with he | he
    · exact hzv he.symm
    · exact hvK (mem_of_mem_erase he)
  have hHigh : J ∩ H = insert z (K ∩ H) := by
    ext t
    simp only [J,mem_inter,mem_insert,mem_erase]
    constructor
    · rintro ⟨he | ⟨htb,htK⟩,htH⟩
      · exact Or.inl he
      · exact Or.inr ⟨htK,htH⟩
    · rintro (rfl | ⟨htK,htH⟩)
      · exact ⟨Or.inl rfl,hzH⟩
      · have htb : t ≠ b := fun he => (mem_sdiff.mp hb).2 (he ▸ htH)
        exact ⟨Or.inr ⟨htb,htK⟩,htH⟩
  obtain ⟨d,hd,hd1,hIff,hFull0⟩ :=
    thirteen_ten_selected_delta_five_actual_mate_unique_deficient_round4 hG hNo14 hAlpha hLow hGrade hH hSpokes
      hK hK10 hv hv6 hWidth hKeep hKeep8 hw hw8 hOther hDelta hz hzContact hu
  have hdu : d = u := hIff.mpr huContact
  have hFull : ∀ t ∈ (((H \ K).erase v).erase z).erase u, bareContacts G (K ∩ H) t = 2 := by
    subst d
    intro t ht
    exact (hFull0 t ht).1
  have hvz : ¬ Bare G v z := by
    intro he
    have hzRow : z ∈ bareRow G v ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,hzH⟩
    exact thirteen_ten_grade_nine_bare_row_no_seven_mark_round4 hG hNo14 hAlpha hLow hGrade hH hvH hv9 z hzRow hz7
  obtain ⟨m,hmR,hzm,hmJ,hmCase⟩ :=
    thirteen_ten_mark_swap_mate_column_round4 hJ hzJ hzH hzK hz8 hz7 hzContact hvz hHigh hFull
  refine ⟨b,hb,hzb,hPriv,hUnique,hJ,hJ10,hJlocal,hJ6,hJ7,hJraw,hvJ,m,hmR,hzm,hmJ,?_⟩
  rcases hmCase with he | hm3
  · exact Or.inl he
  · right
    have hmv : m ≠ v := (mem_erase.mp (mem_erase.mp hmR).2).1
    have hBound := thirteen_ten_raw72_root_and_full_column_excess_round4 hG hNo14 hJ hJ10 hJlocal hJraw hvJ hmJ (Ne.symm hmv)
      (by omega) hm3
    exact ⟨hm3,hBound⟩
#print axioms thirteen_ten_deficient_mate_mark_one_low_swap_profile_round4
end
end Erdos151.Order67.ElevenHighThirteen
