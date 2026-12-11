import Order67ThirteenHighElevenFourNearSpokeProfile
import Order67ThirteenHighElevenFourNearSpokeCrossings
import Order67ThirteenHighThirteenPSevenSupport

/-! In the near-spoke terminal, the selected degree-ten row meets all six
omitted non-isolate highs; exact crossing saturation gives one further row
contact at each omitted high. -/

namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_four_near_spoke_rows
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (isolates G H).card = 4)
    (hTenCap : ∀ x ∈ H, bareDegree G x = 10 → spokes G H x ≤ 4)
    (hu : u ∈ isolates G H \ J)
    (hJ : G.IsIndepSet J) (hSize : J.card = 11)
    (hWidth : (J ∩ H).card ≤ 6)
    (hRet : 5 ≤ bareContacts G (J \ H) u)
    (hCapacity :
      (∑ x ∈ (H \ J).filter (fun x => x ∉ isolates G H),
        bareContacts G (J ∩ H) x) ≤ 12) :
    ∃ p : Fin 67,
      p ∈ J ∩ H ∧ bareDegree G p = 10 ∧ spokes G H p = 4 ∧
      (∀ x ∈ (H \ J).filter (fun x => x ∉ isolates G H), Bare G p x) ∧
      (∀ x ∈ (H \ J).filter (fun x => x ∉ isolates G H),
        bareContacts G (J ∩ H) x = 2) ∧
      (∀ x ∈ (H \ J).filter (fun x => x ∉ isolates G H), spokes G H x ≤ 6) ∧
      ((H \ J).filter (fun x => x ∉ isolates G H)).card = 6 ∧
      (∀ x ∈ H, Bare G p x → x ∈ (H \ J).filter (fun x => x ∉ isolates G H)) := by
  let U := isolates G H
  let S := J ∩ H
  let T := (H \ J).filter (fun x => x ∉ U)
  have hProf := rank_eleven_four_near_spoke_profile c hH hAlpha hMany hTenCap
    hu hJ hSize hWidth hRet
  dsimp [U,S] at hProf
  rcases hProf with ⟨hSV3,hX3,hPcard,hQcard,hUgrade,hSpoke,hClass,hLower⟩
  have hUcard : U.card = 4 := by simpa [U,isolates] using hMany
  have hUSub : U ⊆ H := isolates_subset
  have hJU : (J ∩ U).card = 3 := by
    have hEq : J ∩ U = S ∩ U := by
      ext x
      simp only [mem_inter]
      dsimp [S]
      simp only [mem_inter]
      constructor
      · rintro ⟨hxJ,hxU⟩
        exact ⟨⟨hxJ,hUSub hxU⟩,hxU⟩
      · rintro ⟨⟨hxJ,_⟩,hxU⟩
        exact ⟨hxJ,hxU⟩
    rw [hEq]
    exact hSV3
  have hScard : S.card = 6 := by
    have h := card_sdiff_add_card_inter S U
    rw [hX3,hSV3] at h
    omega
  have hOmitAll : (H \ J).card = 7 := by
    have h := card_sdiff_add_card_inter H J
    have hInter : (H ∩ J).card = 6 := by simpa [S,inter_comm] using hScard
    omega
  have hOmitU : (U \ J).card = 1 := by
    have h := card_sdiff_add_card_inter U J
    have hInter : (U ∩ J).card = 3 := by simpa [inter_comm] using hJU
    rw [hUcard,hInter] at h
    omega
  have hInterU : (H \ J) ∩ U = U \ J := by
    ext x
    simp only [mem_inter, mem_sdiff]
    constructor
    · rintro ⟨⟨hxH,hxJ⟩,hxU⟩
      exact ⟨hxU,hxJ⟩
    · rintro ⟨hxU,hxJ⟩
      exact ⟨⟨hUSub hxU,hxJ⟩,hxU⟩
  have hTcard : T.card = 6 := by
    have h := card_sdiff_add_card_inter (H \ J) U
    have hTdef : T = (H \ J) \ U := by ext x; simp [T]
    rw [← hTdef] at h
    have h' : T.card + ((H \ J) ∩ U).card = (H \ J).card := h
    rw [hInterU,hOmitU,hOmitAll] at h'
    omega
  have hPpos : 0 < (S.filter (fun x => bareDegree G x = 10)).card := by rw [hPcard]; omega
  obtain ⟨p,hp⟩ := card_pos.mp hPpos
  have hpS : p ∈ S := (mem_filter.mp hp).1
  have hp10 : bareDegree G p = 10 := (mem_filter.mp hp).2
  have hpNotU : p ∉ U := by
    intro hpU
    have hp8 := hUgrade p hpS hpU
    omega
  have hp4 : spokes G H p = 4 := (hSpoke p hpS hpNotU).1 hp10
  have hExact := rank_eleven_four_exact_crossings_of_capacity hTcard
    (by
      intro x hx
      have hxH : x ∈ (H \ J).erase u := by
        apply mem_erase.mpr
        refine ⟨?_, (mem_filter.mp hx).1⟩
        intro hxu
        have huU : u ∈ U := (mem_sdiff.mp hu).1
        subst x
        exact (mem_filter.mp hx).2 huU
      exact hLower x hxH ((mem_filter.mp hx).2)) hCapacity
  have hIso := rank_eleven_four_eights_high_isolation c hH hAlpha hMany
  have hCut := ThirteenHighThirteen.bareContacts_H_eq_degree_sub_spokes
    (G := G) (H := H) p
  rw [hp10,hp4] at hCut
  have hHContacts : bareContacts G H p = 6 := by omega
  have hAllInT : ∀ x ∈ H, Bare G p x → x ∈ T := by
    intro x hxH hpx
    have hxJ : x ∉ J := by
      intro hxJ
      have hne : p ≠ x := by
        intro he
        exact hpx.1.ne he
      exact hJ (mem_inter.mp hpS).1 hxJ hne hpx.1
    have hxU : x ∉ U := by
      intro hxU
      have hpH := (mem_inter.mp hpS).2
      exact hIso x hxU p hpH hpx.1.symm
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxH,hxJ⟩,hxU⟩
  have hTContactCard : bareContacts G T p = 6 := by
    have hLeft : T.filter (Bare G p) ⊆ H.filter (Bare G p) := by
      intro x hx
      rcases mem_filter.mp hx with ⟨hxT,hpx⟩
      exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hxT).1).1,hpx⟩
    have hRight : H.filter (Bare G p) ⊆ T.filter (Bare G p) := by
      intro x hx
      rcases mem_filter.mp hx with ⟨hxH,hpx⟩
      exact mem_filter.mpr ⟨hAllInT x hxH hpx,hpx⟩
    have hSub : T.filter (Bare G p) = H.filter (Bare G p) := subset_antisymm hLeft hRight
    calc
      bareContacts G T p = (T.filter (Bare G p)).card := rfl
      _ = (H.filter (Bare G p)).card := by rw [hSub]
      _ = bareContacts G H p := rfl
      _ = 6 := hHContacts
  have hEveryP : ∀ x ∈ T, Bare G p x := by
    intro x hx
    have hSub : T.filter (Bare G p) ⊆ T := filter_subset _ _
    have hEq : (T.filter (Bare G p)).card = T.card := by
      simpa [bareContacts,hTcard] using hTContactCard
    have hAll : T.filter (Bare G p) = T := eq_of_subset_of_card_le hSub (by omega)
    have : x ∈ T.filter (Bare G p) := by rw [hAll]; exact hx
    exact (mem_filter.mp this).2
  have hTSpokes (x : Fin 67) (hx : x ∈ T) : spokes G H x ≤ 6 := by
    have hxH : x ∈ H := (mem_sdiff.mp (mem_filter.mp hx).1).1
    have hxNotU : x ∉ U := (mem_filter.mp hx).2
    have hx8 : spokes G H x ≠ 8 := by
      intro hx8
      exact hxNotU (mem_filter.mpr ⟨hxH,hx8⟩)
    have hc := c.spokesCap x hxH
    have hHighContacts : 2 ≤ bareContacts G H x := by
      have hsub : S.filter (Bare G x) ⊆ H.filter (Bare G x) :=
        filter_subset_filter _ (inter_subset_right)
      have hcontact := card_le_card hsub
      change bareContacts G S x ≤ bareContacts G H x at hcontact
      rw [hExact x hx] at hcontact
      exact hcontact.trans (by norm_num)
    have hCut := ManyHigh.bare_row_cut (G := G) (H := H) x
    have hc7 : spokes G H x ≤ 7 := by omega
    by_contra hgt
    have hx7 : spokes G H x = 7 := by omega
    have hbLower : 9 ≤ bareDegree G x := by
      rw [← hCut.2] at hHighContacts
      omega
    have hb8 := rank_eleven_four_eights_seven_spoke_grade_le_eight
      c hH hAlpha hMany hxH hx7
    omega
  exact ⟨p,hpS,hp10,hp4,hEveryP,hExact,hTSpokes,hTcard,hAllInT⟩

#print axioms rank_eleven_four_near_spoke_rows

end Erdos151.Order67
