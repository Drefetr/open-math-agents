import Order67ThirteenHighTenSelectedMateDeltaFiveAddedNineFullRound4
import Order67ThirteenHighTenMAtMostTwoNoSelectedRootNeighborsRound4
import Order67ThirteenHighTenSelectedMateGradeNineRowNoMarkRound4
/-! An added grade-nine full column has only the two old marks' mates available outside the retained row. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
private theorem flip_bare_five_full_nine {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm,fun ⟨q,hqb,hqa⟩ => h.2 ⟨q,hqa,hqb⟩⟩
open Classical in
theorem thirteen_ten_delta_five_added_nine_actual_row_profile_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v w z u y p : Fin 67} (hv : v ∈ H \ K) (hv9 : bareDegree G v = 9) (hv6 : spokes G H v = 6)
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
    (hNoVY : ¬ G.Adj v y)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J)
    (hRowsub : (bareRow G y ∩ H) ⊆ J)
    (hp : p ∈ (((H \ K).erase v).erase z).erase u) (hpJ : p ∈ J)
    (hpNotRow : p ∉ bareRow G y) (hp9 : bareDegree G p = 9) :
    spokes G H p = 6 ∧ PureAt G p ∧ Bare G p u := by
  let T := K ∩ H
  let R := bareRow G y ∩ H
  let O := H \ K
  have hyT := mem_of_mem_erase hy
  have hy9 := hOther y hyT (mem_erase.mp hy).1
  have hvK := (mem_sdiff.mp hv).2
  have hzH := (mem_filter.mp (mem_sdiff.mp hz).1).1
  have hz7 := (mem_filter.mp (mem_sdiff.mp hz).1).2
  have hzK := (mem_sdiff.mp hz).2
  have huOuter := (mem_erase.mp hu).2
  have huHout := (mem_erase.mp huOuter).2
  have huH := (mem_sdiff.mp huHout).1
  have huv := (mem_erase.mp huOuter).1
  have huzne := (mem_erase.mp hu).1
  have hzv : z ≠ v := by intro he; subst z; omega
  have hpOuter := (mem_erase.mp hp).2
  have hpOuter' := (mem_erase.mp hpOuter).2
  have hpHout := (mem_erase.mp hpOuter').2
  have hpH := (mem_sdiff.mp hpHout).1
  have hpK := (mem_sdiff.mp hpHout).2
  have hpv := (mem_erase.mp hpOuter').1
  have hpz := (mem_erase.mp hpOuter).1
  have hpu := (mem_erase.mp hp).1
  have hR4 : R.card = 4 := by
    have hh := (Erdos151.Order67.ManyHigh.bare_row_cut (G := G) (H := H) y).1
    change R.card + spokes G H y = bareDegree G y at hh
    omega
  have hRsub : R ⊆ O := by
    intro r hr
    have hrA := (mem_inter.mp hr).1
    have hrH := (mem_inter.mp hr).2
    have hyr := (mem_filter.mp hrA).2
    have hrK : r ∉ K := by
      intro hrK
      exact hK (mem_inter.mp hyT).1 hrK hyr.1.ne hyr.1
    exact mem_sdiff.mpr ⟨hrH,hrK⟩
  have hO8 : O.card = 8 := by
    have hh := card_sdiff_add_card_inter H K
    rw [inter_comm H K,hWidth,hH] at hh
    change O.card + 5 = 13 at hh
    omega
  have hOR4 : (O \ R).card = 4 := by
    have hh := card_sdiff_add_card_inter O R
    rw [inter_eq_right.mpr hRsub,hO8,hR4] at hh
    omega
  have hvR : v ∉ R := by
    intro hvR
    exact hNoVY (mem_filter.mp (mem_inter.mp hvR).1).2.1.symm
  have hzR : z ∉ R := by
    intro hzR
    have hyz := (mem_filter.mp (mem_inter.mp hzR).1).2
    have hyF : y ∈ T.filter (Bare G z) := mem_filter.mpr ⟨hyT,flip_bare_five_full_nine hyz⟩
    have hh : 0 < bareContacts G T z := card_pos.mpr ⟨y,hyF⟩
    change bareContacts G T z = 0 at hzContact
    omega
  let Pu := T.filter (Bare G u)
  have hwPu : w ∈ Pu := mem_filter.mpr ⟨hw,flip_bare_five_full_nine hwu⟩
  have huR : u ∉ R := by
    intro huR
    have hyu := (mem_filter.mp (mem_inter.mp huR).1).2
    have hyPu : y ∈ Pu := mem_filter.mpr ⟨hyT,flip_bare_five_full_nine hyu⟩
    have hh : 1 < Pu.card := one_lt_card.mpr ⟨w,hwPu,y,hyPu,(mem_erase.mp hy).1.symm⟩
    change Pu.card = 1 at huContact
    omega
  have hvOR : v ∈ O \ R := mem_sdiff.mpr ⟨hv,hvR⟩
  have hzORv : z ∈ (O \ R).erase v :=
    mem_erase.mpr ⟨hzv,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hzH,hzK⟩,hzR⟩⟩
  have huORvz : u ∈ ((O \ R).erase v).erase z :=
    mem_erase.mpr ⟨huzne,mem_erase.mpr ⟨huv,mem_sdiff.mpr ⟨huHout,huR⟩⟩⟩
  let C := (((O \ R).erase v).erase z).erase u
  have hC1 : C.card = 1 := by
    change ((((O \ R).erase v).erase z).erase u).card = 1
    rw [card_erase_of_mem huORvz,card_erase_of_mem hzORv,card_erase_of_mem hvOR,hOR4]
  have hpR : p ∉ R := fun he => hpNotRow (mem_inter.mp he).1
  have hpC : p ∈ C := mem_erase.mpr ⟨hpu,mem_erase.mpr ⟨hpz,mem_erase.mpr
    ⟨hpv,mem_sdiff.mpr ⟨hpHout,hpR⟩⟩⟩⟩
  obtain ⟨p',hCeq⟩ := card_eq_one.mp hC1
  have hpEq : p = p' := by rw [hCeq] at hpC; exact mem_singleton.mp hpC
  have hCeqp : C = {p} := by rw [hCeq,hpEq]
  have hCols := thirteen_ten_selected_delta_five_single_mate_other_highs_exact_round4
    hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8 hw hw8 hDelta hz hzContact hu huContact
  let P := T.filter (Bare G p)
  have hP2 : P.card = 2 := (hCols p hp).1
  let B := H.filter (Bare G p)
  obtain ⟨hRootSelected,_⟩ := thirteen_ten_grade_nine_root_high_neighbors_selected_round4
    hG hNo14 hAlpha hLow hGrade hK hK10 hvK hv9 hv6 hKeep8 hKeep
      (mem_inter.mp hw).1 (mem_inter.mp hw).2 hw8 hWidth
  have hClass (r : Fin 67) (hr : r ∈ B) : r ∈ P ∨ r = z ∨ r = u := by
    have hrH := (mem_filter.mp hr).1
    have hpr := (mem_filter.mp hr).2
    by_cases hrK : r ∈ K
    · exact Or.inl (mem_filter.mpr ⟨mem_inter.mpr ⟨hrK,hrH⟩,hpr⟩)
    by_cases hrz : r = z
    · exact Or.inr (Or.inl hrz)
    by_cases hru : r = u
    · exact Or.inr (Or.inr hru)
    have hrR : r ∉ R := by
      intro hrR
      exact hJ hpJ (hRowsub hrR) hpr.1.ne hpr.1
    have hrv : r ≠ v := by
      intro he; subst r
      exact hpK (hRootSelected p hpH hpr.1.symm)
    have hrC : r ∈ C := mem_erase.mpr ⟨hru,mem_erase.mpr ⟨hrz,mem_erase.mpr
      ⟨hrv,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hrH,hrK⟩,hrR⟩⟩⟩⟩
    rw [hCeqp] at hrC
    have he := mem_singleton.mp hrC
    subst r
    exact False.elim (hpr.1.ne rfl)
  have hBsub : B ⊆ P ∪ ({z,u} : Finset (Fin 67)) := by
    intro r hr
    rcases hClass r hr with h | h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (by simp [h])
    · exact mem_union_right _ (by simp [h])
  have hB4 : B.card ≤ 4 := by
    have hh := card_le_card hBsub
    have hu := card_union_le P ({z,u} : Finset (Fin 67))
    have hc := card_insert_le z ({u} : Finset (Fin 67))
    simp only [card_singleton] at hc
    omega
  have hpNot7 : spokes G H p ≠ 7 := fun he =>
    thirteen_ten_seven_spoke_grade_nine_impossible hG hNo14 hAlpha hLow hGrade hpH he hp9
  have hpCap := hSpokes p hpH
  have hpSplit := bare_grade_spoke_split (G := G) (H := H) p
  have hB3 : 3 ≤ B.card := by
    change 3 ≤ bareContacts G H p
    omega
  have hp56 : spokes G H p = 5 ∨ spokes G H p = 6 := by
    change bareContacts G H p ≤ 4 at hB4
    omega
  have hMate : Bare G p z ∨ Bare G p u := by
    by_contra hn
    have hNotZ : ¬ Bare G p z := fun h => hn (Or.inl h)
    have hNotU : ¬ Bare G p u := fun h => hn (Or.inr h)
    have hSub : B ⊆ P := by
      intro r hr
      rcases hClass r hr with h | h | h
      · exact h
      · subst r; exact False.elim (hNotZ (mem_filter.mp hr).2)
      · subst r; exact False.elim (hNotU (mem_filter.mp hr).2)
    have hh := card_le_card hSub
    omega
  have hpzMiss : ¬ Bare G p z := by
    intro hpzBare
    have hzRow : z ∈ bareRow G p ∩ H :=
      mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hpzBare⟩, hzH⟩
    exact thirteen_ten_grade_nine_bare_row_no_seven_mark_round4
      hG hNo14 hAlpha hLow hGrade hH hpH hp9 z hzRow hz7
  have hpuBare : Bare G p u := hMate.resolve_left hpzMiss
  have hSub : B ⊆ P ∪ ({u} : Finset (Fin 67)) := by
    intro r hr
    rcases hClass r hr with h | h | h
    · exact mem_union_left _ h
    · subst r; exact False.elim (hpzMiss (mem_filter.mp hr).2)
    · exact mem_union_right _ (by simp [h])
  have hCap3 : B.card ≤ 3 := by
    have hh := card_le_card hSub
    have hu := card_union_le P ({u} : Finset (Fin 67))
    simp only [card_singleton] at hu
    omega
  have hp6 : spokes G H p = 6 := by
    change bareContacts G H p ≤ 3 at hCap3
    omega
  have hpPure := thirteen_ten_nine_six_pure hG hNo14 hAlpha hLow hGrade hp9 hp6
  exact ⟨hp6,hpPure,hpuBare⟩

#print axioms thirteen_ten_delta_five_added_nine_actual_row_profile_round4
end
end Erdos151.Order67.ElevenHighThirteen
