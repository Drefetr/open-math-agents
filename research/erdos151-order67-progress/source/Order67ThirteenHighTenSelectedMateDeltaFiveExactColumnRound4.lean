import Order67ThirteenHighTenSelectedMateDeltaFiveDeficientRound4
import Order67ThirteenHighTenMAtMostTwoNoSelectedRootLowRound4
/-! Exact high-cut conservation makes the delta-five residual shortage exactly one. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_selected_delta_five_exact_deficient_column_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v w z : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hKeep8 : 8 ≤ bareContacts G K v) (hw : w ∈ K ∩ H) (hw8 : bareDegree G w = 8)
    (hOther : ∀ x ∈ K ∩ H, x ≠ w → bareDegree G x = 9)
    (hDelta : (∑ x ∈ K ∩ H, (7 - spokes G H x)) = 5)
    (hz : z ∈ (H.filter (fun x => spokes G H x = 7)) \ K)
    (hzContact : bareContacts G (K ∩ H) z = 0) :
    let R := ((H \ K).erase v).erase z
    let D := R.filter (fun x => bareContacts G (K ∩ H) x < 2)
    D.card = 1 ∧ (∀ x ∈ D, bareContacts G (K ∩ H) x = 1) ∧
      (∑ x ∈ R, (2 - bareContacts G (K ∩ H) x)) = 1 := by
  let T := K ∩ H
  let O := H \ K
  let R := (O.erase v).erase z
  let D := R.filter (fun x => bareContacts G T x < 2)
  have hvH := (mem_sdiff.mp hv).1
  have hvK := (mem_sdiff.mp hv).2
  have hzH := (mem_filter.mp (mem_sdiff.mp hz).1).1
  have hz7 := (mem_filter.mp (mem_sdiff.mp hz).1).2
  have hzK := (mem_sdiff.mp hz).2
  have hzv : z ≠ v := by intro he; subst z; omega
  have hzOv : z ∈ O.erase v := mem_erase.mpr ⟨hzv,mem_sdiff.mpr ⟨hzH,hzK⟩⟩
  have hvO : v ∈ O := hv
  have hO8 : O.card = 8 := by
    have hh := card_sdiff_add_card_inter H K
    rw [inter_comm H K,hWidth,hH] at hh
    change O.card + 5 = 13 at hh
    omega
  have hR6 : R.card = 6 := by
    change ((O.erase v).erase z).card = 6
    rw [card_erase_of_mem hzOv,card_erase_of_mem hvO,hO8]
  have hGrade44 : (∑ x ∈ T, bareDegree G x) = 44 := by
    have hErase := sum_erase_add (s := T) (f := bareDegree G) hw
    have hT4 : (T.erase w).card = 4 := by rw [card_erase_of_mem hw]; omega
    have hRest : (∑ x ∈ T.erase w, bareDegree G x) = 36 := by
      calc
        _ = ∑ _x ∈ T.erase w, (9 : ℕ) := by
          apply sum_congr rfl
          intro x hx
          exact hOther x (mem_of_mem_erase hx) (mem_erase.mp hx).1
        _ = 36 := by simp [hT4]
    rw [hRest,hw8] at hErase
    omega
  have hSpoke30 : (∑ x ∈ T, spokes G H x) = 30 := by
    have hEq : (∑ x ∈ T, ((7 - spokes G H x) + spokes G H x)) = 35 := by
      calc
        _ = ∑ _x ∈ T, (7 : ℕ) := by
          apply sum_congr rfl
          intro x hx
          exact Nat.sub_add_cancel (hSpokes x (mem_inter.mp hx).2)
        _ = 35 := by simp [T,hWidth]
    rw [sum_add_distrib] at hEq
    change (∑ x ∈ T, (7 - spokes G H x)) = 5 at hDelta
    omega
  have hHigh14 : (∑ x ∈ T, bareContacts G H x) = 14 := by
    have hParts : (∑ x ∈ T, bareDegree G x) =
        (∑ x ∈ T, spokes G H x) + (∑ x ∈ T, bareContacts G H x) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x hx
      exact bare_grade_spoke_split (G := G) (H := H) x
    omega
  have hComm := sum_bareContacts_comm (G := G) H T
  have hSelectedZero : (∑ x ∈ T, bareContacts G T x) = 0 := by
    apply sum_eq_zero
    intro x hx
    have he : T.filter (Bare G x) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro a ha hxa
      exact hK (mem_inter.mp hx).1 (mem_inter.mp ha).1 hxa.1.ne hxa.1
    change (T.filter (Bare G x)).card = 0
    rw [he]; simp
  have hHT : T ⊆ H := inter_subset_right
  have hHSplit := sum_sdiff (f := fun x => bareContacts G T x) hHT
  have hHO : H \ T = O := by
    ext x; simp [T,O]
  rw [hHO] at hHSplit
  have hErV := sum_erase_add (s := O) (f := fun x => bareContacts G T x) hvO
  have hErZ := sum_erase_add (s := O.erase v) (f := fun x => bareContacts G T x) hzOv
  change (∑ x ∈ R, bareContacts G T x) + bareContacts G T z = ∑ x ∈ O.erase v, bareContacts G T x at hErZ
  change bareContacts G T z = 0 at hzContact
  obtain ⟨_,hVcontacts,hOthers⟩ := thirteen_ten_grade_nine_root_low_anchors_round4
    hG hNo14 hAlpha hLow hGrade hK hK10 hvK hKeep8 hKeep
      (mem_inter.mp hw).1 (mem_inter.mp hw).2 hw8 hWidth
  change bareContacts G T v = 3 at hVcontacts
  have hRsum : (∑ x ∈ R, bareContacts G T x) = 11 := by omega
  have hEachBound (x : Fin 67) (hx : x ∈ R) : bareContacts G T x ≤ 2 := by
    have hxOv := (mem_erase.mp hx).2
    have hxO := (mem_erase.mp hxOv).2
    have hxK := (mem_sdiff.mp hxO).2
    have hxv := (mem_erase.mp hxOv).1
    have hB := hOthers x hxK hxv
    have hSub : T.filter (Bare G x) ⊆ K.filter (Bare G x) := by
      intro a ha
      exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩
    have hh := card_le_card hSub
    change bareContacts G T x ≤ bareContacts G K x at hh
    omega
  have hShort : (∑ x ∈ R, (2 - bareContacts G T x)) = 1 := by
    have hPart : (∑ x ∈ R, ((2 - bareContacts G T x) + bareContacts G T x)) = 12 := by
      calc
        _ = ∑ _x ∈ R, (2 : ℕ) := by
          apply sum_congr rfl
          intro x hx
          exact Nat.sub_add_cancel (hEachBound x hx)
        _ = 12 := by simp [hR6]
    rw [sum_add_distrib] at hPart
    omega
  have hEachPositive (x : Fin 67) (hx : x ∈ R) : 1 ≤ bareContacts G T x := by
    have hxShort := single_le_sum (s := R) (f := fun x => 2 - bareContacts G T x)
      (fun _ _ => Nat.zero_le _) hx
    omega
  have hDone : D.card ≤ 1 := thirteen_ten_selected_delta_five_deficient_columns_at_most_one_round4
    hG hNo14 hAlpha hLow hH hSpokes hK hK10 hv hv6 hWidth hKeep (by omega) hz hzContact
  have hDpos : 0 < D.card := by
    by_contra hn
    have hD0 : D.card = 0 := by omega
    have hEmpty := card_eq_zero.mp hD0
    have hZero : (∑ x ∈ R, (2 - bareContacts G T x)) = 0 := by
      apply sum_eq_zero
      intro x hx
      have hn : ¬ bareContacts G T x < 2 := by
        intro hc
        have hm : x ∈ D := mem_filter.mpr ⟨hx,hc⟩
        rw [hEmpty] at hm
        simpa using hm
      omega
    omega
  change D.card = 1 ∧ (∀ x ∈ D, bareContacts G T x = 1) ∧
    (∑ x ∈ R, (2 - bareContacts G T x)) = 1
  refine ⟨by omega,?_,hShort⟩
  intro x hx
  have hxR := (mem_filter.mp hx).1
  have hlt := (mem_filter.mp hx).2
  have hpos := hEachPositive x hxR
  omega

#print axioms thirteen_ten_selected_delta_five_exact_deficient_column_round4
end
end Erdos151.Order67.ElevenHighThirteen
