import Order67ThirteenHighElevenZeroSixSpokeNineSixLowSlot
import Order67ThirteenHighElevenZeroSixSpokeNineSixGeometry
import Order67ThirteenHighElevenZeroSixSpokeNineFivePure
import Order67AtMostFiveHighCommon
import Order67ThirteenHighElevenZeroSixSpokeAllOldPrivateEquality

/-! The actual high fibre at a low slot has size at most three. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open AtMostFiveHigh (fiber fiber_contact fiber_private fiber_card_le_two)

open Classical in
theorem rank_eleven_all_old_low_slot_high_fiber_card_le_three
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u a : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (ha : a ∈ bareRow G u) (haH : a ∉ H) :
    (fiber G (bareRow G u) (H \ bareRow G u) a).card ≤ 3 := by
  let A := bareRow G u
  let S := A ∩ H

  have hS3 : S.card = 3 := by
    have h := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at h
    omega
  let Q := fiber G A (H \ A) a
  obtain ⟨_,hPair⟩ := rank_eleven_six_spoke_nine_six_fiber_geometry
    c hH hAlpha hSp hGrade hu hu9 hu6
  have hQP (x : Fin 67) (hx : x ∈ Q) : OrdinaryPrivateAt G A a x :=
    fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hNoTriple (T : Finset (Fin 67)) (hTQ : T ⊆ Q) (hT3 : T.card = 3)
      (hTI : G.IsIndepSet T) : False :=
    rank_eleven_six_spoke_nine_six_no_independent_private_triple c hH hAlpha hSp hGrade
      hu hu9 hu6 ha hT3 (fun x hx => hQP x (hTQ hx)) hTI
  by_cases hPure : ∃ x ∈ Q, PureAt G x
  · obtain ⟨x,hx,hxPure⟩ := hPure
    have hMiss (z : Fin 67) (hz : z ∈ Q) : ¬ G.Adj x z :=
      fun hadj => (hxPure a (fiber_contact hx).2).2 ⟨z,hadj.symm,(fiber_contact hz).2⟩
    have hRestClique : G.IsClique (Q.erase x : Set (Fin 67)) := by
      intro y hy z hz hyz
      change y ∈ Q.erase x at hy
      change z ∈ Q.erase x at hz
      by_contra hnot
      have hyQ := mem_of_mem_erase hy
      have hzQ := mem_of_mem_erase hz
      have hInd : G.IsIndepSet ({x,y,z} : Finset (Fin 67)) :=
        indep_insert_of_misses
          (indep_insert_of_misses (by simp : G.IsIndepSet ({z} : Finset (Fin 67)))
            (fun w hw => by rw [mem_singleton.mp hw]; exact hnot))
          (fun w hw => hMiss w (insert_subset hyQ (singleton_subset_iff.mpr hzQ) hw))
      have hTriple : ({x,y,z} : Finset (Fin 67)).card = 3 := by
        rw [card_insert_of_notMem (by simp [Ne.symm (ne_of_mem_erase hy),Ne.symm (ne_of_mem_erase hz)]),card_pair hyz]
      exact hNoTriple _ (insert_subset hx (insert_subset hyQ (singleton_subset_iff.mpr hzQ))) hTriple hInd
    have hFiberErase : fiber G A (Q.erase x) a = Q.erase x :=
      filter_eq_self.mpr fun z hz => (mem_filter.mp (mem_of_mem_erase hz)).2
    have hEraseCap : (Q.erase x).card ≤ 2 := hFiberErase ▸ fiber_card_le_two c.fourFree
      (fun y hy z hz hne => hRestClique (mem_filter.mp hy).1 (mem_filter.mp hz).1 hne)
    rw [card_erase_of_mem hx] at hEraseCap
    change Q.card ≤ 3
    omega
  · push Not at hPure
    let Y := Q.filter (fun x => bareDegree G x = 9)
    let Z := Q.filter (fun x => bareDegree G x ≠ 9)
    have hY : Y.card ≤ 1 := card_le_one.mpr fun x hx y hy => by
      by_contra hxy
      obtain ⟨hxQ,hx9⟩ := mem_filter.mp hx
      obtain ⟨hyQ,hy9⟩ := mem_filter.mp hy
      exact rank_eleven_six_spoke_nine_six_low_slot_no_two_impure_nines
        c hH hAlpha hSp hGrade hu hu9 hu6 ha haH
        ((mem_sdiff.mp (mem_filter.mp hxQ).1).1) ((mem_sdiff.mp (mem_filter.mp hyQ).1).1)
        (fiber_private hxQ (mem_sdiff.mp (mem_filter.mp hxQ).1).2)
        (fiber_private hyQ (mem_sdiff.mp (mem_filter.mp hyQ).1).2) hxy hx9 hy9
        (hPure x hxQ) (hPure y hyQ)
    have hZClique : G.IsClique (Z : Set (Fin 67)) := by
      intro x hx y hy hxy
      by_contra hn
      obtain ⟨hxQ,hx9⟩ := mem_filter.mp hx
      obtain ⟨hyQ,hy9⟩ := mem_filter.mp hy
      have h := rank_eleven_six_spoke_nine_six_low_pair_requires_grade_nines
        c hH hAlpha hSp hGrade hu hu9 hu6 ha
        (fiber_private hxQ (mem_sdiff.mp (mem_filter.mp hxQ).1).2)
        (fiber_private hyQ (mem_sdiff.mp (mem_filter.mp hyQ).1).2) hxy hn
      have he : ({x,y} : Finset (Fin 67)).filter (fun z => bareDegree G z = 9) = ∅ := by
        ext z
        simp only [mem_filter,mem_insert,mem_singleton,notMem_empty,iff_false]
        rintro ⟨rfl | rfl,hz⟩
        · exact hx9 hz
        · exact hy9 hz
      rw [he,union_empty] at h
      change 4 ≤ (S.filter (fun z => bareDegree G z = 9)).card at h
      have hs := card_le_card (filter_subset (fun z => bareDegree G z = 9) S)
      omega
    have hFiberZ : fiber G A Z a = Z := filter_eq_self.mpr fun z hz =>
      (mem_filter.mp (mem_filter.mp hz).1).2
    have hZ : Z.card ≤ 2 := hFiberZ ▸ fiber_card_le_two c.fourFree
      (fun x hx y hy hne => hZClique (mem_filter.mp hx).1 (mem_filter.mp hy).1 hne)
    have hPart := card_filter_add_card_filter_not (s := Q) (fun x => bareDegree G x = 9)
    change Y.card + Z.card = Q.card at hPart
    change Q.card ≤ 3
    omega

open Classical in
theorem rank_eleven_all_old_seven_holder_slot_count_profiles
    {α : Type} [DecidableEq α] (L : Finset α) (p q : α → ℕ)
    (hL : L.card = 6) (hQ3 : ∀ a ∈ L, q a ≤ 3)
    (hBound : ∀ a ∈ L, 2 * p a ≤ 4 + q a)
    (hp : (∑ a ∈ L, p a) = 15) (hq : (∑ a ∈ L, q a) = 7) :
    (∃ a ∈ L, q a = 1 ∧ (∑ b ∈ L.erase a, q b) = 6 ∧
      (∀ b ∈ L.erase a, q b = 0 ∨ q b = 2) ∧
      ∀ b ∈ L.erase a, 2 * p b = 4 + q b) ∨
    (∃ a ∈ L, q a = 3 ∧ (∑ b ∈ L.erase a, q b) = 4 ∧
      (∀ b ∈ L.erase a, q b = 0 ∨ q b = 2) ∧
      ∀ b ∈ L.erase a, 2 * p b = 4 + q b) := by
  have hSlack := rank_eleven_all_old_six_slot_slack_classification L p q hL hBound hp
    (by omega) (by omega)
  rcases hSlack with ⟨hSix,_⟩ | ⟨_,a,ha,hOdd,hRest⟩
  · omega
  have hQA : q a = 1 ∨ q a = 3 := by
    have hqa := hQ3 a ha
    omega
  have hRestParity (b : α) (hb : b ∈ L.erase a) : q b = 0 ∨ q b = 2 := by
    have hbL := mem_of_mem_erase hb
    have hEq := hRest b hbL (ne_of_mem_erase hb)
    have hqb := hQ3 b hbL
    omega
  have hSumErase : (∑ b ∈ L.erase a, q b) + q a = 7 := by
    have he := sum_erase_add L q ha
    rw [hq] at he
    exact he
  rcases hQA with hqa1 | hqa3
  · left
    refine ⟨a,ha,hqa1,?_,?_,?_⟩
    · omega
    · intro b hb
      exact hRestParity b hb
    · intro b hb
      exact hRest b (mem_of_mem_erase hb) (ne_of_mem_erase hb)
  · right
    refine ⟨a,ha,hqa3,?_,?_,?_⟩
    · omega
    · intro b hb
      exact hRestParity b hb
    · intro b hb
      exact hRest b (mem_of_mem_erase hb) (ne_of_mem_erase hb)
#print axioms rank_eleven_all_old_seven_holder_slot_count_profiles
open Classical in
theorem rank_eleven_all_old_seven_holder_actual_slot_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hPure : ∀ x ∈ bareRow G u ∩ H, PureAt G x ∧ bareDegree G x = 9)
    (hAllSix : ∀ x ∈ bareRow G u ∩ H, spokes G H x = 6)
    (hR7 : (Finset.filter (fun x => ∃ b ∈ bareRow G u \ H,
      OrdinaryPrivateAt G (bareRow G u) b x) ((H \ bareRow G u).erase u)).card = 7) :
    (∃ a ∈ bareRow G u \ H,
      (fiber G (bareRow G u) (((H \ bareRow G u).erase u).filter
        (fun x => ∃ b ∈ bareRow G u \ H, OrdinaryPrivateAt G (bareRow G u) b x)) a).card = 1 ∧
      (∑ b ∈ (bareRow G u \ H).erase a,
        (fiber G (bareRow G u) (((H \ bareRow G u).erase u).filter
          (fun x => ∃ z ∈ bareRow G u \ H, OrdinaryPrivateAt G (bareRow G u) z x)) b).card) = 6 ∧
      (∀ b ∈ (bareRow G u \ H).erase a,
        (fiber G (bareRow G u) (((H \ bareRow G u).erase u).filter
          (fun x => ∃ z ∈ bareRow G u \ H, OrdinaryPrivateAt G (bareRow G u) z x)) b).card = 0 ∨
        (fiber G (bareRow G u) (((H \ bareRow G u).erase u).filter
          (fun x => ∃ z ∈ bareRow G u \ H, OrdinaryPrivateAt G (bareRow G u) z x)) b).card = 2) ∧
      ∀ b ∈ (bareRow G u \ H).erase a,
        2 * (fiber G (bareRow G u) (univ \ bareRow G u) b).card = 4 +
          (fiber G (bareRow G u) (((H \ bareRow G u).erase u).filter
            (fun x => ∃ z ∈ bareRow G u \ H, OrdinaryPrivateAt G (bareRow G u) z x)) b).card) ∨
    (∃ a ∈ bareRow G u \ H,
      (fiber G (bareRow G u) (((H \ bareRow G u).erase u).filter
        (fun x => ∃ b ∈ bareRow G u \ H, OrdinaryPrivateAt G (bareRow G u) b x)) a).card = 3 ∧
      (∑ b ∈ (bareRow G u \ H).erase a,
        (fiber G (bareRow G u) (((H \ bareRow G u).erase u).filter
          (fun x => ∃ z ∈ bareRow G u \ H, OrdinaryPrivateAt G (bareRow G u) z x)) b).card) = 4 ∧
      (∀ b ∈ (bareRow G u \ H).erase a,
        (fiber G (bareRow G u) (((H \ bareRow G u).erase u).filter
          (fun x => ∃ z ∈ bareRow G u \ H, OrdinaryPrivateAt G (bareRow G u) z x)) b).card = 0 ∨
        (fiber G (bareRow G u) (((H \ bareRow G u).erase u).filter
          (fun x => ∃ z ∈ bareRow G u \ H, OrdinaryPrivateAt G (bareRow G u) z x)) b).card = 2) ∧
      ∀ b ∈ (bareRow G u \ H).erase a,
        2 * (fiber G (bareRow G u) (univ \ bareRow G u) b).card = 4 +
          (fiber G (bareRow G u) (((H \ bareRow G u).erase u).filter
            (fun x => ∃ z ∈ bareRow G u \ H, OrdinaryPrivateAt G (bareRow G u) z x)) b).card) := by
  let A := bareRow G u
  let L := A \ H
  let O := univ \ A
  let R := ((H \ A).erase u).filter (fun x => ∃ b ∈ L, OrdinaryPrivateAt G A b x)
  let p (a : Fin 67) := (fiber G A O a).card
  let q (a : Fin 67) := (fiber G A R a).card
  have hS3 : (A ∩ H).card = 3 := by
    have h := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at h
    omega
  have hL6 : L.card = 6 := by
    have h := card_sdiff_add_card_inter A H
    change L.card + (A ∩ H).card = A.card at h
    have hA9 := (TwelveHighUpper.bare_row_card u).trans hu9
    change A.card = 9 at hA9
    rw [hS3,hA9] at h
    omega
  obtain ⟨_,_,_,_,hp,hqLow,hqHigh,⟨hBound,hSumEq⟩⟩ :=
    rank_eleven_six_spoke_all_old_nine_six_exact_private_profile
      c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix
  have hqSum : (∑ a ∈ L, q a) = 7 := by
    change (∑ a ∈ L, (fiber G A R a).card) = R.card at hSumEq
    rw [hSumEq]
    change R.card = 7
    exact hR7
  have hQ3 (a : Fin 67) (ha : a ∈ L) : q a ≤ 3 := by
    have haA := (mem_sdiff.mp ha).1
    have haH := (mem_sdiff.mp ha).2
    have hCap := rank_eleven_all_old_low_slot_high_fiber_card_le_three
      c hH hAlpha hSp hGrade hu hu9 hu6 haA haH
    have hSub : fiber G A R a ⊆ fiber G A (H \ A) a := by
      intro x hx
      obtain ⟨hxR,hxContact⟩ := mem_filter.mp hx
      have hxW := (mem_filter.mp hxR).1
      have hxCut := (mem_erase.mp hxW).2
      have hxHigh := (mem_sdiff.mp hxCut).1
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxHigh,(mem_sdiff.mp hxCut).2⟩,hxContact⟩
    have hCard := card_le_card hSub
    change q a ≤ 3
    exact hCard.trans hCap
  have hProfiles := rank_eleven_all_old_seven_holder_slot_count_profiles
    L p q hL6 hQ3 hBound hp hqSum
  rcases hProfiles with hOne | hThree
  · obtain ⟨a,ha,haQ,hsum,hpar,hrest⟩ := hOne
    exact Or.inl ⟨a,ha,haQ,hsum,hpar,hrest⟩
  · obtain ⟨a,ha,haQ,hsum,hpar,hrest⟩ := hThree
    exact Or.inr ⟨a,ha,haQ,hsum,hpar,hrest⟩
#print axioms rank_eleven_all_old_seven_holder_actual_slot_profile
#print axioms rank_eleven_all_old_low_slot_high_fiber_card_le_three
end Erdos151.Order67
