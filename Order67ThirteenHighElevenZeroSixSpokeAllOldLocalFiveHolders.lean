import Order67ThirteenHighElevenZeroSixSpokeAllOldLocalFiveCap

/-! A local (9,5) cut row forces its two private high holders to have grade sum at least 16. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_all_old_grade_nine_five_local_holder_grade_sum
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hPure : ∀ x ∈ bareRow G u ∩ H, PureAt G x ∧ bareDegree G x = 9)
    (hAllSix : ∀ x ∈ bareRow G u ∩ H, spokes G H x = 6)
    (hd : d ∈ ((H \ bareRow G u).erase u) \ ((H \ bareRow G u).erase u).filter
      (fun x => ∃ a ∈ bareRow G u \ H, OrdinaryPrivateAt G (bareRow G u) a x))
    (hd9 : bareDegree G d = 9) (hd5 : spokes G H d = 5)
    (hLocal : OrdinaryLocal G (bareRow G d)) :
    let A₀ := bareRow G u
    let S := A₀ ∩ H
    let W := (H \ A₀).erase u
    let R := W.filter (fun x => ∃ a ∈ A₀ \ H, OrdinaryPrivateAt G A₀ a x)
    (R.filter (Bare G d)).card = 2 ∧
      16 ≤ ∑ x ∈ R.filter (Bare G d), bareDegree G x := by
  dsimp
  let A₀ := bareRow G u
  let S := A₀ ∩ H
  let W := (H \ A₀).erase u
  let R := W.filter (fun x => ∃ a ∈ A₀ \ H, OrdinaryPrivateAt G A₀ a x)
  let A := bareRow G d
  have hACard : A.card = 9 := (TwelveHighUpper.bare_row_card d).trans hd9
  have hSplit := rank_eleven_all_old_grade_nine_five_cut_vertex_exact_contact_split
    c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix hd hd9 hd5
  rcases hSplit with ⟨hSRaw,hRRaw,hAHighRaw⟩
  have hSC : (S.filter (Bare G d)).card = 2 := by
    change (S.filter (Bare G d)).card = 2 at hSRaw
    exact hSRaw
  have hRC : (R.filter (Bare G d)).card = 2 := by
    change (R.filter (Bare G d)).card = 2 at hRRaw
    exact hRRaw
  have hAHigh : (A ∩ H).card = 4 := by simpa using hAHighRaw
  have hCoverSub :
      (S.filter (Bare G d)) ∪ (R.filter (Bare G d)) ⊆ A ∩ H := by
    intro x hx
    rcases mem_union.mp hx with hxS | hxR
    · have hxBare := (mem_filter.mp hxS).2
      have hxH := (mem_inter.mp (mem_filter.mp hxS).1).2
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hxBare⟩,hxH⟩
    · have hxBare := (mem_filter.mp hxR).2
      have hxW := (mem_filter.mp (mem_filter.mp hxR).1).1
      have hxH := (mem_sdiff.mp (mem_erase.mp hxW).2).1
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hxBare⟩,hxH⟩
  have hDis : Disjoint (S.filter (Bare G d)) (R.filter (Bare G d)) := by
    apply Finset.disjoint_left.mpr
    intro x hxS hxR
    have hxA₀ : x ∈ A₀ := (mem_inter.mp (mem_filter.mp hxS).1).1
    have hxRbase := (mem_filter.mp hxR).1
    have hxW := (mem_filter.mp hxRbase).1
    exact (mem_sdiff.mp (mem_erase.mp hxW).2).2 hxA₀
  have hUnionCard : ((S.filter (Bare G d)) ∪ (R.filter (Bare G d))).card = 4 := by
    rw [card_union_of_disjoint hDis,hSC,hRC]
  have hCover :
      (S.filter (Bare G d)) ∪ (R.filter (Bare G d)) = A ∩ H :=
    eq_of_subset_of_card_le hCoverSub (by rw [hAHigh,hUnionCard])
  have hSgrades : ∀ x ∈ S.filter (Bare G d), bareDegree G x = 9 := by
    intro x hx
    have hxS : x ∈ bareRow G u ∩ H := by simpa [S,A₀] using (mem_filter.mp hx).1
    exact (hPure x hxS).2
  have hSsum : (∑ x ∈ S.filter (Bare G d), bareDegree G x) = 18 := by
    calc
      _ = ∑ x ∈ S.filter (Bare G d), 9 := sum_congr rfl (fun x hx => hSgrades x hx)
      _ = 18 := by simp [hSC]
  have hEffLower : 52 ≤ effective G A := by
    have hdD : d ∈ W \ R := by change d ∈ W \ R; exact hd
    have hdH : d ∈ H :=
      (mem_sdiff.mp (mem_erase.mp (mem_sdiff.mp hdD).1).2).1
    have h := rank_eleven_all_old_grade_nine_five_local_row_effective_interval
      c hH hAlpha hSp hGrade hdH hd9 hd5 hLocal
    simpa [A] using h.1
  have hdNotA : d ∉ A := by
    intro h
    exact (mem_filter.mp h).2.1.ne rfl
  have hRootContacts : bareContacts G A d = 9 := by
    change (A.filter (Bare G d)).card = 9
    rw [(filter_eq_self (s := A)).mpr (fun x hx => (mem_filter.mp hx).2),
      (TwelveHighUpper.bare_row_card d).trans hd9]
  have hEx := single_le_sum (s := univ \ A)
    (f := fun x => bareContacts G A x - 2) (fun _ _ => Nat.zero_le _)
    (mem_sdiff.mpr ⟨mem_univ d,hdNotA⟩)
  change bareContacts G A d - 2 ≤ ∑ x ∈ univ \ A, (bareContacts G A x - 2) at hEx
  rw [hRootContacts] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess (G := G) (I := A)
    (TwelveHighUpper.bare_row_independent d)
  change (∑ x ∈ A, bareDegree G x) = effective G A +
    ∑ x ∈ univ \ A, (bareContacts G A x - 2) at hRaw
  have hTotalLower : 59 ≤ (∑ x ∈ A, bareDegree G x) := by rw [hRaw]; omega
  have hLowCard : (A \ H).card = 5 := by
    have hCut := (bare_row_cut (G := G) (H := H) d).1
    change (A ∩ H).card + spokes G H d = bareDegree G d at hCut
    have hHi : (A ∩ H).card = 4 := by omega
    have hCard := card_sdiff_add_card_inter A H
    rw [hACard,hHi] at hCard
    omega
  have hLowSum : (∑ x ∈ A \ H, bareDegree G x) ≤ 25 := by
    have h := sum_le_sum (s := A \ H) (g := fun _ => 5)
      (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const,smul_eq_mul,hLowCard] at h
    omega
  have hHighLower : 34 ≤ (∑ x ∈ A ∩ H, bareDegree G x) := by
    have hPart := sum_sdiff (f := fun x => bareDegree G x)
      (inter_subset_left : A ∩ H ⊆ A)
    rw [sdiff_inter_self_left] at hPart
    change (∑ x ∈ A \ H, bareDegree G x) +
      (∑ x ∈ A ∩ H, bareDegree G x) = (∑ x ∈ A, bareDegree G x) at hPart
    omega
  have hHighSplit :
      (∑ x ∈ A ∩ H, bareDegree G x) =
        (∑ x ∈ S.filter (Bare G d), bareDegree G x) +
        (∑ x ∈ R.filter (Bare G d), bareDegree G x) := by
    rw [← hCover,sum_union hDis]
  constructor
  · exact hRC
  · change 16 ≤ ∑ x ∈ R.filter (Bare G d), bareDegree G x
    rw [hSsum] at hHighSplit
    omega

#print axioms rank_eleven_all_old_grade_nine_five_local_holder_grade_sum
end Erdos151.Order67
