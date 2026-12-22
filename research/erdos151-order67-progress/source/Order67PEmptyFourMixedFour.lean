import Order67PEmptyFourMixedFourRows
import Order67PEmptyFourMixedCount
import Order67PEmptyFourFiveInactiveNoA

/-! Four grade-nine spokes cannot occur in the mixed four-hub case. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_four_mixed_not_four
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H) (huv : Bare G u v) :
    ((H.filter (fun y => spokes G H y = 8)).filter (fun y => bareDegree G y = 9)).card ≠ 4 := by
  intro hm
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let M := U.filter fun y => bareDegree G y = 9
  let K := X.filter fun x => ∀ y ∈ U, ¬ G.Adj x y
  change M.card = 4 at hm
  have hU4 : U.card = 4 := hCount
  have hM : M = U := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have hU9 (x : Fin 67) (hx : x ∈ U) : bareDegree G x = 9 :=
    (mem_filter.mp (show x ∈ M from hM.symm ▸ hx)).2
  have hX9 : X.card = 9 := by rw [card_sdiff_of_subset (filter_subset _ _),hH,hCount]
  obtain ⟨_,_,hKM,_⟩ :=
    noP_four_mixed_leaf_count hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv huv
  change K.card + M.card ≤ 9 at hKM
  have hNone := noP_four_five_inactive_no_type_a hG hNo14 hH hLow hSpokes hAlpha hP
    hCount (show K.card ≤ 5 by omega)
  obtain ⟨f,hf⟩ := (noP_four_grade_nine_hub_parents hG hNo14 hH hLow hSpokes hAlpha hP hCount).2
  have hMatch := (noP_four_mixed_matching hG hNo14 hH hLow hSpokes hAlpha hP hCount).2
  let Q := U.image f
  let F := X \ Q
  have hParent (x : Fin 67) (hx : x ∈ U) :
      f x ∈ X ∧ Bare G x (f x) ∧ U.filter (G.Adj (f x)) = {x} := by
    obtain ⟨hfx,hb,_⟩ := hf x hx (hU9 x hx)
    exact ⟨hfx,hb,(hMatch x hx (f x) (mem_sdiff.mp hfx).1 hb).2.1⟩
  have hQX : Q ⊆ X := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact (hParent x hx).1
  have hInj : Set.InjOn f (↑U : Set (Fin 67)) := by
    intro x hx y hy he
    have h := (hParent x hx).2.2
    have hy' : y ∈ U.filter (G.Adj (f x)) :=
      mem_filter.mpr ⟨hy,he.symm ▸ (hParent y hy).2.1.1.symm⟩
    rw [h] at hy'
    exact (mem_singleton.mp hy').symm
  have hQ4 : Q.card = 4 := (card_image_of_injOn hInj).trans hU4
  have hF5 : F.card = 5 := by rw [card_sdiff_of_subset hQX,hX9,hQ4]
  have hCover : H = U ∪ Q ∪ F := by
    ext x
    have h := fun hx : x ∈ Q => hQX hx
    simp only [F,X,mem_union,mem_sdiff] at *
    have hUH : x ∈ U → x ∈ H := fun hx => (mem_filter.mp hx).1
    tauto
  obtain ⟨I,hI₀⟩ := G.exists_isNIndepSet_indepNum
  have hI := hI₀.isIndepSet
  have hI13 : I.card = 13 := hI₀.card_eq.trans hAlpha
  let T := I ∩ X
  let A := T.filter fun x => bareDegree G x = 10
  obtain ⟨hUI,hd,_,_⟩ := noP_four_hubs_maximum_equality hG hNo14 hH hLow hSpokes hAlpha hP
    hCount hI hI13
  change U ⊆ I at hUI
  have hInactive (x : Fin 67) (hx : x ∈ T) (y : Fin 67) (hy : y ∈ U) : ¬ G.Adj x y := by
    intro h
    exact hI (mem_inter.mp hx).1 (hUI hy) h.ne h
  have hTF : T ⊆ F := by
    intro x hx
    refine mem_sdiff.mpr ⟨(mem_inter.mp hx).2,?_⟩
    intro h
    obtain ⟨y,hy,he⟩ := mem_image.mp h
    exact hInactive x hx y hy (he ▸ (hParent y hy).2.1.1.symm)
  have hTI : G.IsIndepSet T := fun x hx y hy hxy => hI (mem_inter.mp hx).1 (mem_inter.mp hy).1 hxy
  have hA0 : A.card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxT,hx10⟩ := mem_filter.mp hx
    obtain ⟨hxI,hxH,hxU⟩ := (mem_inter.mp hxT).imp_right mem_sdiff.mp
    have hh := single_le_sum (s := I ∩ H) (f := fun y => 7 - spokes G H y)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hxI,hxH⟩)
    have h8 := hSpokes x hxH
    have hn8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
    exact hNone x hxH hx10 (by omega)
  obtain ⟨_,hQuota⟩ := noP_four_maximum_type_a_crossing_bound hG hNo14 hH hLow hSpokes hAlpha hP
    hCount hI hI13
  change 2 * (9 - T.card) ≤ 4 + 2 * T.card + A.card at hQuota
  have hT4 : 4 ≤ T.card := by omega
  have hW : ∀ p ∈ Q, ∃ w ∈ T, Bare G p w := by
    intro p hp
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hp
    obtain ⟨hpX,hlp,hRow⟩ := hParent l hl
    have hpH := (mem_sdiff.mp hpX).1
    have hpI : f l ∉ I := fun h => hI (hUI hl) h hlp.1.ne hlp.1
    have hCut := (noP_four_hubs_maximum_crossings hG hNo14 hH hLow hSpokes hAlpha hP hCount hI hI13).2
      (f l) hpH hpI
    by_contra! hn
    have hSub : (I ∩ H).filter (Bare G (f l)) ⊆ {l} := by
      intro x hx
      obtain ⟨⟨hxI,hxH⟩,hpx⟩ := (mem_filter.mp hx).imp_left mem_inter.mp
      by_cases hxU : x ∈ U
      · have h : x ∈ U.filter (G.Adj (f l)) := mem_filter.mpr ⟨hxU,hpx.1⟩
        rwa [hRow] at h
      · exact (hn x (mem_inter.mpr ⟨hxI,mem_sdiff.mpr ⟨hxH,hxU⟩⟩) hpx).elim
    have hh := card_le_card hSub
    rw [card_singleton] at hh
    change bareContacts G (I ∩ H) (f l) ≤ 1 at hh
    omega
  let w (p : Fin 67) := if hp : p ∈ Q then Classical.choose (hW p hp) else p
  have hw (p : Fin 67) (hp : p ∈ Q) : w p ∈ T ∧ Bare G p (w p) := by
    simpa only [w,dif_pos hp] using Classical.choose_spec (hW p hp)
  have hQpos : Q.Nonempty := card_pos.mp (by omega)
  have hTerminal (l : Fin 67) (hl : l ∈ U) :
      ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ f l ∈ J ∩ X ∧
        J ∩ U = U.erase l ∧ (J ∩ X).card = 4 ∧
        (∀ x ∈ J ∩ X, bareDegree G x = 9 ∧ spokes G H x = 7) ∧
        (∀ x ∈ (H \ J).erase l, 2 ≤ bareContacts G (J ∩ H) x) := by
    obtain ⟨hlH,hl8⟩ := mem_filter.mp hl
    obtain ⟨hpX,hlp,_⟩ := hParent l hl
    obtain ⟨hGrade,_,J,hJ,hpJ,_,hJrow,hX4,hX7,hCut,hRaw⟩ :=
      noP_four_mixed_raw_bounds hG hNo14 hH hLow hSpokes hAlpha hP hCount
        hlH hl8 (mem_sdiff.mp hpX).1 hlp
    change 40 ≤ M.card + ∑ x ∈ J ∩ X, bareDegree G x at hRaw
    change (J ∩ X).card = 4 at hX4
    have hCap (x : Fin 67) (hx : x ∈ J ∩ X) : bareDegree G x ≤ 9 := by
      have hxH := (mem_sdiff.mp (mem_inter.mp hx).2).1
      have h := hGrade x hxH
      have hn : bareDegree G x ≠ 10 := fun he => hNone x hxH he (hX7 x hx)
      omega
    refine ⟨J,hJ,mem_inter.mpr ⟨hpJ,hpX⟩,hJrow,hX4,?_,hCut⟩
    intro x hx
    refine ⟨?_,hX7 x hx⟩
    have hB := hCap x hx
    have hS := sum_le_sum (s := (J ∩ X).erase x) (g := fun _ => 9)
      (fun y hy => hCap y (mem_of_mem_erase hy))
    simp only [sum_const,nsmul_eq_mul,card_erase_of_mem hx,hX4] at hS
    have hSplit := sum_erase_add (s := J ∩ X) (f := bareDegree G) hx
    omega
  refine noP_four_mixed_four_rows_impossible hCover hTF hTI hF5 hT4 hInactive hw ?_ hQpos ?_
  · intro p hp x hx hpx
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hp
    obtain ⟨J,_,hpX,_,_,hGrades,_⟩ := hTerminal l hl
    obtain ⟨hb,hc⟩ := hGrades (f l) hpX
    have hpQ : f l ∈ Q := mem_image.mpr ⟨l,hl,rfl⟩
    have ⟨hwT,hpw⟩ := hw (f l) hpQ
    have hwl : w (f l) ≠ l := fun he =>
      (mem_sdiff.mp (mem_inter.mp hwT).2).2 (he.symm ▸ hl)
    have hlp := (hParent l hl).2.1
    let N := H.filter (Bare G (f l))
    have hN2 : N.card = 2 := by
      obtain ⟨he,he'⟩ := ManyHigh.bare_row_cut (G := G) (H := H) (f l)
      rw [he'] at he
      change N.card + spokes G H (f l) = bareDegree G (f l) at he
      omega
    have hPair : ({w (f l),l} : Finset (Fin 67)) = N := by
      apply eq_of_subset_of_card_le
      · apply insert_subset
          (mem_filter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hwT).2).1,hpw⟩)
        exact singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp hl).1,
          ⟨hlp.1.symm,fun ⟨z,hz₁,hz₂⟩ => hlp.2 ⟨z,hz₂,hz₁⟩⟩⟩)
      · rw [card_pair hwl,hN2]
    have hxX := (mem_sdiff.mp hx).1
    have hxN : x ∈ N := mem_filter.mpr ⟨(mem_sdiff.mp hxX).1,hpx⟩
    rw [←hPair] at hxN
    rcases mem_insert.mp hxN with he | he
    · exact he
    · exact ((mem_sdiff.mp hxX).2 ((mem_singleton.mp he).symm ▸ hl)).elim
  · intro p hp
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hp
    obtain ⟨J,hJ,hpJ,hJU,hX4,hGrades,hCut⟩ := hTerminal l hl
    let C := (J ∩ X).erase (f l)
    have hC3 : C.card = 3 := by rw [card_erase_of_mem hpJ,hX4]
    have hCF : C ⊆ F := by
      intro x hx
      obtain ⟨hxp,hxJ,hxX⟩ := (mem_erase.mp hx).imp_right mem_inter.mp
      refine mem_sdiff.mpr ⟨hxX,?_⟩
      intro hxQ
      obtain ⟨y,hy,hyx⟩ := mem_image.mp hxQ
      have hyl : y ≠ l := fun he => hxp (hyx.symm.trans (congrArg f he))
      have hyJ := (mem_inter.mp (show y ∈ J ∩ U from hJU.symm ▸ mem_erase.mpr ⟨hyl,hy⟩)).1
      have hyb : Bare G y x := hyx ▸ (hParent y hy).2.1
      exact hJ hyJ hxJ hyb.1.ne hyb.1
    have hCJ : C ⊆ J := fun _ hx => (mem_inter.mp (mem_of_mem_erase hx)).1
    have hpQ : f l ∈ Q := mem_image.mpr ⟨l,hl,rfl⟩
    have ⟨hwT,hpw⟩ := hw (f l) hpQ
    have hwX := (mem_inter.mp hwT).2
    have hwH := (mem_sdiff.mp hwX).1
    have hwJ : w (f l) ∉ J := fun h => hJ (mem_inter.mp hpJ).1 h hpw.1.ne hpw.1
    have hwl : w (f l) ≠ l := fun he => (mem_sdiff.mp hwX).2 (he.symm ▸ hl)
    have hFloor := hCut (w (f l)) (mem_erase.mpr ⟨hwl,mem_sdiff.mpr ⟨hwH,hwJ⟩⟩)
    refine ⟨C,hCF,hC3,?_,?_,?_,?_⟩
    · exact fun x hx y hy hxy => hJ (hCJ hx) (hCJ hy) hxy
    · intro x hx hpx
      exact hJ (mem_inter.mp hpJ).1 (hCJ hx) hpx.ne hpx
    · intro x hx
      obtain ⟨hb,hc⟩ := hGrades x (mem_of_mem_erase hx)
      obtain ⟨he,he'⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
      rw [he'] at he
      omega
    · apply hFloor.trans
      apply card_le_card
      apply filter_subset_filter
      intro x hx
      obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
      by_cases hxU : x ∈ U
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hxU)))
      · by_cases he : x = f l
        · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_singleton.mpr he))))
        · exact mem_union.mpr (Or.inr (mem_erase.mpr ⟨he,mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hxH,hxU⟩⟩⟩))

#print axioms noP_four_mixed_not_four
end Erdos151.Order67.ThirteenHighThirteen
