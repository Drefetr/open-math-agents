import Order67ThirteenHighElevenZeroSixSpokeAllOldLocalSupports

/-! Grade restrictions on the three matched-cut spokes forced by their local-ten supports. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open AtMostFiveHigh (ordinaryContacts)

open Classical in
theorem rank_eleven_all_old_spoke_cut_pair_has_grade_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u s d₁ d₂ : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hPure : ∀ x ∈ bareRow G u ∩ H, PureAt G x ∧ bareDegree G x = 9)
    (hAllSix : ∀ x ∈ bareRow G u ∩ H, spokes G H x = 6)
    (hs : s ∈ bareRow G u ∩ H)
    (hd₁ : d₁ ∈ H \ bareRow G u) (hd₂ : d₂ ∈ H \ bareRow G u)
    (hNe : d₁ ≠ d₂) (hNotU₁ : d₁ ≠ u) (hNotU₂ : d₂ ≠ u)
    (hBare₁ : Bare G s d₁) (hBare₂ : Bare G s d₂) :
    bareDegree G d₁ = 9 ∨ bareDegree G d₂ = 9 := by
  obtain ⟨J,hJ,hLoc,hStep,hWidth,hRet,hLow,hDPair,hNoS,hExtra⟩ :=
    rank_eleven_all_old_t_terminal_support_shape c hH hAlpha hSp hGrade hu hu9 hu6
      hPure hAllSix hs
  obtain ⟨_,hProfileWidth,hRetHi,hLowContacts,hP4,hDef⟩ :=
    rank_eleven_six_spoke_nine_six_step_profile c hH hAlpha hSp hGrade
      ((mem_inter.mp hs).2) ((hPure s hs).2) (hAllSix s hs) hJ hStep
  let X := J ∩ H
  let P := X.filter (fun x => bareDegree G x = 9)
  have hX : X.card = 5 := hWidth
  have huJ : u ∈ X := by
    exact mem_inter.mpr ⟨hLow,hu⟩
  have hd₁H : d₁ ∈ H := (mem_sdiff.mp hd₁).1
  have hd₂H : d₂ ∈ H := (mem_sdiff.mp hd₂).1
  have hd₁J : d₁ ∈ X := by
    apply mem_inter.mpr
    refine ⟨hRet ?_,hd₁H⟩
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hBare₁⟩,hd₁H⟩
  have hd₂J : d₂ ∈ X := by
    apply mem_inter.mpr
    refine ⟨hRet ?_,hd₂H⟩
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hBare₂⟩,hd₂H⟩
  have huNe₁ : u ≠ d₁ := by
    intro he
    exact hNotU₁ he.symm
  have huNe₂ : u ≠ d₂ := by
    intro he
    exact hNotU₂ he.symm
  have hP4' : 4 ≤ P.card := by simpa [P] using hP4
  by_contra hn
  have hBad₁ : bareDegree G d₁ ≠ 9 := by intro hh; exact hn (Or.inl hh)
  have hBad₂ : bareDegree G d₂ ≠ 9 := by intro hh; exact hn (Or.inr hh)
  have hTriple : ({u,d₁,d₂} : Finset (Fin 67)) ⊆ X := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact huJ
    · exact hd₁J
    · exact hd₂J
  have hTripleCard : ({u,d₁,d₂} : Finset (Fin 67)).card = 3 := by
    simp [huNe₁,huNe₂,hNe]
  have hDiffCard : (X \ ({u,d₁,d₂} : Finset (Fin 67))).card = 2 := by
    have := card_sdiff_add_card_inter X ({u,d₁,d₂} : Finset (Fin 67))
    have hInter : (X ∩ ({u,d₁,d₂} : Finset (Fin 67))).card = 3 := by
      rw [inter_eq_right.mpr hTriple,hTripleCard]
    omega
  have hPsub : P ⊆ insert u (X \ ({u,d₁,d₂} : Finset (Fin 67))) := by
    intro x hx
    have hxX : x ∈ X := (mem_filter.mp hx).1
    have hxGrade : bareDegree G x = 9 := (mem_filter.mp hx).2
    by_cases hxu : x = u
    · exact mem_insert.mpr (Or.inl hxu)
    · apply mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨hxX, ?_⟩))
      intro hxTriple
      simp only [mem_insert, mem_singleton] at hxTriple
      rcases hxTriple with hxu' | hxd₁ | hxd₂
      · exact hxu hxu'
      · exact hBad₁ (hxd₁ ▸ hxGrade)
      · exact hBad₂ (hxd₂ ▸ hxGrade)
  have hBound := card_le_card hPsub
  have huNotDiff : u ∉ X \ ({u,d₁,d₂} : Finset (Fin 67)) := by
    intro hh
    exact (mem_sdiff.mp hh).2 (mem_insert.mpr (Or.inl rfl))
  have hRhs : (insert u (X \ ({u,d₁,d₂} : Finset (Fin 67)))).card = 3 := by
    rw [card_insert_of_notMem huNotDiff,hDiffCard]
  omega

open Classical in
theorem rank_eleven_all_old_spoke_cut_pair_deficit_sum_le_three
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u s d₁ d₂ : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hPure : ∀ x ∈ bareRow G u ∩ H, PureAt G x ∧ bareDegree G x = 9)
    (hAllSix : ∀ x ∈ bareRow G u ∩ H, spokes G H x = 6)
    (hs : s ∈ bareRow G u ∩ H)
    (hd₁ : d₁ ∈ H \ bareRow G u) (hd₂ : d₂ ∈ H \ bareRow G u)
    (hNe : d₁ ≠ d₂) (hNotU₁ : d₁ ≠ u) (hNotU₂ : d₂ ≠ u)
    (hBare₁ : Bare G s d₁) (hBare₂ : Bare G s d₂) :
    (6 - spokes G H d₁) + (6 - spokes G H d₂) ≤ 3 := by
  obtain ⟨J,hJ,_,hStep,hWidth,hRet,_,_,_,_⟩ :=
    rank_eleven_all_old_t_terminal_support_shape c hH hAlpha hSp hGrade hu hu9 hu6
      hPure hAllSix hs
  have hProfile := rank_eleven_six_spoke_nine_six_step_profile c hH hAlpha hSp hGrade
    ((mem_inter.mp hs).2) ((hPure s hs).2) (hAllSix s hs) hJ hStep
  have hDef : (∑ x ∈ J ∩ H, (6 - spokes G H x)) ≤ 3 := hProfile.2.2.2.2.2
  have hd₁J : d₁ ∈ J ∩ H := by
    apply mem_inter.mpr
    refine ⟨hRet ?_,(mem_sdiff.mp hd₁).1⟩
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hBare₁⟩,(mem_sdiff.mp hd₁).1⟩
  have hd₂J : d₂ ∈ J ∩ H := by
    apply mem_inter.mpr
    refine ⟨hRet ?_,(mem_sdiff.mp hd₂).1⟩
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hBare₂⟩,(mem_sdiff.mp hd₂).1⟩
  have hPairSub : ({d₁,d₂} : Finset (Fin 67)) ⊆ J ∩ H := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hd₁J
    · exact hd₂J
  have hPairSum := sum_le_sum_of_subset_of_nonneg hPairSub
    (f := fun x => 6 - spokes G H x) (fun _ _ _ => Nat.zero_le _)
  have hPairRewrite : (∑ x ∈ ({d₁,d₂} : Finset (Fin 67)), (6 - spokes G H x)) =
      (6 - spokes G H d₁) + (6 - spokes G H d₂) := by simp [hNe]
  rw [hPairRewrite] at hPairSum
  omega

open Classical in
theorem rank_eleven_all_old_any_two_cut_vertices_have_grade_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u d₁ d₂ : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hPure : ∀ x ∈ bareRow G u ∩ H, PureAt G x ∧ bareDegree G x = 9)
    (hAllSix : ∀ x ∈ bareRow G u ∩ H, spokes G H x = 6)
    (hNe : d₁ ≠ d₂) :
    let A := bareRow G u
    let S := A ∩ H
    let W := (H \ A).erase u
    let R := W.filter (fun x => ∃ a ∈ A \ H, OrdinaryPrivateAt G A a x)
    let D := W \ R
    ∀ h₁ : d₁ ∈ D, ∀ h₂ : d₂ ∈ D,
      bareDegree G d₁ = 9 ∨ bareDegree G d₂ = 9 := by
  dsimp
  let A := bareRow G u
  let S := A ∩ H
  let W := (H \ A).erase u
  let R := W.filter (fun x => ∃ a ∈ A \ H, OrdinaryPrivateAt G A a x)
  let D := W \ R
  intro h₁ h₂
  have hCut := rank_eleven_all_old_nine_six_matched_coholder_cut
    c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix
  have hDeg (d : Fin 67) (hd : d ∈ D) : bareContacts G S d = 2 := by
    have hh := hCut.2.2.1 d hd
    simpa [A,S,W,R,D] using hh
  have hSCard : S.card = 3 := by
    have hRow := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
    change (bareRow G u ∩ H).card + spokes G H u = bareDegree G u at hRow
    rw [hu6,hu9] at hRow
    change (bareRow G u ∩ H).card = 3
    omega
  let N₁ := S.filter (Bare G d₁)
  let N₂ := S.filter (Bare G d₂)
  have hN₁ : N₁.card = 2 := by
    have h := hDeg d₁ h₁
    simpa [N₁,bareContacts] using h
  have hN₂ : N₂.card = 2 := by
    have h := hDeg d₂ h₂
    simpa [N₂,bareContacts] using h
  have hCommon : ∃ s, s ∈ N₁ ∧ s ∈ N₂ := by
    by_contra hn
    have hDis : Disjoint N₁ N₂ := Finset.disjoint_left.mpr (by
      intro x hx₁ hx₂
      exact hn ⟨x,hx₁,hx₂⟩)
    have hSub : N₁ ∪ N₂ ⊆ S := by
      intro x hx
      rcases mem_union.mp hx with h | h
      · exact (mem_filter.mp h).1
      · exact (mem_filter.mp h).1
    have hCard := card_le_card hSub
    rw [card_union_of_disjoint hDis,hN₁,hN₂] at hCard
    omega
  obtain ⟨s,hs₁,hs₂⟩ := hCommon
  have hs : s ∈ S := (mem_filter.mp hs₁).1
  have hBare₁ : Bare G s d₁ := by
    rcases (mem_filter.mp hs₁).2 with ⟨hAdj,hNo⟩
    refine ⟨hAdj.symm,?_⟩
    intro hCommon
    apply hNo
    obtain ⟨w,hws,hwd⟩ := hCommon
    exact ⟨w,hwd,hws⟩
  have hBare₂ : Bare G s d₂ := by
    rcases (mem_filter.mp hs₂).2 with ⟨hAdj,hNo⟩
    refine ⟨hAdj.symm,?_⟩
    intro hCommon
    apply hNo
    obtain ⟨w,hws,hwd⟩ := hCommon
    exact ⟨w,hwd,hws⟩
  have h1W : d₁ ∈ W := (mem_sdiff.mp h₁).1
  have h2W : d₂ ∈ W := (mem_sdiff.mp h₂).1
  have h1HA : d₁ ∈ H \ A := (mem_erase.mp h1W).2
  have h2HA : d₂ ∈ H \ A := (mem_erase.mp h2W).2
  have hNotU₁ : d₁ ≠ u := (mem_erase.mp h1W).1
  have hNotU₂ : d₂ ≠ u := (mem_erase.mp h2W).1
  exact rank_eleven_all_old_spoke_cut_pair_has_grade_nine c hH hAlpha hSp hGrade
    hu hu9 hu6 hPure hAllSix (by simpa [S] using hs) h1HA h2HA
    hNe hNotU₁ hNotU₂ hBare₁ hBare₂

open Classical in
theorem rank_eleven_all_old_two_cut_vertices_share_spoke
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u d₁ d₂ : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hPure : ∀ x ∈ bareRow G u ∩ H, PureAt G x ∧ bareDegree G x = 9)
    (hAllSix : ∀ x ∈ bareRow G u ∩ H, spokes G H x = 6)
    (hNe : d₁ ≠ d₂) :
    let A := bareRow G u
    let S := A ∩ H
    let W := (H \ A).erase u
    let R := W.filter (fun x => ∃ a ∈ A \ H, OrdinaryPrivateAt G A a x)
    let D := W \ R
    ∀ h₁ : d₁ ∈ D, ∀ h₂ : d₂ ∈ D, ∃ s ∈ S, Bare G s d₁ ∧ Bare G s d₂ := by
  dsimp
  let A := bareRow G u
  let S := A ∩ H
  let W := (H \ A).erase u
  let R := W.filter (fun x => ∃ a ∈ A \ H, OrdinaryPrivateAt G A a x)
  let D := W \ R
  intro h₁ h₂
  have hCut := rank_eleven_all_old_nine_six_matched_coholder_cut
    c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix
  have hDeg (d : Fin 67) (hd : d ∈ D) : bareContacts G S d = 2 := by
    have hh := hCut.2.2.1 d hd
    simpa [A,S,W,R,D] using hh
  have hSCard : S.card = 3 := by
    have hRow := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
    change (bareRow G u ∩ H).card + spokes G H u = bareDegree G u at hRow
    rw [hu6,hu9] at hRow
    change (bareRow G u ∩ H).card = 3
    omega
  let N₁ := S.filter (Bare G d₁)
  let N₂ := S.filter (Bare G d₂)
  have hN₁ : N₁.card = 2 := by
    have h := hDeg d₁ h₁
    simpa [N₁,bareContacts] using h
  have hN₂ : N₂.card = 2 := by
    have h := hDeg d₂ h₂
    simpa [N₂,bareContacts] using h
  have hCommon : ∃ s, s ∈ N₁ ∧ s ∈ N₂ := by
    by_contra hn
    have hDis : Disjoint N₁ N₂ := Finset.disjoint_left.mpr (by
      intro x hx₁ hx₂
      exact hn ⟨x,hx₁,hx₂⟩)
    have hSub : N₁ ∪ N₂ ⊆ S := by
      intro x hx
      rcases mem_union.mp hx with h | h
      · exact (mem_filter.mp h).1
      · exact (mem_filter.mp h).1
    have hCard := card_le_card hSub
    rw [card_union_of_disjoint hDis,hN₁,hN₂] at hCard
    omega
  obtain ⟨s,hs₁,hs₂⟩ := hCommon
  have hBare₁ : Bare G s d₁ := by
    rcases (mem_filter.mp hs₁).2 with ⟨hAdj,hNo⟩
    refine ⟨hAdj.symm,?_⟩
    intro hCommon
    apply hNo
    obtain ⟨w,hws,hwd⟩ := hCommon
    exact ⟨w,hwd,hws⟩
  have hBare₂ : Bare G s d₂ := by
    rcases (mem_filter.mp hs₂).2 with ⟨hAdj,hNo⟩
    refine ⟨hAdj.symm,?_⟩
    intro hCommon
    apply hNo
    obtain ⟨w,hws,hwd⟩ := hCommon
    exact ⟨w,hwd,hws⟩
  exact ⟨s,(mem_filter.mp hs₁).1,hBare₁,hBare₂⟩

open Classical in
theorem rank_eleven_all_old_distinct_cut_vertices_not_bare_adjacent
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u d₁ d₂ : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hPure : ∀ x ∈ bareRow G u ∩ H, PureAt G x ∧ bareDegree G x = 9)
    (hAllSix : ∀ x ∈ bareRow G u ∩ H, spokes G H x = 6)
    (hNe : d₁ ≠ d₂)
    (hd₁ : d₁ ∈ ((H \ bareRow G u).erase u) \ ((H \ bareRow G u).erase u).filter
      (fun x => ∃ a ∈ bareRow G u \ H, OrdinaryPrivateAt G (bareRow G u) a x))
    (hd₂ : d₂ ∈ ((H \ bareRow G u).erase u) \ ((H \ bareRow G u).erase u).filter
      (fun x => ∃ a ∈ bareRow G u \ H, OrdinaryPrivateAt G (bareRow G u) a x)) :
    ¬ Bare G d₁ d₂ := by
  obtain ⟨s,hsS,hs₁,hs₂⟩ := rank_eleven_all_old_two_cut_vertices_share_spoke
    c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix hNe hd₁ hd₂
  intro hBare₁₂
  have hCommon : ∃ w, G.Adj w s ∧ G.Adj w d₁ :=
    ⟨d₂,hs₂.1.symm,hBare₁₂.1.symm⟩
  exact hs₁.2 hCommon

open Classical in
theorem rank_eleven_all_old_grade_nine_cut_vertex_contacts_holder
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hPure : ∀ x ∈ bareRow G u ∩ H, PureAt G x ∧ bareDegree G x = 9)
    (hAllSix : ∀ x ∈ bareRow G u ∩ H, spokes G H x = 6)
    (hd : d ∈ ((H \ bareRow G u).erase u) \ ((H \ bareRow G u).erase u).filter
      (fun x => ∃ a ∈ bareRow G u \ H, OrdinaryPrivateAt G (bareRow G u) a x))
    (hd9 : bareDegree G d = 9) : 0 < bareContacts G
      (((H \ bareRow G u).erase u).filter
        (fun x => ∃ a ∈ bareRow G u \ H, OrdinaryPrivateAt G (bareRow G u) a x)) d := by
  let A := bareRow G u
  let S := A ∩ H
  let W := (H \ A).erase u
  let R := W.filter (fun x => ∃ a ∈ A \ H, OrdinaryPrivateAt G A a x)
  let D := W \ R
  by_contra hNoPositive
  have hdD : d ∈ D := by simpa [A,S,W,R,D] using hd
  have hdW : d ∈ W := (mem_sdiff.mp hdD).1
  have hdNotU : d ≠ u := (mem_erase.mp hdW).1
  have hdHA : d ∈ H \ A := (mem_erase.mp hdW).2
  have hRzero : bareContacts G R d = 0 := Nat.eq_zero_of_not_pos hNoPositive
  have hCut := rank_eleven_all_old_nine_six_matched_coholder_cut
    c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix
  have hSContacts : bareContacts G S d = 2 := by
    simpa [A,S,W,R,D] using hCut.2.2.1 d hdD
  have hNoR : ∀ x ∈ R, ¬ Bare G d x := by
    intro x hx hxBare
    have hPos : 0 < bareContacts G R d := by
      unfold bareContacts
      apply card_pos.mpr
      exact ⟨x,mem_filter.mpr ⟨hx,hxBare⟩⟩
    omega
  have hNoD : ∀ x ∈ D, ¬ Bare G d x := by
    intro x hx hxBare
    by_cases hxd : x = d
    · subst x
      exact hxBare.1.ne rfl
    · have hdx : d ≠ x := fun he => hxd he.symm
      obtain ⟨s,hs,hds,hxs⟩ := rank_eleven_all_old_two_cut_vertices_share_spoke
        (d₁ := d) (d₂ := x) c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix hdx hdD hx
      rcases hxBare with ⟨_,hNo⟩
      exact hNo ⟨s,hds.1,hxs.1⟩
  have huNotBare : ¬ Bare G d u := by
    intro hdu
    have hud : Bare G u d := by
      rcases hdu with ⟨hadj,hNo⟩
      refine ⟨hadj.symm,?_⟩
      intro hCommon
      apply hNo
      obtain ⟨w,hwu,hwd⟩ := hCommon
      exact ⟨w,hwd,hwu⟩
    exact (mem_sdiff.mp hdHA).2 (mem_filter.mpr ⟨mem_univ _,hud⟩)
  have hNsub : (H.filter (Bare G d)) ⊆ S.filter (Bare G d) := by
    intro x hx
    obtain ⟨hxH,hxBare⟩ := mem_filter.mp hx
    by_cases hxA : x ∈ A
    · exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxA,hxH⟩,hxBare⟩
    · have hxHA : x ∈ H \ A := mem_sdiff.mpr ⟨hxH,hxA⟩
      by_cases hxu : x = u
      · subst x
        exact False.elim (huNotBare hxBare)
      · have hxW : x ∈ W := mem_erase.mpr ⟨hxu,hxHA⟩
        by_cases hxR : x ∈ R
        · exact False.elim (hNoR x hxR hxBare)
        · have hxD : x ∈ D := mem_sdiff.mpr ⟨hxW,hxR⟩
          exact False.elim (hNoD x hxD hxBare)
  have hContactUpper : bareContacts G H d ≤ bareContacts G S d := by
    unfold bareContacts
    exact card_le_card hNsub
  have hContacts : 3 ≤ bareContacts G H d := by
    have hRow := (ManyHigh.bare_row_cut (G := G) (H := H) d).1
    change (bareRow G d ∩ H).card + spokes G H d = bareDegree G d at hRow
    have hRowContacts := (ManyHigh.bare_row_cut (G := G) (H := H) d).2
    change (bareRow G d ∩ H).card = bareContacts G H d at hRowContacts
    rw [hRowContacts] at hRow
    have hdSp := hSp d ((mem_sdiff.mp hdHA).1)
    rw [hd9] at hRow
    omega
  have hNcontacts : bareContacts G S d = 2 := hSContacts
  omega

open Classical in
theorem rank_eleven_all_old_grade_nine_cut_holder_spoke_identity
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hPure : ∀ x ∈ bareRow G u ∩ H, PureAt G x ∧ bareDegree G x = 9)
    (hAllSix : ∀ x ∈ bareRow G u ∩ H, spokes G H x = 6)
    (hd : d ∈ ((H \ bareRow G u).erase u) \ ((H \ bareRow G u).erase u).filter
      (fun x => ∃ a ∈ bareRow G u \ H, OrdinaryPrivateAt G (bareRow G u) a x))
    (hd9 : bareDegree G d = 9) :
    let A := bareRow G u
    let S := A ∩ H
    let W := (H \ A).erase u
    let R := W.filter (fun x => ∃ a ∈ A \ H, OrdinaryPrivateAt G A a x)
    let D := W \ R
    bareContacts G R d + spokes G H d = 7 := by
  let A := bareRow G u
  let S := A ∩ H
  let W := (H \ A).erase u
  let R := W.filter (fun x => ∃ a ∈ A \ H, OrdinaryPrivateAt G A a x)
  let D := W \ R
  have hdD : d ∈ D := by simpa [A,S,W,R,D] using hd
  have hdW : d ∈ W := (mem_sdiff.mp hdD).1
  have hdHA : d ∈ H \ A := (mem_erase.mp hdW).2
  have hCut := rank_eleven_all_old_nine_six_matched_coholder_cut
    c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix
  have hSContacts : bareContacts G S d = 2 := by
    simpa [A,S,W,R,D] using hCut.2.2.1 d hdD
  have hNoD : ∀ x ∈ D, ¬ Bare G d x := by
    intro x hx hxBare
    by_cases hxd : x = d
    · subst x
      exact hxBare.1.ne rfl
    · have hdx : d ≠ x := fun he => hxd he.symm
      obtain ⟨s,hs,hds,hxs⟩ := rank_eleven_all_old_two_cut_vertices_share_spoke
        (d₁ := d) (d₂ := x) c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix hdx hdD hx
      rcases hxBare with ⟨_,hNo⟩
      exact hNo ⟨s,hds.1,hxs.1⟩
  have huNotBare : ¬ Bare G d u := by
    intro hdu
    have hud : Bare G u d := by
      rcases hdu with ⟨hadj,hNo⟩
      refine ⟨hadj.symm,?_⟩
      intro hCommon
      apply hNo
      obtain ⟨w,hwu,hwd⟩ := hCommon
      exact ⟨w,hwd,hwu⟩
    exact (mem_sdiff.mp hdHA).2 (mem_filter.mpr ⟨mem_univ _,hud⟩)
  have hContactSet : H.filter (Bare G d) =
      (S.filter (Bare G d)) ∪ (R.filter (Bare G d)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxH,hxBare⟩ := mem_filter.mp hx
      by_cases hxA : x ∈ A
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_inter.mpr ⟨hxA,hxH⟩,hxBare⟩))
      · have hxHA : x ∈ H \ A := mem_sdiff.mpr ⟨hxH,hxA⟩
        by_cases hxu : x = u
        · subst x
          exact False.elim (huNotBare hxBare)
        · have hxW : x ∈ W := mem_erase.mpr ⟨hxu,hxHA⟩
          by_cases hxR : x ∈ R
          · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hxR,hxBare⟩))
          · have hxD : x ∈ D := mem_sdiff.mpr ⟨hxW,hxR⟩
            exact False.elim (hNoD x hxD hxBare)
    · intro hx
      rcases mem_union.mp hx with hs | hr
      · obtain ⟨hxS,hxBare⟩ := mem_filter.mp hs
        exact mem_filter.mpr ⟨(mem_inter.mp hxS).2,hxBare⟩
      · obtain ⟨hxR,hxBare⟩ := mem_filter.mp hr
        have hxW : x ∈ W := (mem_filter.mp hxR).1
        exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_erase.mp hxW).2).1,hxBare⟩
  have hDis : Disjoint (S.filter (Bare G d)) (R.filter (Bare G d)) := by
    apply Finset.disjoint_left.mpr
    intro x hxS hxR
    have hxA : x ∈ A := (mem_inter.mp (mem_filter.mp hxS).1).1
    have hxRbase : x ∈ R := (mem_filter.mp hxR).1
    have hxW : x ∈ W := (mem_filter.mp hxRbase).1
    have hxNotA : x ∉ A := (mem_sdiff.mp (mem_erase.mp hxW).2).2
    exact hxNotA hxA
  have hContactEq : bareContacts G H d = bareContacts G S d + bareContacts G R d := by
    unfold bareContacts
    rw [hContactSet,card_union_of_disjoint hDis]
  have hRow := (ManyHigh.bare_row_cut (G := G) (H := H) d).1
  change (bareRow G d ∩ H).card + spokes G H d = bareDegree G d at hRow
  have hRowContacts := (ManyHigh.bare_row_cut (G := G) (H := H) d).2
  change (bareRow G d ∩ H).card = bareContacts G H d at hRowContacts
  have hRowEq : bareContacts G H d + spokes G H d = 9 := by
    calc
      bareContacts G H d + spokes G H d =
          (bareRow G d ∩ H).card + spokes G H d := by rw [hRowContacts]
      _ = bareDegree G d := hRow
      _ = 9 := hd9
  rw [hContactEq,hSContacts] at hRowEq
  change 2 + bareContacts G R d + spokes G H d = 9 at hRowEq
  change bareContacts G R d + spokes G H d = 7
  omega

open Classical in
theorem rank_eleven_all_old_grade_nine_six_cut_vertex_probe
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hPure : ∀ x ∈ bareRow G u ∩ H, PureAt G x ∧ bareDegree G x = 9)
    (hAllSix : ∀ x ∈ bareRow G u ∩ H, spokes G H x = 6)
    (hd : d ∈ ((H \ bareRow G u).erase u) \ ((H \ bareRow G u).erase u).filter
      (fun x => ∃ a ∈ bareRow G u \ H, OrdinaryPrivateAt G (bareRow G u) a x))
    (hd9 : bareDegree G d = 9) (hd6 : spokes G H d = 6) :
    let A := bareRow G u
    let S := A ∩ H
    let W := (H \ A).erase u
    let R := W.filter (fun x => ∃ a ∈ A \ H, OrdinaryPrivateAt G A a x)
    let D := W \ R
    ∃ r ∈ R, ∃ J : Finset (Fin 67), Bare G d r ∧ G.IsIndepSet J ∧ OrdinaryLocal G J ∧
      OrdinaryEnlargementStep G (bareRow G d) J ∧ (J ∩ H).card = 5 ∧
      bareRow G d ∩ H ⊆ J ∧ r ∈ J ∧ 3 ≤ spokes G H r ∧
      J \ H ⊆ bareRow G d \ H ∧ (J \ H).card = 5 ∧
      (∃ x ∈ J ∩ H, x ∉ bareRow G d ∩ H ∧ bareDegree G x = 9) ∧
      4 ≤ ((J ∩ H).filter (fun x => bareDegree G x = 9)).card ∧
      (∑ x ∈ J ∩ H, (6 - spokes G H x)) ≤ 3 := by
  let A := bareRow G u
  let S := A ∩ H
  let W := (H \ A).erase u
  let R := W.filter (fun x => ∃ a ∈ A \ H, OrdinaryPrivateAt G A a x)
  let D := W \ R
  have hdD : d ∈ D := by simpa [A,S,W,R,D] using hd
  have hdH : d ∈ H := (mem_sdiff.mp (mem_erase.mp (mem_sdiff.mp hdD).1).2).1
  have hIdentity := rank_eleven_all_old_grade_nine_cut_holder_spoke_identity
    c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix hd hd9
  have hRContact : bareContacts G R d = 1 := by
    change bareContacts G R d + spokes G H d = 7 at hIdentity
    rw [hd6] at hIdentity
    omega
  have hFilterCard : (R.filter (Bare G d)).card = 1 := by
    simpa [bareContacts] using hRContact
  obtain ⟨r,hrEq⟩ := card_eq_one.mp hFilterCard
  have hrFilt : r ∈ R.filter (Bare G d) := by rw [hrEq]; simp
  have hrR : r ∈ R := (mem_filter.mp hrFilt).1
  have hrBare : Bare G d r := (mem_filter.mp hrFilt).2
  obtain ⟨J,hJ,hLocal,hStep,hWidth,hRet,hLow,hP4,hDef⟩ :=
    rank_eleven_six_spoke_nine_six_ten_successor c hH hAlpha hSp hGrade hdH hd9 hd6
  have hrH : r ∈ H := (mem_sdiff.mp (mem_erase.mp (mem_filter.mp hrR).1).2).1
  have hrJ : r ∈ J := hRet (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hrBare⟩,hrH⟩)
  have hrJH : r ∈ J ∩ H := mem_inter.mpr ⟨hrJ,hrH⟩
  have hrDef : 6 - spokes G H r ≤ 3 := by
    have h := single_le_sum (s := J ∩ H) (f := fun x => 6 - spokes G H x)
      (fun _ _ => Nat.zero_le _) hrJH
    omega
  have hBcard : (bareRow G d ∩ H).card = 3 := by
    have h := (ManyHigh.bare_row_cut (G := G) (H := H) d).1
    change (bareRow G d ∩ H).card + spokes G H d = bareDegree G d at h
    rw [hd6,hd9] at h
    omega
  let Ld := bareRow G d \ H
  have hLdCard : Ld.card = 6 := by
    have h := card_sdiff_add_card_inter (bareRow G d) H
    change Ld.card + (bareRow G d ∩ H).card = (bareRow G d).card at h
    rw [TwelveHighUpper.bare_row_card,hd9,hBcard] at h
    omega
  have hJcard : J.card = 10 := by
    rw [hStep.size,TwelveHighUpper.bare_row_card,hd9]
  have hJLowCard : (J \ H).card = 5 := by
    have h := card_sdiff_add_card_inter J H
    change (J \ H).card + (J ∩ H).card = J.card at h
    rw [hWidth,hJcard] at h
    omega
  have hLoss : (bareRow G d \ J).card ≤ 1 := hStep.lost
  have hLossLowSub : Ld \ J ⊆ bareRow G d \ J := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hx).1).1,(mem_sdiff.mp hx).2⟩
  have hLossLow : (Ld \ J).card ≤ 1 := (card_le_card hLossLowSub).trans hLoss
  have hLdPart := card_inter_add_card_sdiff Ld J
  change (Ld ∩ J).card + (Ld \ J).card = Ld.card at hLdPart
  have hLdSub : Ld ∩ J ⊆ J \ H := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_inter.mp hx).2,(mem_sdiff.mp (mem_inter.mp hx).1).2⟩
  have hInterUpper : (Ld ∩ J).card ≤ 5 := by
    have h := card_le_card hLdSub
    rw [hJLowCard] at h
    exact h
  have hLdInter : (Ld ∩ J).card = 5 := by omega
  have hLdEq : Ld ∩ J = J \ H := by
    apply eq_of_subset_of_card_le hLdSub
    rw [hJLowCard,hLdInter]
  let P := (J ∩ H).filter (fun x => bareDegree G x = 9)
  have hP4' : 4 ≤ P.card := by simpa [P] using hP4
  have hOutside : ∃ x ∈ P, x ∉ bareRow G d ∩ H := by
    by_contra hn
    have hSub : P ⊆ bareRow G d ∩ H := by
      intro x hx
      by_contra hxB
      exact hn ⟨x,hx,hxB⟩
    have hCard := card_le_card hSub
    rw [hBcard] at hCard
    omega
  obtain ⟨x,hxP,hxNotB⟩ := hOutside
  have hxGrade : bareDegree G x = 9 := (mem_filter.mp hxP).2
  have hxJH : x ∈ J ∩ H := (mem_filter.mp hxP).1
  exact ⟨r,hrR,J,hrBare,hJ,hLocal,hStep,hWidth,hRet,hrJ,by omega,
    (hLdEq.symm.subset.trans inter_subset_left),hJLowCard,
    ⟨x,hxJH,hxNotB,hxGrade⟩,hP4,hDef⟩

open Classical in
theorem rank_eleven_all_old_cut_vertex_avoids_center_lows
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hPure : ∀ x ∈ bareRow G u ∩ H, PureAt G x ∧ bareDegree G x = 9)
    (hAllSix : ∀ x ∈ bareRow G u ∩ H, spokes G H x = 6)
    (hd : d ∈ ((H \ bareRow G u).erase u) \ ((H \ bareRow G u).erase u).filter
      (fun x => ∃ a ∈ bareRow G u \ H, OrdinaryPrivateAt G (bareRow G u) a x)) :
    ∀ a ∈ bareRow G u \ H, ¬ G.Adj d a := by
  let A := bareRow G u
  let S := A ∩ H
  let W := (H \ A).erase u
  let R := W.filter (fun x => ∃ a ∈ A \ H, OrdinaryPrivateAt G A a x)
  let D := W \ R
  have hdD : d ∈ D := by simpa [A,S,W,R,D] using hd
  have hdW : d ∈ W := (mem_sdiff.mp hdD).1
  have hdNotU : d ≠ u := (mem_erase.mp hdW).1
  have hdHA : d ∈ H \ A := (mem_erase.mp hdW).2
  have hProfile := rank_eleven_six_spoke_all_old_nine_six_exact_private_profile
    c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix
  have hE0 := hProfile.2.1
  change (∑ x ∈ (univ \ A).erase u, (ordinaryContacts G A x - 2)) = 0 at hE0
  have hdO : d ∈ (univ \ A).erase u := by
    refine mem_erase.mpr ⟨hdNotU,mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hdHA).2⟩⟩
  have hOneTerm := single_le_sum (s := (univ \ A).erase u)
    (f := fun x => ordinaryContacts G A x - 2) (fun _ _ => Nat.zero_le _) hdO
  have hOrdBound : ordinaryContacts G A d ≤ 2 := by omega
  have hCut := rank_eleven_all_old_nine_six_matched_coholder_cut
    c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix
  have hSContacts : bareContacts G S d = 2 := by
    simpa [A,S,W,R,D] using hCut.2.2.1 d hdD
  let P := S.filter (Bare G d)
  have hPcard : P.card = 2 := by simpa [P,bareContacts] using hSContacts
  let N := A.filter (G.Adj d)
  have hPsub : P ⊆ N := by
    intro x hx
    obtain ⟨hxS,hBare⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_inter.mp hxS).1,hBare.1⟩
  intro a ha hAdj
  have haA : a ∈ A := (mem_sdiff.mp ha).1
  have haNotH : a ∉ H := (mem_sdiff.mp ha).2
  have haNotP : a ∉ P := by
    intro haP
    exact haNotH ((mem_inter.mp (mem_filter.mp haP).1).2)
  have hInsertSub : insert a P ⊆ N := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hxP
    · exact mem_filter.mpr ⟨haA,hAdj⟩
    · exact hPsub hxP
  have hInsertCard : (insert a P).card = 3 := by
    rw [card_insert_of_notMem haNotP,hPcard]
  have hCard := card_le_card hInsertSub
  change (insert a P).card ≤ ordinaryContacts G A d at hCard
  rw [hInsertCard] at hCard
  omega

open Classical in
theorem rank_eleven_all_old_grade_nine_six_probe_dominates_center_lows
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hPure : ∀ x ∈ bareRow G u ∩ H, PureAt G x ∧ bareDegree G x = 9)
    (hAllSix : ∀ x ∈ bareRow G u ∩ H, spokes G H x = 6)
    (hd : d ∈ ((H \ bareRow G u).erase u) \ ((H \ bareRow G u).erase u).filter
      (fun x => ∃ a ∈ bareRow G u \ H, OrdinaryPrivateAt G (bareRow G u) a x))
    (hd9 : bareDegree G d = 9) (hd6 : spokes G H d = 6) :
    let A := bareRow G u
    let L := A \ H
    let S := A ∩ H
    let W := (H \ A).erase u
    let R := W.filter (fun x => ∃ a ∈ L, OrdinaryPrivateAt G A a x)
    let D := W \ R
    ∃ (J : Finset (Fin 67)) (r : Fin 67),
      r ∈ R ∧ Bare G d r ∧ G.IsIndepSet J ∧ OrdinaryLocal G J ∧
      (J ∩ H).card = 5 ∧ bareRow G d ∩ H ⊆ J ∧ r ∈ J ∧
      (J \ H).card = 5 ∧ J \ H ⊆ bareRow G d \ H ∧
      ∀ a ∈ L,
        (∃ x ∈ J ∩ R, ∃ b ∈ L, OrdinaryPrivateAt G A b x ∧ a = b) ∨
        (∃ z ∈ J \ H, G.Adj a z) := by
  dsimp
  let A := bareRow G u
  let L := A \ H
  let S := A ∩ H
  let W := (H \ A).erase u
  let R := W.filter (fun x => ∃ a ∈ L, OrdinaryPrivateAt G A a x)
  let D := W \ R
  obtain ⟨r,hrR,J,hrBare,hJ,hLocal,hStep,hWidth,hRet,hrJ,_,hLowSub,hJLowCard,_,_,_⟩ :=
    rank_eleven_all_old_grade_nine_six_cut_vertex_probe c hH hAlpha hSp hGrade
      hu hu9 hu6 hPure hAllSix hd hd9 hd6
  have hNoLowD : ∀ x ∈ D, ∀ a ∈ L, ¬ G.Adj x a := by
    intro x hx a ha hAdj
    have h := rank_eleven_all_old_cut_vertex_avoids_center_lows c hH hAlpha
      hSp hGrade hu hu9 hu6 hPure hAllSix hx
    exact h a ha hAdj
  have hAind : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have huNotJ : u ∉ J := by
    intro huJ
    have hCut := rank_eleven_all_old_nine_six_matched_coholder_cut
      c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix
    have hSContact : bareContacts G S d = 2 := by
      simpa [A,S,W,R,D] using hCut.2.2.1 d (by simpa [A,S,W,R,D] using hd)
    have hPos : 0 < (S.filter (Bare G d)).card := by
      have : (S.filter (Bare G d)).card = 2 := by simpa [bareContacts] using hSContact
      omega
    obtain ⟨s,hsBare⟩ := card_pos.mp hPos
    have hsS : s ∈ S := (mem_filter.mp hsBare).1
    have hsBareD : Bare G d s := (mem_filter.mp hsBare).2
    have hsJ : s ∈ J := hRet (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hsBareD⟩,
      (mem_inter.mp hsS).2⟩)
    have hus : Bare G u s := (mem_filter.mp (mem_inter.mp hsS).1).2
    have hNe : u ≠ s := by intro he; subst s; exact hus.1.ne rfl
    exact hJ huJ hsJ hNe hus.1
  have hNotJ (a : Fin 67) (ha : a ∈ L) : a ∉ J := by
    intro haJ
    have haH : a ∉ H := (mem_sdiff.mp ha).2
    have haLowJ : a ∈ J \ H := mem_sdiff.mpr ⟨haJ,haH⟩
    have haRowD : a ∈ bareRow G d \ H := hLowSub haLowJ
    have hBare : Bare G d a := (mem_filter.mp (mem_sdiff.mp haRowD).1).2
    exact hNoLowD d (by simpa [A,L,S,W,R,D] using hd) a ha hBare.1
  have hDom : ∀ a ∈ L,
      (∃ x ∈ J ∩ R, ∃ b ∈ L, OrdinaryPrivateAt G A b x ∧ a = b) ∨
      (∃ z ∈ J \ H, G.Adj a z) := by
    intro a ha
    obtain ⟨x,hxJ,hAdj⟩ := hLocal.1 a (hNotJ a ha)
    by_cases hxH : x ∈ H
    · have hxJH : x ∈ J ∩ H := mem_inter.mpr ⟨hxJ,hxH⟩
      by_cases hxA : x ∈ A
      · have hxS : x ∈ S := mem_inter.mpr ⟨hxA,hxH⟩
        exfalso
        have haA : a ∈ A := (mem_sdiff.mp ha).1
        have hne : a ≠ x := by intro hh; subst x; exact (mem_sdiff.mp ha).2 hxH
        exact hAind haA hxA hne hAdj
      · by_cases hxu : x = u
        · subst x
          exact False.elim (huNotJ hxJ)
        · have hxHA : x ∈ H \ A := mem_sdiff.mpr ⟨hxH,hxA⟩
          have hxW : x ∈ W := mem_erase.mpr ⟨hxu,hxHA⟩
          by_cases hxR : x ∈ R
          · have hxRShape : ∃ b ∈ L, OrdinaryPrivateAt G A b x := (mem_filter.mp hxR).2
            obtain ⟨b,hb,hPriv⟩ := hxRShape
            by_cases hba : b = a
            · exact Or.inl ⟨x,mem_inter.mpr ⟨hxJ,hxR⟩,b,hb,hPriv,hba.symm⟩
            · have hNoAdj : ¬ G.Adj x a := hPriv.2.2 a (mem_sdiff.mp ha).1 (fun hab => hba hab.symm)
              exact False.elim (hNoAdj hAdj.symm)
          · have hxD : x ∈ D := mem_sdiff.mpr ⟨hxW,hxR⟩
            exact False.elim (hNoLowD x hxD a ha hAdj.symm)
    · exact Or.inr ⟨x,mem_sdiff.mpr ⟨hxJ,hxH⟩,hAdj⟩
  exact ⟨J,r,hrR,hrBare,hJ,hLocal,hWidth,hRet,hrJ,hJLowCard,hLowSub,hDom⟩

open Classical in
theorem rank_eleven_all_old_grade_nine_six_probe_covers_three_lows_outside_selected_holders
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hPure : ∀ x ∈ bareRow G u ∩ H, PureAt G x ∧ bareDegree G x = 9)
    (hAllSix : ∀ x ∈ bareRow G u ∩ H, spokes G H x = 6)
    (hd : d ∈ ((H \ bareRow G u).erase u) \ ((H \ bareRow G u).erase u).filter
      (fun x => ∃ a ∈ bareRow G u \ H, OrdinaryPrivateAt G (bareRow G u) a x))
    (hd9 : bareDegree G d = 9) (hd6 : spokes G H d = 6) :
    ∃ (J : Finset (Fin 67)) (r : Fin 67),
      G.IsIndepSet J ∧ OrdinaryLocal G J ∧
      let A := bareRow G u
      let L := A \ H
      let R := ((H \ A).erase u).filter (fun x => ∃ a ∈ L, OrdinaryPrivateAt G A a x)
      let T := L.filter (fun a => ∃ x ∈ J ∩ R, OrdinaryPrivateAt G A a x)
      T.card ≤ 3 ∧
      3 ≤ (L \ T).card ∧
      J \ H ⊆ bareRow G d \ H ∧
      ∀ a ∈ L \ T, ∃ z ∈ J \ H, G.Adj a z := by
  let A := bareRow G u
  let L := A \ H
  let R := ((H \ A).erase u).filter (fun x => ∃ a ∈ L, OrdinaryPrivateAt G A a x)
  obtain ⟨J,r,hrR,hrBare,hJ,hLocal,hWidth,hRet,hrJ,hJLowCard,hLowSub,hDom⟩ :=
    rank_eleven_all_old_grade_nine_six_probe_dominates_center_lows
      c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix hd hd9 hd6
  let T := L.filter (fun a => ∃ x ∈ J ∩ R, OrdinaryPrivateAt G A a x)
  have hProbeH : r ∈ H := by
    have hrW : r ∈ (H \ A).erase u := (mem_filter.mp hrR).1
    exact (mem_sdiff.mp (mem_erase.mp hrW).2).1
  have hBcard : (bareRow G d ∩ H).card = 3 := by
    have h := (ManyHigh.bare_row_cut (G := G) (H := H) d).1
    change (bareRow G d ∩ H).card + spokes G H d = bareDegree G d at h
    rw [hd6,hd9] at h
    omega
  have hRcontacts : bareContacts G R d = 1 := by
    have h := rank_eleven_all_old_grade_nine_cut_holder_spoke_identity
      c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix hd hd9
    change bareContacts G R d + spokes G H d = 7 at h
    rw [hd6] at h
    omega
  have hRfilterCard : (R.filter (Bare G d)).card = 1 := by
    simpa [bareContacts] using hRcontacts
  have hrFilt : r ∈ R.filter (Bare G d) := mem_filter.mpr ⟨hrR,hrBare⟩
  have hJrow : bareRow G d ∩ H ⊆ J := hRet
  have hExtraCard : ((J ∩ H) \ (bareRow G d ∩ H)).card = 2 := by
    have hSub : bareRow G d ∩ H ⊆ J ∩ H := by
      intro x hx
      exact mem_inter.mpr ⟨hJrow hx,(mem_inter.mp hx).2⟩
    have hSplit := card_sdiff_add_card_eq_card hSub
    rw [hWidth,hBcard] at hSplit
    omega
  have hrB : r ∈ bareRow G d ∩ H := by
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hrBare⟩,hProbeH⟩
  have hrNotExtra : r ∉ (J ∩ H) \ (bareRow G d ∩ H) := by
    intro hh
    exact (mem_sdiff.mp hh).2 hrB
  have hJRSsub : J ∩ R ⊆ insert r ((J ∩ H) \ (bareRow G d ∩ H)) := by
    intro x hx
    have hxJ : x ∈ J := (mem_inter.mp hx).1
    have hxR : x ∈ R := (mem_inter.mp hx).2
    have hxW : x ∈ (H \ A).erase u := (mem_filter.mp hxR).1
    have hxH : x ∈ H := (mem_sdiff.mp (mem_erase.mp hxW).2).1
    by_cases hxB : x ∈ bareRow G d ∩ H
    · have hxFilt : x ∈ R.filter (Bare G d) := by
        exact mem_filter.mpr ⟨hxR,(mem_filter.mp (mem_inter.mp hxB).1).2⟩
      obtain ⟨y,hy⟩ := card_eq_one.mp hRfilterCard
      have hyR : y = r := by
        have : r ∈ ({y} : Finset (Fin 67)) := by simpa [hy] using hrFilt
        have hEq : r = y := by
          change r ∈ ({y} : Finset (Fin 67)) at this
          exact mem_singleton.mp this
        exact hEq.symm
      have hxy : x = y := by
        have : x ∈ ({y} : Finset (Fin 67)) := by simpa [hy] using hxFilt
        simpa using this
      rw [hxy,hyR]
      exact mem_insert.mpr (Or.inl rfl)
    · exact mem_insert.mpr (Or.inr (mem_sdiff.mpr
        ⟨mem_inter.mpr ⟨hxJ,hxH⟩,hxB⟩))
  have hJRcard : (J ∩ R).card ≤ 3 := by
    have hsub := card_le_card hJRSsub
    rw [card_insert_of_notMem hrNotExtra,hExtraCard] at hsub
    omega
  have hTcard : T.card ≤ 3 := by
    let f : {a // a ∈ T} → Fin 67 := fun a =>
      Classical.choose ((mem_filter.mp a.property).2)
    have hfMap : ∀ a ∈ T.attach, f a ∈ J ∩ R := by
      intro a ha
      exact (Classical.choose_spec ((mem_filter.mp a.property).2)).1
    have hfInj : Set.InjOn f (T.attach : Set {a // a ∈ T}) := by
      intro a ha b hb hab
      apply Subtype.ext
      by_contra hne
      have hfa := Classical.choose_spec ((mem_filter.mp a.property).2)
      have hfb := Classical.choose_spec ((mem_filter.mp b.property).2)
      have hPrivA : OrdinaryPrivateAt G A a.val (f a) := hfa.2
      have hPrivB : OrdinaryPrivateAt G A b.val (f b) := hfb.2
      have hbA : b.val ∈ A := (mem_sdiff.mp (mem_filter.mp b.property).1).1
      have hNo : ¬ G.Adj (f a) b.val :=
        hPrivA.2.2 b.val hbA (fun he => hne he.symm)
      rw [← hab] at hPrivB
      exact hNo hPrivB.2.1
    have hInjCard := card_le_card_of_injOn f hfMap hfInj
    rw [card_attach] at hInjCard
    exact hInjCard.trans hJRcard
  have hSCard : (A ∩ H).card = 3 := by
    have h := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at h
    rw [hu6,hu9] at h
    omega
  have hLcard : L.card = 6 := by
    have h := card_sdiff_add_card_inter A H
    change L.card + (A ∩ H).card = A.card at h
    have hA : A.card = 9 := (TwelveHighUpper.bare_row_card u).trans hu9
    rw [hSCard,hA] at h
    omega
  have hTsub : T ⊆ L := filter_subset _ _
  have hSplit := card_sdiff_add_card_eq_card hTsub
  have hOutsideCount : 3 ≤ (L \ T).card := by
    rw [hLcard] at hSplit
    omega
  have hOutsideCover : ∀ a ∈ L \ T, ∃ z ∈ J \ H, G.Adj a z := by
    intro a ha
    have haL : a ∈ L := (mem_sdiff.mp ha).1
    have haNotT : a ∉ T := (mem_sdiff.mp ha).2
    rcases hDom a haL with ⟨x,hx,b,hb,hpriv,hEq⟩ | hLow
    · have hPrivA : OrdinaryPrivateAt G A a x := by simpa [hEq.symm] using hpriv
      exact False.elim (haNotT (mem_filter.mpr ⟨haL,⟨x,hx,hPrivA⟩⟩))
    · exact hLow
  exact ⟨J,r,hJ,hLocal,hTcard,hOutsideCount,hLowSub,hOutsideCover⟩

open Classical in
theorem rank_eleven_all_old_grade_nine_six_probe_uses_two_low_dominators
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hPure : ∀ x ∈ bareRow G u ∩ H, PureAt G x ∧ bareDegree G x = 9)
    (hAllSix : ∀ x ∈ bareRow G u ∩ H, spokes G H x = 6)
    (hd : d ∈ ((H \ bareRow G u).erase u) \ ((H \ bareRow G u).erase u).filter
      (fun x => ∃ a ∈ bareRow G u \ H, OrdinaryPrivateAt G (bareRow G u) a x))
    (hd9 : bareDegree G d = 9) (hd6 : spokes G H d = 6) :
    ∃ (J : Finset (Fin 67)),
      G.IsIndepSet J ∧
      let A := bareRow G u
      let L := A \ H
      2 ≤ ((J \ H).filter (fun z => ∃ a ∈ L, G.Adj a z)).card := by
  let A := bareRow G u
  let L := A \ H
  obtain ⟨J,r,hJ,hLocal,hTcard,hOutsideCount,hLowSub,hOutsideCover⟩ :=
    rank_eleven_all_old_grade_nine_six_probe_covers_three_lows_outside_selected_holders
      c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix hd hd9 hd6
  refine ⟨J,hJ,?_⟩
  let R := ((H \ A).erase u).filter (fun x => ∃ b ∈ L, OrdinaryPrivateAt G A b x)
  let T := L.filter (fun a => ∃ x ∈ J ∩ R, OrdinaryPrivateAt G A a x)
  have hOutsideCount' : 3 ≤ (L \ T).card := hOutsideCount
  have hOutsideCover' : ∀ a ∈ L \ T, ∃ z ∈ J \ H, G.Adj a z := by
    exact hOutsideCover
  let Z := (J \ H).filter (fun z => ∃ a ∈ L, G.Adj a z)
  change 2 ≤ Z.card
  have hNoCenter : ∀ a ∈ L, ¬ G.Adj d a := by
    intro a ha
    exact rank_eleven_all_old_cut_vertex_avoids_center_lows c hH hAlpha
      hSp hGrade hu hu9 hu6 hPure hAllSix hd a ha
  have hPositiveOutside : 0 < (L \ T).card := by omega
  have hZpos : 0 < Z.card := by
    obtain ⟨a,ha⟩ := card_pos.mp hPositiveOutside
    obtain ⟨z,hz,hAdj⟩ := hOutsideCover' a ha
    apply card_pos.mpr
    refine ⟨z,mem_filter.mpr ⟨hz,?_⟩⟩
    exact ⟨a,(mem_sdiff.mp ha).1,hAdj⟩
  by_contra hNotTwo
  have hZlt : Z.card < 2 := Nat.lt_of_not_ge hNotTwo
  have hZle : Z.card ≤ 1 := by omega
  obtain ⟨a₀,ha₀⟩ := card_pos.mp hPositiveOutside
  obtain ⟨z₀,hz₀,hAdj₀⟩ := hOutsideCover' a₀ ha₀
  have hz₀Z : z₀ ∈ Z := mem_filter.mpr ⟨hz₀,⟨a₀,(mem_sdiff.mp ha₀).1,hAdj₀⟩⟩
  have hUnique : ∀ z ∈ Z, z = z₀ := by
    intro z hz
    exact (Finset.card_le_one_iff.mp hZle) hz hz₀Z
  have hz₀Row : z₀ ∈ bareRow G d \ H := hLowSub hz₀
  have hz₀Bare : Bare G d z₀ := (mem_filter.mp (mem_sdiff.mp hz₀Row).1).2
  have hz₀notA : z₀ ∉ A := by
    intro hz₀A
    have hz₀L : z₀ ∈ L := mem_sdiff.mpr ⟨hz₀A,(mem_sdiff.mp hz₀).2⟩
    exact hNoCenter z₀ hz₀L hz₀Bare.1
  have hz₀O : z₀ ∈ (univ \ A).erase u := by
    refine mem_erase.mpr ⟨?_,mem_sdiff.mpr ⟨mem_univ _,hz₀notA⟩⟩
    intro he
    subst z₀
    exact (mem_sdiff.mp hz₀).2 hu
  have hProfile := rank_eleven_six_spoke_all_old_nine_six_exact_private_profile
    c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix
  have hE0 : (∑ x ∈ (univ \ A).erase u, (ordinaryContacts G A x - 2)) = 0 := by
    simpa [A,L] using hProfile.2.1
  have hOrdLe : ordinaryContacts G A z₀ ≤ 2 := by
    have hTerm := single_le_sum (s := (univ \ A).erase u)
      (f := fun x => ordinaryContacts G A x - 2) (fun _ _ => Nat.zero_le _) hz₀O
    rw [hE0] at hTerm
    omega
  have hCoveredSub : L \ T ⊆ (A.filter (G.Adj z₀)) := by
    intro a ha
    have hAdj : G.Adj a z₀ := by
      obtain ⟨z,hz,haz⟩ := hOutsideCover' a ha
      have hzZ : z ∈ Z := mem_filter.mpr ⟨hz,⟨a,(mem_sdiff.mp ha).1,haz⟩⟩
      have hEq := hUnique z hzZ
      simpa [hEq] using haz
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp ha).1).1,hAdj.symm⟩
  have hOrdGe : 3 ≤ ordinaryContacts G A z₀ := by
    have hCard := card_le_card hCoveredSub
    change (L \ T).card ≤ ordinaryContacts G A z₀ at hCard
    omega
  omega

open Classical in
theorem rank_eleven_all_old_grade_nine_five_cut_vertex_has_two_private_holders
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hPure : ∀ x ∈ bareRow G u ∩ H, PureAt G x ∧ bareDegree G x = 9)
    (hAllSix : ∀ x ∈ bareRow G u ∩ H, spokes G H x = 6)
    (hd : d ∈ ((H \ bareRow G u).erase u) \ ((H \ bareRow G u).erase u).filter
      (fun x => ∃ a ∈ bareRow G u \ H, OrdinaryPrivateAt G (bareRow G u) a x))
    (hd9 : bareDegree G d = 9) (hd5 : spokes G H d = 5) :
    let A := bareRow G u
    let L := A \ H
    let S := A ∩ H
    let W := (H \ A).erase u
    let R := W.filter (fun x => ∃ a ∈ L, OrdinaryPrivateAt G A a x)
    let D := W \ R
    ∃ r₁ r₂, r₁ ≠ r₂ ∧ r₁ ∈ R ∧ r₂ ∈ R ∧ Bare G d r₁ ∧ Bare G d r₂ ∧
      (∃ a₁ ∈ L, OrdinaryPrivateAt G A a₁ r₁) ∧
      (∃ a₂ ∈ L, OrdinaryPrivateAt G A a₂ r₂) := by
  dsimp
  let A := bareRow G u
  let L := A \ H
  let S := A ∩ H
  let W := (H \ A).erase u
  let R := W.filter (fun x => ∃ a ∈ L, OrdinaryPrivateAt G A a x)
  let D := W \ R
  have hIdentity := rank_eleven_all_old_grade_nine_cut_holder_spoke_identity
    c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix hd hd9
  have hRContacts : bareContacts G R d = 2 := by
    change bareContacts G R d + spokes G H d = 7 at hIdentity
    rw [hd5] at hIdentity
    omega
  have hRCard : (R.filter (Bare G d)).card = 2 := by
    simpa [bareContacts] using hRContacts
  obtain ⟨r₁,r₂,hNe,hPair⟩ := card_eq_two.mp hRCard
  have hr₁Filter : r₁ ∈ R.filter (Bare G d) := by rw [hPair]; simp
  have hr₂Filter : r₂ ∈ R.filter (Bare G d) := by rw [hPair]; simp
  have hr₁ : r₁ ∈ R := (mem_filter.mp hr₁Filter).1
  have hr₂ : r₂ ∈ R := (mem_filter.mp hr₂Filter).1
  have hb₁ : Bare G d r₁ := (mem_filter.mp hr₁Filter).2
  have hb₂ : Bare G d r₂ := (mem_filter.mp hr₂Filter).2
  obtain ⟨a₁,ha₁,hPriv₁⟩ := (mem_filter.mp hr₁).2
  obtain ⟨a₂,ha₂,hPriv₂⟩ := (mem_filter.mp hr₂).2
  exact ⟨r₁,r₂,hNe,hr₁,hr₂,hb₁,hb₂,⟨a₁,ha₁,hPriv₁⟩,⟨a₂,ha₂,hPriv₂⟩⟩

open Classical in
theorem rank_eleven_all_old_grade_nine_five_cut_vertex_exact_contact_split
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hPure : ∀ x ∈ bareRow G u ∩ H, PureAt G x ∧ bareDegree G x = 9)
    (hAllSix : ∀ x ∈ bareRow G u ∩ H, spokes G H x = 6)
    (hd : d ∈ ((H \ bareRow G u).erase u) \ ((H \ bareRow G u).erase u).filter
      (fun x => ∃ a ∈ bareRow G u \ H, OrdinaryPrivateAt G (bareRow G u) a x))
    (hd9 : bareDegree G d = 9) (hd5 : spokes G H d = 5) :
    let A := bareRow G u
    let S := A ∩ H
    let W := (H \ A).erase u
    let R := W.filter (fun x => ∃ a ∈ A \ H, OrdinaryPrivateAt G A a x)
    let D := W \ R
    bareContacts G S d = 2 ∧ bareContacts G R d = 2 ∧
      (bareRow G d ∩ H).card = 4 := by
  dsimp
  let A := bareRow G u
  let S := A ∩ H
  let W := (H \ A).erase u
  let R := W.filter (fun x => ∃ a ∈ A \ H, OrdinaryPrivateAt G A a x)
  let D := W \ R
  have hdD : d ∈ D := by simpa [A,S,W,R,D] using hd
  have hCut := rank_eleven_all_old_nine_six_matched_coholder_cut
    c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix
  have hSContacts : bareContacts G S d = 2 := by
    simpa [A,S,W,R,D] using hCut.2.2.1 d hdD
  have hIdentity := rank_eleven_all_old_grade_nine_cut_holder_spoke_identity
    c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix hd hd9
  have hRContacts : bareContacts G R d = 2 := by
    change bareContacts G R d + spokes G H d = 7 at hIdentity
    rw [hd5] at hIdentity
    omega
  have hRow := (ManyHigh.bare_row_cut (G := G) (H := H) d).1
  change (bareRow G d ∩ H).card + spokes G H d = bareDegree G d at hRow
  rw [hd5,hd9] at hRow
  exact ⟨hSContacts,hRContacts,by omega⟩

open Classical in
theorem rank_eleven_all_old_grade_nine_five_cut_vertex_nonlocal_probe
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
    (hNotLocal : ¬ OrdinaryLocal G (bareRow G d)) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 10 ∧
      (J ∩ H).card ≤ 6 ∧ 4 ≤ bareContacts G (J \ H) d ∧
      3 ≤ ((J ∩ H) ∩ (bareRow G d ∩ H)).card := by
  let A := bareRow G d
  have hdH : d ∈ H := by
    have hdD : d ∈ ((H \ bareRow G u).erase u) \
        (((H \ bareRow G u).erase u).filter
          (fun x => ∃ a ∈ bareRow G u \ H, OrdinaryPrivateAt G (bareRow G u) a x)) := hd
    have hdW : d ∈ (H \ bareRow G u).erase u := (mem_sdiff.mp hdD).1
    exact (mem_sdiff.mp (mem_erase.mp hdW).2).1
  have hAInd : G.IsIndepSet A := TwelveHighUpper.bare_row_independent d
  have hACard : A.card = 9 := (TwelveHighUpper.bare_row_card d).trans hd9
  have hAHigh : (A ∩ H).card = 4 := by
    have hRow := (ManyHigh.bare_row_cut (G := G) (H := H) d).1
    change (A ∩ H).card + spokes G H d = bareDegree G d at hRow
    rw [hd5,hd9] at hRow
    omega
  have hLowCard : (A \ H).card = 5 := by
    have hPart := card_sdiff_add_card_inter A H
    omega
  have hLowContacts : bareContacts G (A \ H) d = 5 := by
    change ((A \ H).filter (Bare G d)).card = 5
    rw [(filter_eq_self (s := A \ H)).mpr (fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).2),hLowCard]
  have hDef : ∀ x ∈ H, bareDegree G x ≤ 9 + (6 - spokes G H x) := by
    intro x hx
    have hsp := hSp x hx
    have hgr := hGrade x hx
    omega
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hAInd hNotLocal
  have hJCard : J.card = 10 := by rw [hStep.size,hACard]
  have hRetainedLows := rank_eleven_six_spoke_retained_low_contacts
    (G := G) (H := H) (u := d) 1 hStep.lost
  have hLowJ : 4 ≤ bareContacts G (J \ H) d := by
    rw [hLowContacts] at hRetainedLows
    omega
  have hdNotJ : d ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts hJ
    (by omega : 0 < bareContacts G (J \ H) d)
  have hLocal := rank_eleven_six_spoke_ten_local_of_four_retained_lows
    c hH hAlpha hSp hDef hdH hJ hJCard hLowJ
  have hChain : EnlargementChain A J 1 := .step hStep.size hStep.lost (.refl J)
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hJWidth : (J ∩ H).card ≤ 6 := by rw [hAHigh] at hWidth; omega
  have hOriginal := card_inter_add_card_sdiff (A ∩ H) J
  have hLostHighSub : (A ∩ H) \ J ⊆ A \ J := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).1,(mem_sdiff.mp hx).2⟩
  have hLostHigh : ((A ∩ H) \ J).card ≤ 1 := (card_le_card hLostHighSub).trans hStep.lost
  have hKeepHigh : 3 ≤ ((A ∩ H) ∩ J).card := by
    change ((A ∩ H) ∩ J).card + ((A ∩ H) \ J).card = (A ∩ H).card at hOriginal
    rw [hAHigh] at hOriginal
    omega
  have hKeepHigh' : 3 ≤ ((J ∩ H) ∩ (A ∩ H)).card := by
    have hEq : ((A ∩ H) ∩ J) = ((J ∩ H) ∩ (A ∩ H)) := by ext x; simp [and_assoc, and_left_comm, and_comm]
    rw [← hEq]
    exact hKeepHigh
  exact ⟨J,hJ,hLocal,hJCard,hJWidth,hLowJ,hKeepHigh'⟩

open Classical in
theorem rank_eleven_all_old_at_least_two_grade_nine_cut_vertices
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hPure : ∀ x ∈ bareRow G u ∩ H, PureAt G x ∧ bareDegree G x = 9)
    (hAllSix : ∀ x ∈ bareRow G u ∩ H, spokes G H x = 6) :
    let A := bareRow G u
    let S := A ∩ H
    let W := (H \ A).erase u
    let R := W.filter (fun x => ∃ a ∈ A \ H, OrdinaryPrivateAt G A a x)
    let D := W \ R
    2 ≤ (D.filter (fun x => bareDegree G x = 9)).card := by
  dsimp
  let A := bareRow G u
  let S := A ∩ H
  let W := (H \ A).erase u
  let R := W.filter (fun x => ∃ a ∈ A \ H, OrdinaryPrivateAt G A a x)
  let D := W \ R
  let P := D.filter (fun x => bareDegree G x = 9)
  have hDCard : D.card = 3 := by
    have h := rank_eleven_all_old_nine_six_matched_coholder_cut
      c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix
    simpa [A,S,W,R,D] using h.1
  have hPsub : P ⊆ D := filter_subset _ _
  have hLpair : ∀ x ∈ D \ P, ∀ y ∈ D \ P, x = y := by
    intro x hx y hy
    by_contra hxy
    have hxD : x ∈ D := (mem_sdiff.mp hx).1
    have hyD : y ∈ D := (mem_sdiff.mp hy).1
    have hGradePair := rank_eleven_all_old_any_two_cut_vertices_have_grade_nine
      (d₁ := x) (d₂ := y) c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix hxy hxD hyD
    have hxLow : bareDegree G x ≠ 9 := by
      intro hh
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxD,hh⟩)
    have hyLow : bareDegree G y ≠ 9 := by
      intro hh
      exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hyD,hh⟩)
    rcases hGradePair with hh | hh
    · exact hxLow hh
    · exact hyLow hh
  have hLCard : (D \ P).card ≤ 1 := Finset.card_le_one_iff.mpr (by
    intro x y hx hy
    exact hLpair x hx y hy)
  have hSplit : (D \ P).card + P.card = 3 := by
    calc
      (D \ P).card + P.card = D.card := card_sdiff_add_card_eq_card hPsub
      _ = 3 := hDCard
  change 2 ≤ P.card
  omega

open Classical in
theorem rank_eleven_all_old_grade_nine_cut_vertex_with_five_spokes
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hPure : ∀ x ∈ bareRow G u ∩ H, PureAt G x ∧ bareDegree G x = 9)
    (hAllSix : ∀ x ∈ bareRow G u ∩ H, spokes G H x = 6) :
    let A := bareRow G u
    let S := A ∩ H
    let W := (H \ A).erase u
    let R := W.filter (fun x => ∃ a ∈ A \ H, OrdinaryPrivateAt G A a x)
    let D := W \ R
    ∃ d ∈ D, bareDegree G d = 9 ∧ 5 ≤ spokes G H d := by
  dsimp
  let A := bareRow G u
  let S := A ∩ H
  let W := (H \ A).erase u
  let R := W.filter (fun x => ∃ a ∈ A \ H, OrdinaryPrivateAt G A a x)
  let D := W \ R
  let P := D.filter (fun x => bareDegree G x = 9)
  let Q := D.filter (fun x => 5 ≤ spokes G H x)
  have hDCard : D.card = 3 := by
    have h := rank_eleven_all_old_nine_six_matched_coholder_cut
      c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix
    simpa [A,S,W,R,D] using h.1
  have hPCard : 2 ≤ P.card := by
    simpa [A,S,W,R,D,P] using rank_eleven_all_old_at_least_two_grade_nine_cut_vertices
      c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix
  have hQsub : Q ⊆ D := filter_subset _ _
  have hLowPair : ∀ x ∈ D \ Q, ∀ y ∈ D \ Q, x = y := by
    intro x hx y hy
    by_contra hxy
    have hxD : x ∈ D := (mem_sdiff.mp hx).1
    have hyD : y ∈ D := (mem_sdiff.mp hy).1
    obtain ⟨s,hs,hxs,hys⟩ := rank_eleven_all_old_two_cut_vertices_share_spoke
      (d₁ := x) (d₂ := y) c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix hxy hxD hyD
    have hxW : x ∈ W := (mem_sdiff.mp hxD).1
    have hyW : y ∈ W := (mem_sdiff.mp hyD).1
    have hxHA : x ∈ H \ A := (mem_erase.mp hxW).2
    have hyHA : y ∈ H \ A := (mem_erase.mp hyW).2
    have hxNotU : x ≠ u := (mem_erase.mp hxW).1
    have hyNotU : y ≠ u := (mem_erase.mp hyW).1
    have hDef := rank_eleven_all_old_spoke_cut_pair_deficit_sum_le_three
      c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix (by simpa [S] using hs)
      hxHA hyHA hxy hxNotU hyNotU hxs hys
    have hxSmall : spokes G H x ≤ 4 := by
      have hxNotQ := (mem_sdiff.mp hx).2
      have hxNotFive : ¬ 5 ≤ spokes G H x := by
        intro hh
        exact hxNotQ (mem_filter.mpr ⟨hxD,hh⟩)
      omega
    have hySmall : spokes G H y ≤ 4 := by
      have hyNotQ := (mem_sdiff.mp hy).2
      have hyNotFive : ¬ 5 ≤ spokes G H y := by
        intro hh
        exact hyNotQ (mem_filter.mpr ⟨hyD,hh⟩)
      omega
    omega
  have hLowCard : (D \ Q).card ≤ 1 := Finset.card_le_one_iff.mpr (by
    intro x y hx hy
    exact hLowPair x hx y hy)
  have hQSplit : (D \ Q).card + Q.card = 3 := by
    calc
      (D \ Q).card + Q.card = D.card := card_sdiff_add_card_eq_card hQsub
      _ = 3 := hDCard
  have hQCard : 2 ≤ Q.card := by omega
  have hIntersect : (P ∩ Q).Nonempty := by
    by_contra hn
    have hDis : Disjoint P Q := Finset.disjoint_left.mpr (by
      intro x hxP hxQ
      exact hn ⟨x,mem_inter.mpr ⟨hxP,hxQ⟩⟩)
    have hUnionSub : P ∪ Q ⊆ D := by
      intro x hx
      rcases mem_union.mp hx with hxP | hxQ
      · exact (mem_filter.mp hxP).1
      · exact (mem_filter.mp hxQ).1
    have hUnion := card_le_card hUnionSub
    rw [card_union_of_disjoint hDis] at hUnion
    omega
  obtain ⟨d,hd⟩ := hIntersect
  obtain ⟨hdP,hdQ⟩ := mem_inter.mp hd
  exact ⟨d,(mem_filter.mp hdP).1,(mem_filter.mp hdP).2,(mem_filter.mp hdQ).2⟩

end Erdos151.Order67
