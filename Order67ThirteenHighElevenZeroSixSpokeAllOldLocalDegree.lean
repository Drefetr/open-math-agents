import Order67ThirteenHighElevenZeroSixSpokeAllOldLocalSupports

/-! Grade restrictions on the three matched-cut spokes forced by their local-ten supports. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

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

end Erdos151.Order67
