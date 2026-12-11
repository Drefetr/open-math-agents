import Order67ThirteenHighElevenZeroSixSpokeAllOldGraphFinish
import Order67ThirteenHighElevenZeroSixSpokeNineSixSuccessor

/-! Local ten supports at the three old six-spoke neighbors of an all-old row. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_eleven_all_old_t_terminal_support_shape
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hPure : ∀ x ∈ bareRow G u ∩ H, PureAt G x ∧ bareDegree G x = 9)
    (hAllSix : ∀ x ∈ bareRow G u ∩ H, spokes G H x = 6)
    (hs : s ∈ bareRow G u ∩ H) :
    ∃ J : Finset (Fin 67),
      G.IsIndepSet J ∧ OrdinaryLocal G J ∧
      OrdinaryEnlargementStep G (bareRow G s) J ∧
      (J ∩ H).card = 5 ∧
      bareRow G s ∩ H ⊆ J ∧
      u ∈ J ∧
      (∃ d₁ ∈ H \ bareRow G u, ∃ d₂ ∈ H \ bareRow G u,
        d₁ ≠ d₂ ∧ Bare G s d₁ ∧ Bare G s d₂ ∧ d₁ ∈ J ∧ d₂ ∈ J) ∧
      (J ∩ H ∩ (bareRow G u ∩ H) = ∅) ∧
      (∃ r ∈ H \ bareRow G u, r ≠ u ∧ r ∈ J) := by
  classical
  let A := bareRow G u
  let S := A ∩ H
  let W := (H \ A).erase u
  let R := W.filter (fun x => ∃ a ∈ A \ H, OrdinaryPrivateAt G A a x)
  let D := W \ R
  have huA : u ∉ A := by
    intro h
    exact (mem_filter.mp h).2.1.ne rfl
  have hsH : s ∈ H := (mem_inter.mp hs).2
  have hs6 : spokes G H s = 6 := hAllSix s hs
  have hs9 : bareDegree G s = 9 := (hPure s hs).2
  obtain ⟨J,hJ,hLocal,hStep,hWidth,hRet,hLow,_,_⟩ :=
    rank_eleven_six_spoke_nine_six_ten_successor c hH hAlpha hSp hGrade hsH hs9 hs6
  have hCut := rank_eleven_all_old_nine_six_matched_coholder_cut
    c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix
  have hDCard : D.card = 3 := by simpa [A,S,W,R,D] using hCut.1
  have hDRow : ∀ x ∈ S, bareContacts G D x = 2 := by
    simpa [A,S,W,R,D] using hCut.2.1
  have hDContacts : (D.filter (Bare G s)).card = 2 := by
    have h := hDRow s hs
    simpa [bareContacts] using h
  obtain ⟨d₁,d₂,hdNe,hdEq⟩ := card_eq_two.mp hDContacts
  have hd₁Filter : d₁ ∈ D.filter (Bare G s) := by rw [hdEq]; simp
  have hd₂Filter : d₂ ∈ D.filter (Bare G s) := by rw [hdEq]; simp
  have hd₁D : d₁ ∈ D := (mem_filter.mp hd₁Filter).1
  have hd₂D : d₂ ∈ D := (mem_filter.mp hd₂Filter).1
  have hd₁Bare : Bare G s d₁ := (mem_filter.mp hd₁Filter).2
  have hd₂Bare : Bare G s d₂ := (mem_filter.mp hd₂Filter).2
  have hd₁H : d₁ ∈ H \ A := by
    have hd₁W : d₁ ∈ W := (mem_sdiff.mp hd₁D).1
    exact (mem_erase.mp hd₁W).2
  have hd₂H : d₂ ∈ H \ A := by
    have hd₂W : d₂ ∈ W := (mem_sdiff.mp hd₂D).1
    exact (mem_erase.mp hd₂W).2
  have huBare : Bare G u s := (mem_filter.mp (mem_inter.mp hs).1).2
  have huRow : u ∈ bareRow G s ∩ H :=
    mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,⟨huBare.1.symm,
      fun ⟨z,hzu,hzs⟩ => huBare.2 ⟨z,hzs,hzu⟩⟩⟩,hu⟩
  have huJ : u ∈ J := hRet huRow
  have hd₁J : d₁ ∈ J := hRet
    (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd₁Bare⟩,(mem_sdiff.mp hd₁H).1⟩)
  have hd₂J : d₂ ∈ J := hRet
    (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd₂Bare⟩,(mem_sdiff.mp hd₂H).1⟩)
  have hNoS : J ∩ H ∩ S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxJH,hxS⟩ := mem_inter.mp hx
    have hxJ := (mem_inter.mp hxJH).1
    have hxBare : Bare G u x := (mem_filter.mp (mem_inter.mp hxS).1).2
    have hxNe : u ≠ x := by
      intro he
      subst x
      exact huA (mem_inter.mp hxS).1
    exact hJ huJ hxJ hxNe hxBare.1
  have hNoSPoint : ∀ x ∈ J ∩ H, x ∉ S := by
    intro x hx hxS
    have hxJ := (mem_inter.mp hx).1
    have hxBare : Bare G u x := (mem_filter.mp (mem_inter.mp hxS).1).2
    have hxNe : u ≠ x := by
      intro he
      subst x
      exact huA (mem_inter.mp hxS).1
    exact hJ huJ hxJ hxNe hxBare.1
  have hExtraR : ∃ r ∈ H \ A, r ≠ u ∧ r ∈ J := by
    by_contra hn
    push Not at hn
    have hSub : J ∩ H ⊆ insert u D := by
      intro x hx
      have hxJ := (mem_inter.mp hx).1
      have hxH := (mem_inter.mp hx).2
      have hxNotS := hNoSPoint x hx
      by_cases hxu : x = u
      · exact mem_insert.mpr (Or.inl hxu)
      have hxW : x ∈ W := by
        refine mem_erase.mpr ⟨hxu,mem_sdiff.mpr ⟨hxH,?_⟩⟩
        intro hxA
        exact hxNotS (mem_inter.mpr ⟨hxA,hxH⟩)
      by_cases hxR : x ∈ R
      · have hxHr : x ∈ H \ A := (mem_erase.mp (mem_filter.mp hxR).1).2
        exact False.elim (hn x hxHr hxu hxJ)
      · exact mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨hxW,hxR⟩))
    have hCard := card_le_card hSub
    have huNotD : u ∉ D := by
      intro hh
      have hhW : u ∈ W := (mem_sdiff.mp hh).1
      exact (mem_erase.mp hhW).1 rfl
    have hBound : (insert u D).card = 4 := by
      rw [card_insert_of_notMem huNotD,hDCard]
    omega
  exact ⟨J,hJ,hLocal,hStep,hWidth,hRet,huJ,
    ⟨d₁,hd₁H,d₂,hd₂H,hdNe,hd₁Bare,hd₂Bare,hd₁J,hd₂J⟩,hNoS,hExtraR⟩

end Erdos151.Order67
