import Order67ThirteenHighTenMAtMostTwoNoSelectedNonbareLocalRound4
/-! Actual rooted two-step data with nonbare locality witnesses. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_mle2_no_selected_private_nonbare_caller_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hB : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hKeep8 : 8 ≤ bareContacts G K v)
    (hSum : 44 ≤ ∑ x ∈ K ∩ H, bareDegree G x)
    (hNoSel : ∀ x ∈ K ∩ H, spokes G H x ≠ 7)
    (hm : (H.filter (fun x => spokes G H x = 7)).card = 2) :
    ∃ z ∈ H.filter (fun x => spokes G H x = 7),
      ∃ w ∈ K ∩ H, ∃ J : Finset (Fin 67),
        bareDegree G z = 8 ∧ Bare G z w ∧ bareDegree G w = 8 ∧
        G.IsIndepSet J ∧ OrdinaryLocal G J ∧
        EnlargementChain (bareRow G z) J 2 ∧ w ∈ J ∧
        (J ∩ H).card = 5 ∧ (J \ bareRow G z).card = 4 ∧
        J \ bareRow G z ⊆ H ∧ ((J ∩ bareRow G z) \ H).card = 5 ∧
        bareContacts G J z = 6 ∧ bareContacts G (J \ H) z = 5 ∧
        (spokes G H w = 5 ∨ spokes G H w = 6) ∧
        42 ≤ (∑ x ∈ J ∩ H, bareDegree G x) ∧
        34 ≤ (∑ x ∈ J \ bareRow G z, bareDegree G x) ∧
        2 ≤ ((J \ bareRow G z).filter (fun x => bareDegree G x = 9)).card ∧
        ((J \ H) ∩ K).card ≤ 1 ∧ 4 ≤ ((J \ H) \ K).card ∧
        ¬ G.Adj z v ∧ 3 ≤ (Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G w).card ∧
        Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G w ⊆ univ \ (K ∪ J) ∧
        (∃ x ∈ Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G w, ∃ a ∈ K.erase w, G.Adj x a) ∧
        (∃ x ∈ Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G w, ∃ a ∈ J.erase w, G.Adj x a) ∧
        (((K \ H).filter (G.Adj z) = ∅) →
          ∀ x ∈ Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G w, ∃ a ∈ K.erase w, G.Adj x a) ∧
        (((K \ H).filter (G.Adj z) = ∅) →
          ∃ x ∈ Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G w,
            (∃ a ∈ K.erase w, G.Adj x a) ∧ (∃ b ∈ J.erase w, G.Adj x b)) := by
  obtain ⟨z,hzM,w,hwT,J,hz8,hzw,hw8,hJ,hLocal,hChain,hwJ,hW,hNewCard,hNewSub,hOldLow,hContact,hLowContact,hwSpokes,hHighSum,hNewSum,hTwo,hOverlap,hOutside,hNonadj,hThree,hNonbareOut⟩ :=
    thirteen_ten_mle2_no_selected_rooted_pinned_ambient_round4
      hG hNo14 hAlpha hLow hB hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8 hSum hNoSel hm
  have hKL := ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
  obtain ⟨hKsecond,hJsecond⟩ := thirteen_ten_pinned_nonbare_neighbors_two_rows_round4
    hG hKL hLocal (mem_inter.mp hwT).1 hwJ hThree hNonbareOut
  have hZcontacts := thirteen_ten_grade_nine_root_pinned_mark_contacts_round4
    hG hNo14 hAlpha hLow hB hK hK10 (mem_sdiff.mp hv).2 hv6 hKeep8 hKeep hwT hw8 hWidth hNoSel
      (mem_filter.mp hzM).1 (mem_filter.mp hzM).2 hz8 hzw
  have hPrivate : ((K \ H).filter (G.Adj z) = ∅) →
      ∀ x ∈ Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G w, ∃ a ∈ K.erase w, G.Adj x a := by
    intro hNoLow x hx
    have hzK : z ∉ K := fun h => hNoSel z (mem_inter.mpr ⟨h,(mem_filter.mp hzM).1⟩) (mem_filter.mp hzM).2
    have hEq : K.filter (G.Adj z) = {w} := by rw [hZcontacts.1,hNoLow]; simp
    have hzP : OrdinaryPrivateAt G K w z := by
      refine ⟨hzK,hzw.1,?_⟩
      intro a ha hne hza
      have hh : a ∈ K.filter (G.Adj z) := mem_filter.mpr ⟨ha,hza⟩
      rw [hEq] at hh
      exact hne (mem_singleton.mp hh)
    have hxK : x ∉ K := fun h => (mem_sdiff.mp (hNonbareOut hx)).2 (mem_union_left J h)
    have hxw : G.Adj x w := by
      have hh := (mem_filter.mp hx).1
      have he : G.Adj w x := by simpa [G.mem_neighborFinset] using hh
      exact he.symm
    have hzx : z ≠ x := by
      intro he
      subst x
      exact (mem_filter.mp hx).2 ⟨hzw.1.symm,fun ⟨t,hwt,hzt⟩ => hzw.2 ⟨t,hzt,hwt⟩⟩
    exact thirteen_ten_bare_private_mate_other_neighbor_has_second_anchor_round4 hKL (mem_inter.mp hwT).1 hzP hzw hxK hxw hzx
  have hBoth : ((K \ H).filter (G.Adj z) = ∅) →
      ∃ x ∈ Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G w,
        (∃ a ∈ K.erase w, G.Adj x a) ∧ (∃ b ∈ J.erase w, G.Adj x b) := by
    intro hNoLow
    obtain ⟨x,hx,hJx⟩ := hJsecond
    exact ⟨x,hx,hPrivate hNoLow x hx,hJx⟩
  exact ⟨z,hzM,w,hwT,J,hz8,hzw,hw8,hJ,hLocal,hChain,hwJ,hW,hNewCard,hNewSub,hOldLow,hContact,hLowContact,hwSpokes,hHighSum,hNewSum,hTwo,hOverlap,hOutside,hNonadj,hThree,hNonbareOut,hKsecond,hJsecond,hPrivate,hBoth⟩
#print axioms thirteen_ten_mle2_no_selected_private_nonbare_caller_round4
end
end Erdos151.Order67.ElevenHighThirteen
