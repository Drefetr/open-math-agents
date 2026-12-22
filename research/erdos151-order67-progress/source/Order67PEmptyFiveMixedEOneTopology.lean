import Order67PEmptyFiveMixedELeOne

/-! The graph topology when exactly one five-hub U is exceptional. -/
namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bare_row_cut)
open Classical

/-- With exactly one grade-eight member among five eight-spoke highs and a
bare mixed edge, the exceptional hub has no bare high contact. Each of the
other four hubs is a bare mixed leaf, and their parents in X are distinct. -/
theorem noP_five_mixed_one_exceptional_topology
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 5)
    (hMixed : ∃ u ∈ H.filter (fun y => spokes G H y = 8),
      ∃ p ∈ H \ (H.filter (fun y => spokes G H y = 8)), Bare G u p)
    (hExceptional : ((H.filter fun y => spokes G H y = 8).filter
      (fun y => bareDegree G y = 8)).card = 1) :
    ∃ z ∈ H.filter (fun y => spokes G H y = 8),
      bareDegree G z = 8 ∧ bareContacts G H z = 0 ∧
      (∀ u ∈ H.filter (fun y => spokes G H y = 8), u ≠ z →
        bareDegree G u = 9 ∧ bareContacts G H u = 1 ∧
        ∃ p ∈ H \ (H.filter (fun y => spokes G H y = 8)),
          Bare G u p ∧
          ∀ q ∈ H \ (H.filter (fun y => spokes G H y = 8)),
            Bare G u q → q = p) ∧
      (∀ u ∈ H.filter (fun y => spokes G H y = 8), u ≠ z →
        ∀ v ∈ H.filter (fun y => spokes G H y = 8), v ≠ z →
        ∀ p ∈ H \ (H.filter (fun y => spokes G H y = 8)),
          Bare G u p → Bare G v p → u = v) := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let E := U.filter fun y => bareDegree G y = 8
  obtain ⟨z, hz⟩ := card_eq_one.mp (by simpa [U, E] using hExceptional)
  have hzE : z ∈ E := by
    have hmem : z ∈ ({z} : Finset (Fin 67)) := by simp
    rw [← hz] at hmem
    simpa [E, U] using hmem
  have hzU := (mem_filter.mp hzE).1
  have hz8 := (mem_filter.mp hzE).2
  have hGraph := noP_five_mixed_bare_graph_is_matching
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hMixed
  obtain ⟨hParentInjective, hContactLe, hNoInternal⟩ := hGraph
  have hContactGrade (u : Fin 67) (hu : u ∈ U) :
      bareDegree G u = 8 + bareContacts G H u := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    have hCut2 := (bare_row_cut (G := G) (H := H) u).2
    change (ManyHigh.bareRow G u ∩ H).card + spokes G H u = bareDegree G u at hCut
    change (ManyHigh.bareRow G u ∩ H).card = bareContacts G H u at hCut2
    have hu8 := (mem_filter.mp hu).2
    rw [hCut2] at hCut
    omega
  have hZero : bareContacts G H z = 0 := by
    have h := hContactGrade z hzU
    omega
  have hzNotOther (u : Fin 67) (hu : u ∈ U) (huz : u ≠ z) :
      u ∉ E := by
    intro huE
    have huSingleton : u ∈ ({z} : Finset (Fin 67)) := by rw [← hz]; exact huE
    exact huz (Finset.mem_singleton.mp huSingleton)
  have hContactOne (u : Fin 67) (hu : u ∈ U) (huz : u ≠ z) :
      bareContacts G H u = 1 := by
    have h := hContactGrade u hu
    have hne : bareDegree G u ≠ 8 := by
      intro h8
      have huE : u ∈ E := mem_filter.mpr ⟨hu, h8⟩
      exact hzNotOther u hu huz huE
    have hle := hContactLe u hu
    omega
  have hGradeNine (u : Fin 67) (hu : u ∈ U) (huz : u ≠ z) :
      bareDegree G u = 9 := by
    have h := hContactGrade u hu
    rw [hContactOne u hu huz] at h
    omega
  have hLeaf (u : Fin 67) (hu : u ∈ U) (huz : u ≠ z) :
      ∃ p ∈ X, Bare G u p ∧
        ∀ q ∈ X, Bare G u q → q = p := by
    have hcard : (H.filter (Bare G u)).card = 1 := by
      simpa [bareContacts] using hContactOne u hu huz
    obtain ⟨p, hp⟩ := card_eq_one.mp hcard
    have hpHU : p ∈ H.filter (Bare G u) := by rw [hp]; simp
    have hpH := (mem_filter.mp hpHU).1
    have hpBare := (mem_filter.mp hpHU).2
    have hpNotU : p ∉ U := by
      intro hpU
      have hp8 := (mem_filter.mp hpU).2
      have hpNe : p ≠ u := Ne.symm hpBare.1.ne
      exact hNoInternal u hu p hpU hpBare
    have hpX : p ∈ X := mem_sdiff.mpr ⟨hpH, hpNotU⟩
    refine ⟨p, hpX, hpBare, ?_⟩
    intro q hqX hqBare
    have hqHU : q ∈ H.filter (Bare G u) := mem_filter.mpr ⟨(mem_sdiff.mp hqX).1, hqBare⟩
    have hqSingleton : q ∈ ({p} : Finset (Fin 67)) := by rw [← hp]; exact hqHU
    exact Finset.mem_singleton.mp hqSingleton
  refine ⟨z, hzU, hz8, hZero, ?_, ?_⟩
  · intro u hu huz
    refine ⟨hGradeNine u hu huz, hContactOne u hu huz, ?_⟩
    obtain ⟨p, hpX, hEdge, hUnique⟩ := hLeaf u hu huz
    exact ⟨p, hpX, hEdge, hUnique⟩
  · intro u hu huz v hv hvz p hp hUp hVp
    exact hParentInjective p hp u hu v hv hUp hVp

#print axioms noP_five_mixed_one_exceptional_topology

/-- Every mixed leaf terminal in the e=1 case selects all four other members
of U, including the unique exceptional hub. -/
theorem noP_five_mixed_one_exceptional_terminal_keeps_other_U
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 5)
    (hExceptional : ((H.filter fun y => spokes G H y = 8).filter
      (fun y => bareDegree G y = 8)).card = 1)
    {u p : Fin 67} (hu : u ∈ H.filter (fun y => spokes G H y = 8))
    (hp : p ∈ H \ (H.filter (fun y => spokes G H y = 8))) (hEdge : Bare G u p) :
    ∃ J : Finset (Fin 67),
      G.IsIndepSet J ∧ OrdinaryLocal G J ∧ p ∈ J ∧ u ∉ J ∧
      J.card = 12 ∧ (J ∩ H).card = 7 ∧
      (J ∩ (H.filter fun y => spokes G H y = 8)).card = 4 ∧
      (∀ v ∈ H.filter (fun y => spokes G H y = 8), v ≠ u → v ∈ J) := by
  let U := H.filter fun y => spokes G H y = 8
  have huU : u ∈ U := hu
  have huH := (mem_filter.mp hu).1
  have hu8 := (mem_filter.mp hu).2
  have hpH := (mem_sdiff.mp hp).1
  have hpNot8 : spokes G H p ≠ 8 := by
    intro hp8
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hpH, hp8⟩)
  obtain ⟨z, hzU, hz8, hZero, hOther, _⟩ :=
    noP_five_mixed_one_exceptional_topology hG hNo14 hH hLow hSpokes hAlpha hP
      hCount ⟨u, hu, p, hp, hEdge⟩ hExceptional
  have huPos : 0 < bareContacts G H u := by
    have hpEdge : p ∈ H.filter (Bare G u) := mem_filter.mpr ⟨(mem_sdiff.mp hp).1, hEdge⟩
    have hpos : 0 < (H.filter (Bare G u)).card := card_pos.mpr ⟨p, hpEdge⟩
    simpa [bareContacts] using hpos
  have huz : u ≠ z := by
    intro heq
    subst u
    omega
  obtain ⟨J, hJ, hLocal, hpJ, huNotJ, hJ12, hWidth, hRet, hK4, hBudget⟩ :=
    noP_five_bare_mixed_edge_twelve_terminal hG hNo14 hH hLow hSpokes hAlpha hP
      hCount huH hu8 hpH hpNot8 hEdge
  have hUcard : U.card = 5 := by simpa [U] using hCount
  have hKsub : J ∩ U ⊆ U := inter_subset_right
  have hDiff : (U \ J).card = 1 := by
    have hPart := card_sdiff_add_card_inter U J
    have hInter : U ∩ J = J ∩ U := inter_comm _ _
    rw [hInter, hUcard, hK4] at hPart
    omega
  have huMiss : u ∈ U \ J := mem_sdiff.mpr ⟨huU, huNotJ⟩
  have hAll : ∀ v ∈ U, v ≠ u → v ∈ J := by
    intro v hv hvu
    by_contra hvNotJ
    have hvMiss : v ∈ U \ J := mem_sdiff.mpr ⟨hv, hvNotJ⟩
    have hPair : ({u, v} : Finset (Fin 67)) ⊆ U \ J := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact huMiss
      · exact hvMiss
    have hCard := card_le_card hPair
    have hPairCard : ({u, v} : Finset (Fin 67)).card = 2 := by
      rw [card_pair (Ne.symm hvu)]
    rw [hPairCard, hDiff] at hCard
    omega
  refine ⟨J, hJ, hLocal, hpJ, huNotJ, hJ12, hWidth, hK4, hAll⟩

#print axioms noP_five_mixed_one_exceptional_terminal_keeps_other_U

/-- When e=0, all five U are degree-nine bare mixed leaves with distinct
parents in X. -/
theorem noP_five_mixed_zero_exceptional_topology
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 5)
    (hMixed : ∃ u ∈ H.filter (fun y => spokes G H y = 8),
      ∃ p ∈ H \ (H.filter (fun y => spokes G H y = 8)), Bare G u p)
    (hNoExceptional : ((H.filter fun y => spokes G H y = 8).filter
      (fun y => bareDegree G y = 8)).card = 0) :
    (∀ u ∈ H.filter (fun y => spokes G H y = 8),
      bareDegree G u = 9 ∧ bareContacts G H u = 1 ∧
      ∃ p ∈ H \ (H.filter (fun y => spokes G H y = 8)),
        Bare G u p ∧
        ∀ q ∈ H \ (H.filter (fun y => spokes G H y = 8)),
          Bare G u q → q = p) ∧
    (∀ u ∈ H.filter (fun y => spokes G H y = 8),
      ∀ v ∈ H.filter (fun y => spokes G H y = 8),
      ∀ p ∈ H \ (H.filter (fun y => spokes G H y = 8)),
        Bare G u p → Bare G v p → u = v) := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  have hGraph := noP_five_mixed_bare_graph_is_matching
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hMixed
  obtain ⟨hParentInjective, hContactLe, hNoInternal⟩ := hGraph
  have hContactGrade (u : Fin 67) (hu : u ∈ U) :
      bareDegree G u = 8 + bareContacts G H u := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    have hCut2 := (bare_row_cut (G := G) (H := H) u).2
    change (ManyHigh.bareRow G u ∩ H).card + spokes G H u = bareDegree G u at hCut
    change (ManyHigh.bareRow G u ∩ H).card = bareContacts G H u at hCut2
    have hu8 := (mem_filter.mp hu).2
    rw [hCut2, hu8] at hCut
    omega
  have hContactOne (u : Fin 67) (hu : u ∈ U) : bareContacts G H u = 1 := by
    have h := hContactGrade u hu
    have hne : bareDegree G u ≠ 8 := by
      intro h8
      have huE : u ∈ U.filter fun y => bareDegree G y = 8 := mem_filter.mpr ⟨hu, h8⟩
      have hzero : (U.filter fun y => bareDegree G y = 8).card = 0 := by
        simpa [U] using hNoExceptional
      have hpos := card_pos.mpr ⟨u, huE⟩
      omega
    have hle := hContactLe u hu
    omega
  have hLeaf (u : Fin 67) (hu : u ∈ U) :
      ∃ p ∈ X, Bare G u p ∧ ∀ q ∈ X, Bare G u q → q = p := by
    have hcard : (H.filter (Bare G u)).card = 1 := by
      simpa [bareContacts] using hContactOne u hu
    obtain ⟨p, hp⟩ := card_eq_one.mp hcard
    have hpHU : p ∈ H.filter (Bare G u) := by rw [hp]; simp
    have hpH := (mem_filter.mp hpHU).1
    have hpBare := (mem_filter.mp hpHU).2
    have hpNotU : p ∉ U := by
      intro hpU
      exact hNoInternal u hu p hpU hpBare
    have hpX : p ∈ X := mem_sdiff.mpr ⟨hpH, hpNotU⟩
    refine ⟨p, hpX, hpBare, ?_⟩
    intro q hqX hqBare
    have hqHU : q ∈ H.filter (Bare G u) :=
      mem_filter.mpr ⟨(mem_sdiff.mp hqX).1, hqBare⟩
    have hqSingleton : q ∈ ({p} : Finset (Fin 67)) := by rw [← hp]; exact hqHU
    exact Finset.mem_singleton.mp hqSingleton
  constructor
  · intro u hu
    exact ⟨by rw [hContactGrade u hu, hContactOne u hu], hContactOne u hu,
      hLeaf u hu⟩
  · intro u hu v hv p hp hUp hVp
    exact hParentInjective p hp u hu v hv hUp hVp

#print axioms noP_five_mixed_zero_exceptional_topology
end Erdos151.Order67.ThirteenHighThirteen
