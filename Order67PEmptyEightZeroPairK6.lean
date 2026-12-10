import Order67PEmptyEightZeroPairTerminalRows

/-! Basic k=6 terminal row facts for the eight-spoke neighborhood. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem eight_spoke_terminal_discards_three_bare_low_neighbors
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {x : Fin 67}
    (hx8 : spokes G H x = 8)
    (hSelected : bareContacts G (J \ H) x = 5) :
    ((lows H).filter (Bare G x) \ (J \ H)).card = 3 := by
  let C := (lows H).filter (Bare G x)
  let P := (J \ H).filter (Bare G x)
  have hC : C.card = 8 := by
    change bareContacts G (lows H) x = 8
    exact hx8
  have hP : P.card = 5 := by
    change bareContacts G (J \ H) x = 5
    exact hSelected
  have hPsub : P ⊆ C := by
    intro y hy
    obtain ⟨hyJH, hyBare⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ y, (mem_sdiff.mp hyJH).2⟩, hyBare⟩
  have hCard := card_sdiff_of_subset hPsub
  rw [hC, hP] at hCard
  have hEq : C \ (J \ H) = C \ P := by
    ext y
    constructor
    · intro hy
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, ?_⟩
      intro hyP
      exact (mem_sdiff.mp hy).2 ((mem_filter.mp hyP).1)
    · intro hy
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, ?_⟩
      intro hyJH
      apply (mem_sdiff.mp hy).2
      have hyC := (mem_sdiff.mp hy).1
      have hyBare := (mem_filter.mp hyC).2
      exact mem_filter.mpr ⟨hyJH, hyBare⟩
  have hDiff : (C \ P).card = 3 := by omega
  rw [hEq]
  simpa [C] using hDiff

#print axioms eight_spoke_terminal_discards_three_bare_low_neighbors

open Classical in
theorem eight_spoke_other_leaf_bare_meets_low_spokes
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    {x p z : Fin 67} (hx : x ∈ H) (hx8 : spokes G H x = 8)
    (hp : p ∈ H) (hxp : Bare G x p)
    (hz : z ∈ H) (hzNe : z ≠ x) (hpz : p ≠ z)
    (hzMissParent : ¬ G.Adj z p)
    (hPure : ∀ y ∉ H, G.Adj z y → Bare G z y) :
    ∃ y ∈ (lows H).filter (Bare G x), Bare G z y := by
  let C := (lows H).filter (Bare G x)
  let M := H.filter (fun v => v ≠ x ∧ ∀ y ∈ C, ¬ G.Adj v y)
  have hClique := noP_highs_missing_eight_low_spokes_form_clique
    hG hNo14 hH hLow hSpokes hAlpha hP hx hx8
  have hpNe : p ≠ x := hxp.1.ne.symm
  have hpMiss : ∀ y ∈ C, ¬ G.Adj p y := by
    intro y hy hpy
    have hxy := (mem_filter.mp hy).2
    exact hxy.2 ⟨p, hxp.1.symm, hpy⟩
  have hpM : p ∈ M := mem_filter.mpr ⟨hp, hpNe, hpMiss⟩
  have hzMiss : ¬ ∀ y ∈ C, ¬ G.Adj z y := by
    intro hzAll
    have hzM : z ∈ M := mem_filter.mpr ⟨hz, hzNe, hzAll⟩
    exact hzMissParent (hClique p hpM z hzM hpz).symm
  push_neg at hzMiss
  obtain ⟨y, hyC, hzy⟩ := hzMiss
  have hyLow : y ∉ H := (mem_sdiff.mp (mem_filter.mp hyC).1).2
  exact ⟨y, hyC, hPure y hyLow hzy⟩

#print axioms eight_spoke_other_leaf_bare_meets_low_spokes

open Classical in
theorem eight_spoke_other_selected_leaf_meets_discarded_spokes
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    {x p z : Fin 67} (hx : x ∈ H) (hx8 : spokes G H x = 8)
    (hp : p ∈ H) (hxp : Bare G x p)
    (hz : z ∈ H) (hzNe : z ≠ x) (hpz : p ≠ z)
    (hzMissParent : ¬ G.Adj z p)
    (hPure : ∀ y ∉ H, G.Adj z y → Bare G z y)
    (hJ : G.IsIndepSet J) (hzJ : z ∈ J) :
    ∃ y ∈ ((lows H).filter (Bare G x) \ (J \ H)), Bare G z y := by
  obtain ⟨y, hyC, hBare⟩ := eight_spoke_other_leaf_bare_meets_low_spokes
    hG hNo14 hH hLow hSpokes hAlpha hP hx hx8 hp hxp hz hzNe hpz
    hzMissParent hPure
  have hyLow : y ∉ H := (mem_sdiff.mp (mem_filter.mp hyC).1).2
  have hyJ : y ∉ J := by
    intro hyJ
    have hne : z ≠ y := by
      intro heq
      subst y
      exact hyLow hz
    exact hJ hzJ hyJ hne hBare.1
  exact ⟨y, mem_sdiff.mpr ⟨hyC, fun hyJH => hyJ (mem_sdiff.mp hyJH).1⟩, hBare⟩

#print axioms eight_spoke_other_selected_leaf_meets_discarded_spokes

end Erdos151.Order67.ThirteenHighThirteen
