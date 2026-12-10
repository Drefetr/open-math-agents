import Order67PEmptyFiveMixedEOneTopology

/-! The exceptional isolate must meet each other leaf's discarded low set. -/
namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open Classical

/-- At each e=1 mixed-leaf terminal, the exceptional grade-eight hub is
selected and has a bare contact with one of the three discarded low spokes. -/
theorem noP_five_mixed_one_exceptional_meets_discarded
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 5)
    (hMixed : ∃ u ∈ H.filter (fun y => spokes G H y = 8),
      ∃ p ∈ H \ (H.filter (fun y => spokes G H y = 8)), Bare G u p)
    (hExceptional : ((H.filter fun y => spokes G H y = 8).filter
      (fun y => bareDegree G y = 8)).card = 1)
    {u p : Fin 67} (hu : u ∈ H.filter (fun y => spokes G H y = 8))
    (hp : p ∈ H \ (H.filter (fun y => spokes G H y = 8))) (hEdge : Bare G u p) :
    ∃ (J : Finset (Fin 67)) (z x : Fin 67),
      G.IsIndepSet J ∧ OrdinaryLocal G J ∧ p ∈ J ∧ z ∈ J ∧
      J.card = 12 ∧ (J ∩ H).card = 7 ∧
      (J ∩ (H.filter fun y => spokes G H y = 8)).card = 4 ∧
      x ∈ (lows H).filter (Bare G u) \ J ∧ Bare G z x := by
  let U := H.filter fun y => spokes G H y = 8
  have huH := (mem_filter.mp hu).1
  have hu8 := (mem_filter.mp hu).2
  have hpH := (mem_sdiff.mp hp).1
  have hpNot8 : spokes G H p ≠ 8 := by
    intro hp8
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hpH, hp8⟩)
  obtain ⟨z, hzU, hz8, hzZero, _, _⟩ :=
    noP_five_mixed_one_exceptional_topology hG hNo14 hH hLow hSpokes hAlpha hP
      hCount hMixed hExceptional
  have huPos : 0 < bareContacts G H u := by
    have hpEdge : p ∈ H.filter (Bare G u) := mem_filter.mpr ⟨hpH, hEdge⟩
    have hpos : 0 < (H.filter (Bare G u)).card := card_pos.mpr ⟨p, hpEdge⟩
    simpa [bareContacts] using hpos
  have huz : u ≠ z := by
    intro heq
    subst z
    omega
  obtain ⟨J, hJ, hLocal, hpJ, huNotJ, hJ12, hWidth, hK4, hKeep⟩ :=
    noP_five_mixed_one_exceptional_terminal_keeps_other_U
      hG hNo14 hH hLow hSpokes hAlpha hP hCount hExceptional hu hp hEdge
  have hzJ : z ∈ J := hKeep z hzU huz.symm
  let C := (lows H).filter (Bare G u)
  have hpMiss (x : Fin 67) (hx : x ∈ C) : ¬ G.Adj p x := by
    intro hpx
    exact hEdge.2 ⟨x, (mem_filter.mp hx).2.1.symm, hpx.symm⟩
  have hClique := noP_highs_missing_eight_low_spokes_form_clique
    hG hNo14 hH hLow hSpokes hAlpha hP huH hu8
  have hzTouches : ∃ x ∈ C, G.Adj z x := by
    by_contra hNo
    have hzMiss (x : Fin 67) (hx : x ∈ C) : ¬ G.Adj z x := by
      intro hzx
      exact hNo ⟨x, hx, hzx⟩
    let M := H.filter fun v => v ≠ u ∧ ∀ x ∈ C, ¬ G.Adj v x
    have hpM : p ∈ M := mem_filter.mpr ⟨hpH, by
      refine ⟨?_, hpMiss⟩
      intro hEq
      subst p
      exact hpNot8 hu8⟩
    have hzM : z ∈ M := mem_filter.mpr ⟨(mem_filter.mp hzU).1, by
      refine ⟨?_, hzMiss⟩
      intro hEq
      subst z
      exact huz rfl⟩
    have hpNez : p ≠ z := by
      intro heq
      subst p
      exact hpNot8 (mem_filter.mp hzU).2
    have hpz := hClique p hpM z hzM hpNez
    exact hJ hpJ hzJ hpNez hpz
  obtain ⟨x, hxC, hzx⟩ := hzTouches
  have hxLow : x ∉ H := (mem_sdiff.mp (mem_filter.mp hxC).1).2
  have hxNotJ : x ∉ J := by
    intro hxJ
    have hxNez : x ≠ z := by
      intro heq
      subst x
      exact hxLow (mem_filter.mp hzU).1
    exact hJ hxJ hzJ hxNez hzx.symm
  have hzxBare := noP_eight_spoke_low_purity hG hNo14 hH hLow hSpokes
    hAlpha hP z (mem_filter.mp hzU).1 (mem_filter.mp hzU).2 x hxLow hzx
  exact ⟨J, z, x, hJ, hLocal, hpJ, hzJ, hJ12, hWidth, hK4,
    mem_sdiff.mpr ⟨hxC, hxNotJ⟩, hzxBare⟩

#print axioms noP_five_mixed_one_exceptional_meets_discarded
end Erdos151.Order67.ThirteenHighThirteen
