import Order67ManyHighUpperGrades
import Order67TwelveHighUpperInitial

/-!
# Thirteen highs at independence thirteen: the two upper grade bounds

At `H.card = 13` and `alpha(G) <= 13`:

* a bare-degree-thirteen high has at most four low bare spokes;
* a bare-degree-twelve high has at most five low bare spokes.

The first bound comes from the marked budget at the vertex's full bare
thirteen-neighbourhood, together with the raw bare-sum lower bound and the
upper-grade envelope `b + spokes <= 18`.  The second excludes the six-spoke case
by the same budget at the bare twelve-neighbourhood: if that set is local the
marked and raw bounds already disagree, and if it enlarges then the marked
budget at the resulting maximum thirteen-set is exceeded by the retained six
low spokes.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- A grade-thirteen high has at most four low bare spokes. -/
theorem thirteen_thirteen_grade_thirteen_spokes_le_four
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum ≤ 13)
    {u : Fin 67} (hu : u ∈ H) (hu13 : bareDegree G u = 13) :
    spokes G H u ≤ 4 := by
  classical
  let c : Erdos151.Order67.ManyHigh.Context G H := ⟨hG, hNo14, by omega, hLow, hSpokes⟩
  let I := bareRow G u
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ u
  have hI13 : I.card = 13 := by
    change (univ.filter (Bare G u)).card = 13
    simpa [bareDegree] using hu13
  have hFloor : 95 ≤ effective G I := effective_floor_at_independent_thirteen hNo14 hI hI13
  obtain ⟨hMark, hRaw⟩ := c.bare_chain_budgets (I := I) hu hI (.refl I) (by omega)
  change effective G I + (spokes G H u - 0) + spokeDeficit G H I +
    markedShortage G H I u ≤ 5 * I.card + 2 * H.card + (I ∩ H).card at hMark
  change effective G I + (bareDegree G u - 0 - 2) ≤
    ∑ v ∈ I, bareDegree G v at hRaw
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (I ∩ H).card + spokes G H u = bareDegree G u at hCut
  let Δ := spokeDeficit G H I
  have hB : 106 ≤ ∑ v ∈ I, bareDegree G v := by omega
  have hSplit := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hLowSum : (∑ v ∈ I \ H, bareDegree G v) ≤ 5 * (I \ H).card := by
    simpa [Nat.mul_comm] using
      sum_le_sum (s := I \ H) (fun v hv => hLow v (mem_sdiff.mp hv).2)
  have hHighSum : (∑ v ∈ I ∩ H, bareDegree G v) ≤ 10 * (I ∩ H).card + Δ := by
    have hEach (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 10 + (8 - spokes G H v) := by
      have := c.grade_add_spokes_le_eighteen hAlpha (mem_inter.mp hv).2
      omega
    have hsum := sum_le_sum (s := I ∩ H) hEach
    rw [sum_add_distrib, sum_const, smul_eq_mul] at hsum
    change _ ≤ (I ∩ H).card * 10 + Δ at hsum
    omega
  have hCardIH : (I ∩ H).card = 13 - spokes G H u := by omega
  have hCardL : (I \ H).card = spokes G H u := by
    have := card_sdiff_add_card_inter I H
    omega
  have hB2 : (∑ v ∈ I, bareDegree G v) ≤ 130 - 5 * spokes G H u + Δ := by omega
  have hDeltaLower : 5 * spokes G H u - 24 ≤ Δ := by omega
  have hDeltaUpper : Δ ≤ 9 - 2 * spokes G H u := by omega
  omega

#print axioms thirteen_thirteen_grade_thirteen_spokes_le_four

open Classical in
/-- A grade-twelve high has at most five low bare spokes. -/
theorem thirteen_thirteen_grade_twelve_spokes_le_five
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum ≤ 13)
    {u : Fin 67} (hu : u ∈ H) (hu12 : bareDegree G u = 12) :
    spokes G H u ≤ 5 := by
  classical
  by_contra! hBig
  let c : Erdos151.Order67.ManyHigh.Context G H := ⟨hG, hNo14, by omega, hLow, hSpokes⟩
  have hc6 : spokes G H u = 6 := by
    have := c.grade_twelve_spokes_le_six hAlpha hu hu12
    omega
  let I := bareRow G u
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ u
  have hI12 : I.card = 12 := by
    change (univ.filter (Bare G u)).card = 12
    simpa [bareDegree] using hu12
  have huI : u ∉ I := fun h => (mem_filter.mp h).2.1.ne rfl
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (I ∩ H).card + spokes G H u = bareDegree G u at hCut
  have hWidth6 : (I ∩ H).card = 6 := by omega
  have hLowI : bareContacts G (I \ H) u = 6 := by
    have hEq : I \ H = (lows H).filter (Bare G u) := by
      ext v
      simp [I, bareRow, lows, and_comm]
    rw [hEq]
    have hdouble : ((lows H).filter (Bare G u)).filter (Bare G u) =
        (lows H).filter (Bare G u) :=
      filter_eq_self.mpr (fun v hv => (mem_filter.mp hv).2)
    change (((lows H).filter (Bare G u)).filter (Bare G u)).card = 6
    rw [hdouble]
    simpa [bareContacts, spokes] using hc6
  by_cases hLocal : OrdinaryLocal G I
  · have hFloor : 84 ≤ effective G I :=
      effective_floor_at_local_twelve hG hNo14 hI hLocal hI12
    have hMark := c.marked_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
    change effective G I + bareContacts G (I \ H) u + spokeDeficit G H I +
      markedShortage G H I u ≤ 5 * I.card + 2 * H.card + (I ∩ H).card at hMark
    let Δ := spokeDeficit G H I
    have hB : 94 ≤ ∑ v ∈ I, bareDegree G v := by
      have hRaw := bareDegree_sum_eq_effective_add_excess hI
      change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
      have hCharge := single_le_sum (s := univ \ I)
        (f := fun v => bareContacts G I v - 2) (fun _ _ => Nat.zero_le _)
        (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
      have hAll : bareContacts G I u = 12 := by
        change (I.filter (Bare G u)).card = 12
        have hself : I.filter (Bare G u) = I :=
          filter_eq_self.mpr (fun v hv => (mem_filter.mp hv).2)
        rw [hself, hI12]
      omega
    have hSplit := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
    rw [sdiff_inter_self_left] at hSplit
    have hLowSum : (∑ v ∈ I \ H, bareDegree G v) ≤ 5 * (I \ H).card := by
      simpa [Nat.mul_comm] using
        sum_le_sum (s := I \ H) (fun v hv => hLow v (mem_sdiff.mp hv).2)
    have hHighSum : (∑ v ∈ I ∩ H, bareDegree G v) ≤ 10 * (I ∩ H).card + Δ := by
      have hEach (v : Fin 67) (hv : v ∈ I ∩ H) :
          bareDegree G v ≤ 10 + (8 - spokes G H v) := by
        have := c.grade_add_spokes_le_eighteen hAlpha (mem_inter.mp hv).2
        omega
      have hsum := sum_le_sum (s := I ∩ H) hEach
      rw [sum_add_distrib, sum_const, smul_eq_mul] at hsum
      change _ ≤ (I ∩ H).card * 10 + Δ at hsum
      omega
    have hCardL : (I \ H).card = 6 := by
      have := card_sdiff_add_card_inter I H
      omega
    omega
  · obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hI hLocal
    have hK13 : K.card = 13 := by rw [hStep.size, hI12]
    have hChain : EnlargementChain I K 1 := .step hStep.size hStep.lost (.refl K)
    obtain ⟨hMarkK, _⟩ := c.bare_chain_budgets (I := K) hu hK hChain (by omega)
    change effective G K + (spokes G H u - 1) + spokeDeficit G H K +
      markedShortage G H K u ≤ 5 * K.card + 2 * H.card + (K ∩ H).card at hMarkK
    have hFloorK : 95 ≤ effective G K :=
      effective_floor_at_independent_thirteen hNo14 hK hK13
    have hWidthK := enlargement_chain_high_count (H := H) hChain
    omega

#print axioms thirteen_thirteen_grade_twelve_spokes_le_five


end Erdos151.Order67.ThirteenHighThirteen
