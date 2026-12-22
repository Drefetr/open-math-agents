import Order67PrivateGroups
import Order67ManyHighUpperGrades
import Order67LowBareConcentration

/-!
# Thirteen highs at ordinary independence thirteen: initial structure

This starts the `h = 13`, `alpha(G) = 13` branch.  The private-group machinery in
`Order67PrivateGroups` gives exactly the bare-covering statements the branch
needs:

* every outsider of an independent thirteen-set has a bare contact to it;
* an anchor of an independent thirteen-set has at most one outsider whose only
  bare contact to the set is that anchor.

Summing the second statement gives a global lower bound: the thirteen anchors
carry at least `2 * 54 - 13 = 95` bare incidences to the 54 outsiders.  Combined
with the upper-grade envelope `b + spokes <= 18` and the eight-spoke width
count, this is the starting point of the near-spoke analysis.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

open Classical in
private theorem bare_symm_thirteen {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨z, hzx, hzy⟩ => h.2 ⟨z, hzy, hzx⟩⟩

open Classical in
/-- At most one outsider of an independent thirteen-set can have its unique bare
contact at a prescribed anchor. -/
theorem thirteen_thirteen_private_fiber_card_le_one
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    {y : Fin 67} (hy : y ∈ I) :
    ((univ \ I).filter (fun x => Bare G y x ∧ ∀ z ∈ I, z ≠ y → ¬ Bare G z x)).card ≤ 1 := by
  classical
  apply bare_private_card_le_one_of_independent_thirteen hNo14 hI hI13 hy
  · exact Finset.disjoint_left.mpr fun x hxI hxP =>
      (mem_sdiff.mp (mem_filter.mp hxP).1).2 hxI
  · intro x hx
    refine ⟨(mem_filter.mp hx).2.1, ?_⟩
    intro j hj
    exact (mem_filter.mp hx).2.2 j (mem_of_mem_erase hj) (ne_of_mem_erase hj)

#print axioms thirteen_thirteen_private_fiber_card_le_one

open Classical in
/-- The number of outsiders of an independent thirteen-set with exactly one bare
contact to it is at most thirteen. -/
theorem thirteen_thirteen_one_contact_card_le
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    ((univ \ I).filter (fun x => (I.filter (Bare G x)).card = 1)).card ≤ 13 := by
  classical
  let F := (univ \ I).filter (fun x => (I.filter (Bare G x)).card = 1)
  have hSub : F ⊆ univ \ I := filter_subset _ _
  have hcontact : ∀ x ∈ F, ∃ a ∈ I, Bare G a x ∧ ∀ z ∈ I.erase a, ¬ Bare G z x := by
    intro x hx
    have hOne : (I.filter (Bare G x)).card = 1 := (mem_filter.mp hx).2
    obtain ⟨a, ha⟩ := card_eq_one.mp hOne
    have hamem : a ∈ I.filter (Bare G x) := by rw [ha]; simp
    refine ⟨a, (mem_filter.mp hamem).1, bare_symm_thirteen (mem_filter.mp hamem).2, ?_⟩
    intro z hz hzx
    have hzm : z ∈ I.filter (Bare G x) :=
      mem_filter.mpr ⟨mem_of_mem_erase hz, bare_symm_thirteen hzx⟩
    rw [ha] at hzm
    exact (ne_of_mem_erase hz) (mem_singleton.mp hzm)
  have hbound := bare_private_card_le_anchor_subset_of_independent_thirteen
    (G := G) hNo14 hI hI13 (subset_refl I)
    (Finset.disjoint_left.mpr (fun x hxI hxF => (mem_sdiff.mp (hSub hxF)).2 hxI))
    hcontact
  simpa [hI13, F] using hbound

#print axioms thirteen_thirteen_one_contact_card_le

open Classical in
/-- An independent thirteen-set carries at least 95 bare incidences to the
fifty-four outsiders. -/
theorem thirteen_thirteen_bare_sum_ge
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    95 ≤ ∑ y ∈ I, bareDegree G y := by
  classical
  let contacts : Fin 67 → ℕ := fun x => (I.filter (Bare G x)).card
  let F := (univ \ I).filter fun x => contacts x = 1
  have hdisj : Disjoint I (univ \ I) := Finset.disjoint_left.mpr (fun x hxI hxOut =>
    (mem_sdiff.mp hxOut).2 hxI)
  have hsumI : (∑ y ∈ I, bareDegree G y) = ∑ x ∈ univ \ I, contacts x := by
    have hDegree (y : Fin 67) (hy : y ∈ I) :
        bareDegree G y = ((univ \ I).bipartiteAbove (Bare G) y).card := by
      change (univ.filter (Bare G y)).card = _
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_bipartiteAbove]
      constructor
      · rintro hbare
        exact ⟨mem_sdiff.mpr ⟨mem_univ x, fun hxI => hI hy hxI hbare.1.ne hbare.1⟩, hbare⟩
      · rintro ⟨_, hbare⟩
        exact hbare
    calc
      (∑ y ∈ I, bareDegree G y)
          = ∑ y ∈ I, ((univ \ I).bipartiteAbove (Bare G) y).card := sum_congr rfl hDegree
      _ = ∑ x ∈ univ \ I, (I.bipartiteBelow (Bare G) x).card :=
            sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (Bare G)
      _ = ∑ x ∈ univ \ I, contacts x := by
            apply sum_congr rfl
            intro x _
            congr 1
            ext a
            simp [contacts, Bare, and_comm, G.adj_comm]
  have hcover (x : Fin 67) (hx : x ∈ univ \ I) : 1 ≤ contacts x := by
    obtain ⟨a, ha, hbare⟩ := bare_contact_of_independent_thirteen hNo14 hI hI13
      (mem_sdiff.mp hx).2
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, bare_symm_thirteen hbare⟩⟩
  have hFcard : F.card ≤ 13 := by
    have := thirteen_thirteen_one_contact_card_le hNo14 hI hI13
    simpa [F, contacts] using this
  have hSplit : (∑ x ∈ univ \ I, contacts x) =
      (∑ x ∈ F, contacts x) + (∑ x ∈ (univ \ I) \ F, contacts x) := by
    have h := sum_sdiff (f := contacts) (show F ⊆ univ \ I from filter_subset _ _)
    omega
  have hFsum : (∑ x ∈ F, contacts x) = F.card := by
    rw [show (∑ x ∈ F, contacts x) = ∑ _x ∈ F, (1 : ℕ) from
      sum_congr rfl fun x hx => (mem_filter.mp hx).2]
    simp
  have hRest : 2 * ((univ \ I).card - F.card) ≤ ∑ x ∈ (univ \ I) \ F, contacts x := by
    have hEach (x : Fin 67) (hx : x ∈ (univ \ I) \ F) : 2 ≤ contacts x := by
      have hxOut := (mem_sdiff.mp hx).1
      have hxNotF := (mem_sdiff.mp hx).2
      have hpos := hcover x hxOut
      by_contra! hlt
      have hone : contacts x = 1 := by omega
      exact hxNotF (mem_filter.mpr ⟨hxOut, hone⟩)
    have hsum := sum_le_sum (s := (univ \ I) \ F) hEach
    rw [sum_const, smul_eq_mul] at hsum
    have hcard : ((univ \ I) \ F).card = (univ \ I).card - F.card :=
      card_sdiff_of_subset (filter_subset _ _)
    omega
  have hOutCard : (univ \ I).card = 54 := by
    rw [card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin, hI13]
  have hLower : 95 ≤ ∑ x ∈ univ \ I, contacts x := by
    rw [hSplit, hFsum]
    have hle : F.card ≤ (univ \ I).card := card_le_card (filter_subset _ _)
    omega
  omega

#print axioms thirteen_thirteen_bare_sum_ge

open Classical in
/-- Every high has at most eight low bare spokes. -/
theorem thirteen_thirteen_spokes_le_eight
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5) (v : Fin 67) :
    spokes G H v ≤ 8 :=
  bare_low_spokes_le_eight hG hNo14 hLow v

#print axioms thirteen_thirteen_spokes_le_eight

open Classical in
/-- The upper-grade envelope specialised to thirteen highs at independence
thirteen: high bare degrees and low bare spokes add to at most eighteen, and at
least four selected highs in every maximum thirteen-set have exactly eight low
bare spokes. -/
theorem thirteen_thirteen_profile
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 13)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    (∀ v ∈ H, bareDegree G v + spokes G H v ≤ 18) ∧
      6 ≤ (I ∩ H).card ∧
      30 ≤ 2 * H.card +
        ((I ∩ H).filter (fun v => spokes G H v = 8)).card := by
  have henv := Erdos151.Order67.ManyHigh.upper_grade_envelope (G := G) (H := H)
    hG hNo14 (by omega : H.card ≤ 14) hLow hSpokes hAlpha.le
  have hwidth := Erdos151.Order67.ManyHigh.thirteen_high_width_and_eight_spokes
    (G := G) (H := H) hG hNo14 (by omega : H.card ≤ 14) hLow hSpokes hAlpha hI hI13
  refine ⟨henv.2.2.2.2, hwidth.1, ?_⟩
  have hk : 4 ≤ ((I ∩ H).filter (fun v => spokes G H v = 8)).card := hwidth.2.2 (by omega)
  omega

#print axioms thirteen_thirteen_profile

open Classical in
/-- The spoke deficit of a maximum thirteen-set is at most its high width minus
four.  This is the `Delta <= t - 4` cap of the thirteen-high branch. -/
theorem thirteen_thirteen_spoke_deficit_le
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 13)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    Erdos151.Order67.ManyHigh.spokeDeficit G H I ≤ (I ∩ H).card - 4 := by
  classical
  let c : Erdos151.Order67.ManyHigh.Context G H :=
    ⟨hG, hNo14, by omega, hLow, hSpokes⟩
  have hbudget := c.unmarked_budget hI
  change effective G I + Erdos151.Order67.ManyHigh.spokeDeficit G H I ≤
    5 * I.card + 2 * H.card + (I ∩ H).card at hbudget
  have hfloor : 95 ≤ effective G I := effective_floor_at_independent_thirteen hNo14 hI hI13
  have ht : (I ∩ H).card ≤ 13 := (card_le_card inter_subset_left).trans_eq hI13
  omega

#print axioms thirteen_thirteen_spoke_deficit_le

end Erdos151.Order67.ThirteenHighThirteen
