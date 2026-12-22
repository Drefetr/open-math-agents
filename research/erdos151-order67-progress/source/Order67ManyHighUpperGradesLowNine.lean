import Order67ManyHighUpperGrades
import Order67ResidualDensity

/-! Missed highs at a low independent nine-set. -/
namespace Erdos151.Order67.ManyHigh

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective step_high_bound)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
noncomputable def missedHighs (G : SimpleGraph (Fin 67)) (H J : Finset (Fin 67)) :
    Finset (Fin 67) := H.filter fun v => ∀ x ∈ J, ¬ G.Adj v x

open Classical in
private theorem independent_triple_of_nine (hG : G.CliqueFree 4)
    {W : Finset (Fin 67)} (hSize : 9 ≤ W.card) :
    ∃ T ⊆ W, G.IsIndepSet T ∧ T.card = 3 := by
  by_contra hAbsent
  have hTri : (Gᶜ).CliqueFreeOn (W : Finset (Fin 67)) 3 := by
    intro T hSub hCl
    exact hAbsent ⟨T, coe_subset.mp hSub,
      by simpa only [isClique_compl] using hCl.1, hCl.2⟩
  have hSmall := card_le_eight_of_triangle_free_on (G := Gᶜ) ramseyThreeFourOnNine
    (by simpa using hG) hTri
  omega

open Classical in
private theorem Context.grade_thirteen_on_missed_triple (c : Context G H)
    (hAlpha : G.indepNum ≤ 13) {J T : Finset (Fin 67)} (hJ : G.IsIndepSet J)
    (hJ9 : J.card = 9) (hJL : J ⊆ lows H) (hT : G.IsIndepSet T) (hT3 : T.card = 3)
    (hTM : T ⊆ missedHighs G H J) : ∀ v ∈ T, bareDegree G v = 13 := by
  let I := J ∪ T
  have hTH : T ⊆ H := hTM.trans (filter_subset _ _)
  have hDis : Disjoint J T := disjoint_left.mpr fun v hvJ hvT =>
    (mem_sdiff.mp (hJL hvJ)).2 (hTH hvT)
  have hI : G.IsIndepSet I := by
    intro x hx y hy hne hxy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hJ hx hy hne hxy
    · exact (mem_filter.mp (hTM hy)).2 x hx hxy.symm
    · exact (mem_filter.mp (hTM hx)).2 y hy hxy
    · exact hT hx hy hne hxy
  have hI12 : I.card = 12 := by rw [show I = J ∪ T from rfl, card_union_of_disjoint hDis, hJ9, hT3]
  have hCut : I ∩ H = T := by
    ext v
    constructor
    · intro hv
      obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
      exact (mem_union.mp hvI).resolve_left (fun hvJ => (mem_sdiff.mp (hJL hvJ)).2 hvH)
    · exact fun hv => mem_inter.mpr ⟨mem_union_right _ hv, hTH hv⟩
  have hLocal : OrdinaryLocal G I := by
    by_contra hNo
    obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hI hNo
    have hK13 : K.card = 13 := hStep.size.trans (by rw [hI12])
    have hWidth := step_high_bound (H := H) hStep
    have hMin := (c.thirteen_high_width_and_eight_spokes hAlpha hK hK13).1
    rw [hCut, hT3] at hWidth
    omega
  have hFloor : 84 ≤ effective G I :=
    effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal hI12
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hUpper := c.raw_partition_bound I
  have hPart := card_sdiff_add_card_inter I H
  rw [hCut] at hUpper hPart
  intro v hv
  have hCap (x : Fin 67) (_ : x ∈ T) : bareDegree G x ≤ 13 :=
    (bare_degree_le_independence_number G x).trans hAlpha
  by_contra hNe
  have hLt := sum_lt_sum (s := T) hCap ⟨v, hv, lt_of_le_of_ne (hCap v hv) hNe⟩
  rw [sum_const, smul_eq_mul, hT3] at hLt
  omega

open Classical in
theorem Context.low_nine_misses_at_most_eight (c : Context G H) (hAlpha : G.indepNum ≤ 13)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ9 : J.card = 9) (hJL : J ⊆ lows H) :
    (missedHighs G H J).card ≤ 8 := by
  let W := missedHighs G H J
  by_contra! hBig
  change 8 < W.card at hBig
  obtain ⟨T, hTW, hT, hT3⟩ := independent_triple_of_nine c.fourFree (W := W) (by omega)
  obtain ⟨u, huT⟩ := card_pos.mp (show 0 < T.card by omega)
  have huH : u ∈ H := (mem_filter.mp (hTW huT)).1
  have hu13 := c.grade_thirteen_on_missed_triple hAlpha hJ hJ9 hJL hT hT3 hTW u huT
  let A := H.filter (Bare G u)
  have hAH : A ⊆ H := filter_subset _ _
  have hWH : W ⊆ H := filter_subset _ _
  have hA8 : 8 ≤ A.card := by
    have hSpoke := c.grade_thirteen_spokes_le_five huH hu13
    obtain ⟨hSum, hCut⟩ := bare_row_cut (G := G) (H := H) u
    change _ = A.card at hCut
    omega
  have hSmall := card_sdiff_of_subset hWH
  have hHigh := c.highCount
  have hLoss : (A \ W).card ≤ (H \ W).card :=
    card_le_card fun x hx => mem_sdiff.mpr ⟨hAH (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  have hPart := card_sdiff_add_card_inter A W
  obtain ⟨U, hUAW, hU3⟩ := exists_subset_card_eq (show 3 ≤ (A ∩ W).card by omega)
  have hUA : U ⊆ A := hUAW.trans inter_subset_left
  have hUW : U ⊆ W := hUAW.trans inter_subset_right
  have hAInd : G.IsIndepSet A := bareNeighbors_independent G H u
  have hU := hAInd.mono (coe_subset.mpr hUA)
  obtain ⟨v, hvU⟩ := card_pos.mp (show 0 < U.card by omega)
  have hv13 := c.grade_thirteen_on_missed_triple hAlpha hJ hJ9 hJL hU hU3 hUW v hvU
  have huv := (mem_filter.mp (hUA hvU)).2.1
  have hGradeInd := c.grade_thirteen_highs_independent
  exact hGradeInd (mem_filter.mpr ⟨huH, hu13⟩)
    (mem_filter.mpr ⟨hAH (hUA hvU), hv13⟩) huv.ne huv

theorem low_nine_misses_at_most_eight (hFourFree : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hHigh : H.card ≤ 14)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hAlpha : G.indepNum ≤ 13) {J : Finset (Fin 67)}
    (hJ : G.IsIndepSet J) (hJ9 : J.card = 9) (hJL : J ⊆ lows H) :
    (missedHighs G H J).card ≤ 8 :=
  (⟨hFourFree, hNo14, hHigh, hLow, hSpokes⟩ : Context G H).low_nine_misses_at_most_eight
    hAlpha hJ hJ9 hJL

#print axioms low_nine_misses_at_most_eight

end Erdos151.Order67.ManyHigh
