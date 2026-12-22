import Order67ThirteenHighElevenFourIsolation

/-! Grade bounds for the four isolated hubs at independence eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_four_eights_no_bare_degree_eleven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (isolates G H).card = 4) (huH : u ∈ H) : bareDegree G u ≠ 11 := by
  intro hu11
  let B := ManyHigh.bareRow G u
  have hIso := rank_eleven_four_eights_high_isolation c hH hAlpha hMany
  have hB : G.IsIndepSet B := TwelveHighUpper.bare_row_independent u
  have hB11 : B.card = 11 := (TwelveHighUpper.bare_row_card u).trans hu11
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have huU : u ∉ isolates G H := by
    intro h
    have h5 := thirteen_high_eleven_grade_eleven_spokes_le_five c hH hAlpha huH hu11
    have h8 := (mem_filter.mp h).2
    omega
  have hBU : B ∩ isolates G H = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hvB,hvU⟩ := mem_inter.mp hv
    exact hIso v hvU u huH (mem_filter.mp hvB).2.1.symm
  have hEff : 74 ≤ effective G B := effective_floor_at_local_eleven c.fourFree c.no14 hB
    (ordinary_local_of_maximum_independent hB (hB11.trans hAlpha.symm)) hB11
  have hBudget := rank_eleven_isolated_marked_budget c hH hIso hB (mem_sdiff.mpr ⟨huH,huB⟩)
  rw [hMany,hB11,hBU,card_empty,if_neg huU] at hBudget
  omega

open Classical in
theorem rank_eleven_four_eights_grade_eight
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (isolates G H).card = 4) (hu : u ∈ isolates G H) : bareDegree G u = 8 := by
  have hIso := rank_eleven_four_eights_high_isolation c hH hAlpha hMany
  have hZero : H.filter (Bare G u) = ∅ := eq_empty_iff_forall_notMem.mpr (fun v hv =>
    hIso u hu v (mem_filter.mp hv).1 (mem_filter.mp hv).2.1)
  obtain ⟨hh,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) u
  rw [he] at hh
  have h := (mem_filter.mp hu).2
  have h0 : bareContacts G H u = 0 := by simp [bareContacts,hZero]
  omega

#print axioms rank_eleven_four_eights_no_bare_degree_eleven
#print axioms rank_eleven_four_eights_grade_eight

open Classical in
theorem rank_eleven_four_eights_grade_ten_spokes_le_five
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (isolates G H).card = 4) (huH : u ∈ H) (hu10 : bareDegree G u = 10) :
    spokes G H u ≤ 5 := by
  by_contra! h6
  let U := isolates G H
  have hIso := rank_eleven_four_eights_high_isolation c hH hAlpha hMany
  have huU : u ∉ U := fun h => by
    have := rank_eleven_four_eights_grade_eight c hH hAlpha hMany h
    omega
  have hu8 : spokes G H u ≠ 8 := fun h => huU (mem_filter.mpr ⟨huH,h⟩)
  have hu6 : spokes G H u = 6 := by
    have := rank_eleven_non_eight_grade_spoke_le_sixteen c hH hAlpha huH hu8
    omega
  let B := ManyHigh.bareRow G u
  have hB : G.IsIndepSet B := TwelveHighUpper.bare_row_independent u
  have hB10 : B.card = 10 := (TwelveHighUpper.bare_row_card u).trans hu10
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hBU : B ∩ U = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx =>
    hIso x (mem_inter.mp hx).2 u huH (mem_filter.mp (mem_inter.mp hx).1).2.1.symm)
  have hB6 : bareContacts G (B \ H) u = 6 := by
    have he : (B \ H).filter (Bare G u) = (ElevenHighThirteen.lows H).filter (Bare G u) := by
      ext x
      simp [B,ManyHigh.bareRow,ElevenHighThirteen.lows]
      tauto
    change ((B \ H).filter (Bare G u)).card = 6
    rw [he]
    exact hu6
  have hNotLocal : ¬ OrdinaryLocal G B := by
    intro hl
    have hF : 63 ≤ effective G B := effective_floor_at_local_ten c.fourFree c.no14 hB hl hB10
    have h := rank_eleven_isolated_marked_budget c hH hIso hB (mem_sdiff.mpr ⟨huH,huB⟩)
    change effective G B + bareContacts G (B \ H) u + sevenDeficit G H B + 2 * U.card ≤
      5 * B.card + 26 + 3 * (B ∩ U).card + (if u ∈ U then 2 else 0) at h
    rw [hB10,hB6,hBU,card_empty,show U.card = 4 from hMany,if_neg huU] at h
    omega
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hB hNotLocal
  have hn : J.card = 11 := by rw [hStep.size,hB10]
  have hChain : EnlargementChain B J 1 := .step hStep.size hStep.lost (.refl J)
  obtain ⟨_,hLost,hGain⟩ := enlargement_chain_bounds hChain
  have hDrop := TwelveHighUpper.low_contacts_drop_at_most_one (H := H) u hStep
  have hr5 : 5 ≤ bareContacts G (J \ H) u := by omega
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hk : (J ∩ U).card ≤ 2 := by
    have hSub : J ∩ U ⊆ J \ B := by
      intro x hx
      obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
      exact mem_sdiff.mpr ⟨hxJ,fun h => by
        have hh : x ∈ B ∩ U := mem_inter.mpr ⟨h,hxU⟩
        rw [hBU] at hh
        exact notMem_empty _ hh⟩
    exact (card_le_card hSub).trans hGain
  have hF : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hn.trans hAlpha.symm)) hn
  have h := rank_eleven_isolated_marked_budget c hH hIso hJ (mem_sdiff.mpr ⟨huH,huJ⟩)
  change effective G J + bareContacts G (J \ H) u + sevenDeficit G H J + 2 * U.card ≤
    5 * J.card + 26 + 3 * (J ∩ U).card + (if u ∈ U then 2 else 0) at h
  rw [hn,show U.card = 4 from hMany,if_neg huU] at h
  have hd0 : sevenDeficit G H J = 0 := by omega
  have hGrade (x : Fin 67) (hx : x ∈ J ∩ H) : bareDegree G x ≤ 9 := by
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
    by_cases hxU : x ∈ U
    · exact (rank_eleven_four_eights_grade_eight c hH hAlpha hMany hxU).le.trans (by decide)
    · have hx8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
      have hb := rank_eleven_non_eight_grade_spoke_le_sixteen c hH hAlpha hxH hx8
      have hd := single_le_sum (s := J ∩ H) (f := fun y => 7 - spokes G H y)
        (fun _ _ => Nat.zero_le _) hx
      change 7 - spokes G H x ≤ sevenDeficit G H J at hd
      omega
  have hT := sum_le_sum (s := J ∩ H) (g := fun _ => 9) hGrade
  have hL := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hT hL
  have hCards := card_sdiff_add_card_inter J H
  have hR : bareContacts G (J \ H) u ≤ (J \ H).card := card_le_card (filter_subset _ _)
  have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  rw [sdiff_inter_self_left] at hSum
  have hC : 9 ≤ bareContacts G J u := by
    have hSub : B ∩ J ⊆ J.filter (Bare G u) := fun x hx =>
      mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
    have hh := card_le_card hSub
    have hPart := card_sdiff_add_card_inter B J
    change (B ∩ J).card ≤ bareContacts G J u at hh
    omega
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  omega

#print axioms rank_eleven_four_eights_grade_ten_spokes_le_five
end Erdos151.Order67
