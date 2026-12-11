import Order67ThirteenHighElevenThreeGradeEleven
import Order67ThirteenHighElevenIsolatedRawDeficit

/-! Grade ten has at most five spokes in the three-isolate case. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_three_eights_grade_ten_spokes_le_five
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (isolates G H).card = 3) (huH : u ∈ H) (hu10 : bareDegree G u = 10) :
    spokes G H u ≤ 5 := by
  by_contra! h6
  let U := isolates G H
  have hIso := rank_eleven_three_eights_high_isolation c hH hAlpha hMany
  have huU : u ∉ U := fun h => by
    have := rank_eleven_isolated_high_grade_eight hIso h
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
    rw [hB10,hB6,hBU,card_empty,show U.card = 3 from hMany,if_neg huU] at h
    have hBound := rank_eleven_isolated_raw_deficit_cap (I := B) c hH hAlpha hIso
    have hWidth := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hWidth
    have hBAll : bareContacts G B u = 10 := by
      change (B.filter (Bare G u)).card = 10
      have he : B.filter (Bare G u) = B := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
      rw [he,hB10]
    have hEx := single_le_sum (s := univ \ B) (f := fun x => bareContacts G B x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huB⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hB
    change (∑ x ∈ B, bareDegree G x) = effective G B + _ at hRaw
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
  rw [hn,show U.card = 3 from hMany,if_neg huU] at h
  have hBound := rank_eleven_isolated_raw_deficit_cap (I := J) c hH hAlpha hIso
  change (∑ x ∈ J, bareDegree G x) + (J ∩ U).card ≤
    5 * J.card + 4 * (J ∩ H).card + sevenDeficit G H J at hBound
  have hCards := card_sdiff_add_card_inter J H
  have hR : bareContacts G (J \ H) u ≤ (J \ H).card := card_le_card (filter_subset _ _)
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

#print axioms rank_eleven_three_eights_grade_ten_spokes_le_five
end Erdos151.Order67
