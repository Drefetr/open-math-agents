import Order67ThirteenHighElevenOneStarCap
import Order67HighTerminals

/-! Two independent residual highs cannot include a grade-eleven high with three or four spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_one_eight_small_star_no_eleven_residual_pair
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hp3 : spokes G H p ≤ 3)
    (hq : q ∈ (H \ insert p (isolates G H)) \ H.filter (Bare G p))
    (hw : w ∈ (H \ insert p (isolates G H)) \ H.filter (Bare G p))
    (hqw : q ≠ w) (hMiss : ¬ G.Adj q w)
    (hq11 : bareDegree G q = 11) (hq3 : 3 ≤ spokes G H q) : False := by
  let U := isolates G H
  let S := H.filter (Bare G p)
  let W := (H \ insert p U) \ S
  let B := bareRow G q
  let R := B ∩ H
  let T := R \ S
  obtain ⟨_,_,_,hW,_,hAdj⟩ := rank_eleven_one_eight_grade_eleven_high_split c hH hAlpha hOne hp hp11
  change W.card = spokes G H p at hW
  have hqH := (mem_sdiff.mp (mem_sdiff.mp hq).1).1
  have hq4 := rank_eleven_one_eight_grade_eleven_spokes_le_four c hH hAlpha hOne hqH hq11
  have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
  have hpq : p ≠ q := fun e => (mem_sdiff.mp (mem_sdiff.mp hq).1).2 (mem_insert.mpr (Or.inl e.symm))
  have hpB : p ∉ B := fun h => (mem_sdiff.mp hq).2 ((hAdj q hqH).mp (mem_filter.mp h).2.1.symm)
  have hqB : q ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hwB : w ∉ B := fun h => hMiss (mem_filter.mp h).2.1
  have hT : T ⊆ (W.erase q).erase w := by
    intro x hx
    obtain ⟨hxR,hxS⟩ := mem_sdiff.mp hx
    obtain ⟨hxB,hxH⟩ := mem_inter.mp hxR
    have hxU : x ∉ U := fun h => hIso x h q hqH (mem_filter.mp hxB).2.1.symm
    have hxp : x ≠ p := fun e => hpB (e ▸ hxB)
    have hxW : x ∈ W := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxH,
      fun h => (mem_insert.mp h).elim hxp hxU⟩,hxS⟩
    exact mem_erase.mpr ⟨fun e => hwB (e ▸ hxB),
      mem_erase.mpr ⟨fun e => hqB (e ▸ hxB),hxW⟩⟩
  have hT1 := card_le_card hT
  rw [card_erase_of_mem (mem_erase.mpr ⟨hqw.symm,hw⟩),card_erase_of_mem hq,hW] at hT1
  have hTle : T.card ≤ 1 := by omega
  have hB := TwelveHighUpper.bare_row_independent (G := G) q
  have hB11 : B.card = 11 := (TwelveHighUpper.bare_row_card q).trans hq11
  have hRcard : R.card + spokes G H q = 11 := by
    have h := (bare_row_cut (G := G) (H := H) q).1
    change R.card + spokes G H q = bareDegree G q at h
    omega
  have hCut := card_sdiff_add_card_inter R S
  change T.card + (R ∩ S).card = R.card at hCut
  have hLow := sum_le_sum (s := B \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  have hStar := sum_le_sum (s := R ∩ S) (g := fun _ => 9) (fun x hx =>
    rank_eleven_one_eight_star_grade_cap c hH hAlpha hOne hp hp11 (mem_inter.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLow hStar
  have hCards := card_sdiff_add_card_inter B H
  change (B \ H).card + R.card = B.card at hCards
  have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : B ∩ H ⊆ B)
  rw [sdiff_inter_self_left] at hSum
  change _ + (∑ x ∈ R, bareDegree G x) = _ at hSum
  have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : R ∩ S ⊆ R)
  rw [sdiff_inter_self_left] at hSplit
  change (∑ x ∈ T, bareDegree G x) + _ = _ at hSplit
  have hPr : (R ∩ S).card ≤ bareContacts G B p := card_le_card (fun x hx =>
    mem_filter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1,(mem_filter.mp (mem_inter.mp hx).2).2⟩)
  have hQr : bareContacts G B q = 11 := by
    unfold bareContacts
    have he : B.filter (Bare G q) = B := filter_eq_self.mpr fun x hx => (mem_filter.mp hx).2
    rw [he,hB11]
  have hBoth : ({q,p} : Finset (Fin 67)) ⊆ univ \ B :=
    insert_subset (mem_sdiff.mpr ⟨mem_univ _,hqB⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,hpB⟩))
  have hEx := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G B x - 2)
    hBoth (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using Ne.symm hpq),sum_singleton,hQr] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  change (∑ x ∈ B, bareDegree G x) = effective G B + (∑ x ∈ univ \ B, (bareContacts G B x - 2)) at hRaw
  have hf : 74 ≤ effective G B := effective_floor_at_local_eleven c.fourFree c.no14 hB
    (ordinary_local_of_maximum_independent hB (hB11.trans hAlpha.symm)) hB11
  by_cases hq3e : spokes G H q = 3
  · have hTgood (x : Fin 67) (hx : x ∈ T) : bareDegree G x ≤ 9 := by
      obtain ⟨hxB,hxH⟩ := mem_inter.mp (mem_sdiff.mp hx).1
      have hqx := (mem_filter.mp hxB).2
      let N := H \ U
      have hN (z : Fin 67) (hzH : z ∈ H) : N.filter (Bare G z) = H.filter (Bare G z) := by
        ext t
        simp only [N,mem_filter,mem_sdiff]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
          ⟨⟨h.1,fun he => hIso t he z hzH h.2.1.symm⟩,h.2⟩⟩
      have hDis := disjoint_bare_neighbor_filters_of_adj (U := N) hqx.1
      have hSize := card_le_card (union_subset (filter_subset (Bare G q) N) (filter_subset (Bare G x) N))
      rw [card_union_of_disjoint hDis,hN q hqH,hN x hxH] at hSize
      have hN12 : N.card = 12 := by
        change (H \ U).card = 12
        rw [card_sdiff_of_subset isolates_subset,hH,show U.card = 1 from hOne]
      rw [hN12] at hSize
      have hRq : H.filter (Bare G q) = R := by ext z; simp [R,B,bareRow,and_comm]
      have hBound : bareContacts G H x ≤ 4 := by
        rw [hRq] at hSize
        change R.card + bareContacts G H x ≤ 12 at hSize
        omega
      have hCap := (bare_degree_le_independence_number G x).trans_eq hAlpha
      obtain ⟨he,he'⟩ := bare_row_cut (G := G) (H := H) x
      rw [he'] at he
      by_contra! h
      rcases (show bareDegree G x = 10 ∨ bareDegree G x = 11 by omega) with h10 | h11
      · have h6 := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hxH h10
        have hxq : Bare G x q := ⟨hqx.1.symm,fun ⟨z,hxz,hzq⟩ => hqx.2 ⟨z,hzq,hxz⟩⟩
        exact rank_eleven_one_eight_ten_six_no_eleven_peer c hH hAlpha hOne hxH h10
          (by omega) hqH hq11 hq4 hxq
      · have h4 := rank_eleven_one_eight_grade_eleven_spokes_le_four c hH hAlpha hOne hxH h11
        omega
    have hUp := sum_le_sum (s := T) (g := fun _ => 9) hTgood
    rw [sum_const,smul_eq_mul] at hUp
    omega
  · have hUp := sum_le_sum (s := T) (g := fun _ => 11)
      (fun x _ => (bare_degree_le_independence_number G x).trans_eq hAlpha)
    rw [sum_const,smul_eq_mul] at hUp
    omega

#print axioms rank_eleven_one_eight_small_star_no_eleven_residual_pair
end Erdos151.Order67
