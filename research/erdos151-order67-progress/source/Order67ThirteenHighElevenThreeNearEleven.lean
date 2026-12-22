import Order67ThirteenHighElevenThreeNineSixPure

/-! Exact six-high near terminal at an isolated eight-spoke root. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective lows)

open Classical in
theorem rank_eleven_three_eights_near_eleven_pure
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hThree : (isolates G H).card = 3) (hu : u ∈ isolates G H)
    (hJ : G.IsIndepSet J) (hn : J.card = 11)
    (ht : (J ∩ H).card ≤ 6) (hr : 5 ≤ bareContacts G (J \ H) u) :
    (J ∩ H).card = 6 ∧ bareContacts G (J \ H) u = 5 ∧
      ∀ x ∈ J ∩ H, ∀ y, G.Adj x y → Bare G x y := by
  let U := isolates G H
  let S := J ∩ H
  let V := J ∩ U
  let P := S.filter fun x => bareDegree G x = 10
  let d := fun x : Fin 67 => 7 - spokes G H x
  let δ := sevenDeficit G H J
  let B := ∑ x ∈ J, bareDegree G x
  have huH := isolates_subset hu
  have huJ : u ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hV : V.card ≤ 2 := by
    have hSub : V ⊆ U.erase u := fun x hx =>
      mem_erase.mpr ⟨fun h => huJ (h ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
    have hp := card_le_card hSub
    rw [card_erase_of_mem hu,show U.card = 3 from hThree] at hp
    exact hp
  have hIso := rank_eleven_three_eights_high_isolation c hH hAlpha hThree
  have hEff : 74 ≤ effective G J :=
    effective_floor_at_local_eleven c.fourFree c.no14 hJ (ordinary_local_of_maximum_independent hJ (hn.trans hAlpha.symm)) hn
  have hMark := rank_eleven_isolated_marked_budget c hH hIso hJ (mem_sdiff.mpr ⟨huH,huJ⟩)
  change effective G J + bareContacts G (J \ H) u + δ + 2 * U.card ≤
    5 * J.card + 26 + 3 * V.card + (if u ∈ U then 2 else 0) at hMark
  rw [show U.card = 3 from hThree,if_pos hu] at hMark
  have hRaw := rank_eleven_three_eights_raw_eight_deficit (I := J) c hH hAlpha hThree
  change B + P.card ≤ 5 * J.card + 3 * S.card + δ at hRaw
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  have hRet := card_le_card (filter_subset_filter (Bare G u) (sdiff_subset : J \ H ⊆ J))
  change bareContacts G (J \ H) u ≤ bareContacts G J u at hRet
  have hEq := bareDegree_sum_eq_effective_add_excess hJ
  change B = effective G J + _ at hEq
  change S.card ≤ 6 at ht
  have ht6 : S.card = 6 := by omega
  have hδ : δ = 4 := by omega
  have hB : B = 77 := by omega
  have hP : P.card = 0 := by omega
  have hV2 : V.card = 2 := by omega
  have hr5 : bareContacts G (J \ H) u = 5 := by omega
  have hNoTen (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≠ 10 := by
    intro h
    have hm : x ∈ P := mem_filter.mpr ⟨hx,h⟩
    rw [card_eq_zero.mp hP] at hm
    exact notMem_empty _ hm
  have hPoint (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 8 + d x := by
    have hp := rank_eleven_three_eights_pointwise_eight_deficit c hH hAlpha hThree (mem_inter.mp hx).2
    simp only [if_neg (hNoTen x hx),add_zero] at hp
    exact hp
  have hHi : 52 ≤ ∑ x ∈ S, bareDegree G x := by
    have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const,smul_eq_mul] at hLo
    have hPart := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
    rw [sdiff_inter_self_left] at hPart
    change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hPart
    have hCards := card_sdiff_add_card_inter J H
    change (J \ H).card + S.card = J.card at hCards
    omega
  let g := fun x : Fin 67 => 8 + d x - bareDegree G x
  have hG : (∑ x ∈ S, bareDegree G x) + (∑ x ∈ S, g x) = 52 := by
    rw [←sum_add_distrib]
    calc
      _ = ∑ x ∈ S, (8 + d x) := by
        apply sum_congr rfl
        intro x hx
        have := hPoint x hx
        change bareDegree G x + (8 + d x - bareDegree G x) = _
        omega
      _ = 52 := by
        rw [sum_add_distrib,sum_const,smul_eq_mul,ht6,show (∑ x ∈ S, d x) = 4 from hδ]
  have hExact (x : Fin 67) (hx : x ∈ S) : bareDegree G x = 8 + d x := by
    have hh := single_le_sum (s := S) (f := g) (fun _ _ => Nat.zero_le _) hx
    change 8 + d x - bareDegree G x ≤ _ at hh
    have := hPoint x hx
    omega
  have hDcap (x : Fin 67) (hx : x ∈ S) : d x ≤ 1 := by
    have hxH := (mem_inter.mp hx).2
    have h11 := rank_eleven_three_eights_no_bare_degree_eleven c hH hAlpha hThree hxH
    have hMax := (bare_degree_le_independence_number G x).trans_eq hAlpha
    have h10 := hNoTen x hx
    have hEqx := hExact x hx
    omega
  let T := S \ U
  have hSU : S ∩ U = V := by
    ext x
    simp only [S,V,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,isolates_subset h.2⟩,h.2⟩⟩
  have hT : T.card = 4 := by
    have hh := card_sdiff_add_card_inter S U
    rw [hSU,hV2,ht6] at hh
    change T.card + 2 = 6 at hh
    omega
  have hTD : (∑ x ∈ T, d x) = 4 := by
    have hVS : V ⊆ S := hSU ▸ inter_subset_left
    have hSum := sum_sdiff (f := d) hVS
    have hST : S \ V = T := by rw [←hSU]; ext x; simp [T]
    have hZero : (∑ x ∈ V, d x) = 0 := by
      apply sum_eq_zero
      intro x hx
      have hx8 := (mem_filter.mp (mem_inter.mp hx).2).2
      simp [d,hx8]
    rw [hST,hZero,add_zero] at hSum
    exact hSum.trans hδ
  refine ⟨ht6,hr5,?_⟩
  intro x hx y hxy
  have hxH := (mem_inter.mp hx).2
  by_cases hxU : x ∈ U
  · by_cases hyH : y ∈ H
    · exact (hIso x hxU y hyH hxy).elim
    · exact rank_eleven_eight_spoke_low_purity c hAlpha (mem_filter.mp hxU).2 hyH hxy
  have hxT : x ∈ T := mem_sdiff.mpr ⟨hx,hxU⟩
  have hh := sum_le_sum (s := T.erase x) (g := fun _ => 1)
    (fun z hz => hDcap z (mem_sdiff.mp (mem_erase.mp hz).2).1)
  rw [sum_const,smul_eq_mul,card_erase_of_mem hxT,hT,mul_one] at hh
  have hAdd := sum_erase_add T d hxT
  have hd1 : d x = 1 := by have := hDcap x hx; omega
  have hx6 : spokes G H x = 6 := by
    change 7 - spokes G H x = 1 at hd1
    omega
  have hx9 : bareDegree G x = 9 := by have := hExact x hx; omega
  exact rank_eleven_three_eights_nine_six_pure c hH hAlpha hThree hxH hx9 hx6 y hxy

#print axioms rank_eleven_three_eights_near_eleven_pure
end Erdos151.Order67
