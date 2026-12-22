import Order67ThirteenHighElevenZeroGradeEleven
import Order67ThirteenHighElevenIsolatedRawDeficit

/-! Exact rows when a (10,6) bare neighbourhood enlarges without eight-spoke highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_zero_eights_ten_six_successor_profile
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0) (huH : u ∈ H)
    (hu10 : bareDegree G u = 10) (hu6 : spokes G H u = 6)
    (hJ : G.IsIndepSet J) (hStep : EnlargementChain (bareRow G u) J 1) :
    (J ∩ H).card = 6 ∧ (J ∩ isolates G H).card = 0 ∧ bareContacts G (J \ H) u = 5 ∧
      H.filter (Bare G u) ⊆ J ∧
      ((J ∩ H).filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 6)).card = 2 ∧
      (∀ x ∈ J ∩ H, bareDegree G x ≤ 10) ∧ sevenDeficit G H J = 2 ∧
      (∑ x ∈ J, bareDegree G x) = 81 ∧
      ∀ x ∈ (J ∩ H) \ isolates G H,
        (bareDegree G x = 9 ∧ spokes G H x = 7) ∨
        (bareDegree G x = 10 ∧ spokes G H x = 6) := by
  let A := bareRow G u
  let U := isolates G H
  let S := J ∩ H
  let V := J ∩ U
  let T := S \ U
  let d := fun x : Fin 67 => 7 - spokes G H x
  let δ := sevenDeficit G H J
  let B := ∑ x ∈ J, bareDegree G x
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card u).trans hu10
  have hA4 : (A ∩ H).card = 4 := by
    have hh := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at hh
    omega
  obtain ⟨hn,hLost,_⟩ := enlargement_chain_bounds hStep
  change (A \ J).card ≤ 1 at hLost
  have hJ11 : J.card = 11 := by change J.card = A.card + 1 at hn; omega
  have ht := enlargement_chain_high_count (H := H) hStep
  change S.card + ((A ∩ H) \ J).card ≤ (A ∩ H).card + 2 * 1 at ht
  have hIso : ∀ x ∈ isolates G H, ∀ y ∈ H, ¬ G.Adj x y := by
    intro x hx y hy
    rw [card_eq_zero.mp hZero] at hx
    exact False.elim (notMem_empty _ hx)
  have huU : u ∉ U := fun h => by have := (mem_filter.mp h).2; omega
  have hVU : V.card ≤ 0 := (card_le_card inter_subset_right).trans_eq hZero
  let L := A \ H
  have hL6 : L.card = 6 := by
    have hh := card_sdiff_add_card_inter A H
    change L.card + (A ∩ H).card = A.card at hh
    omega
  have hr : 5 ≤ bareContacts G (J \ H) u := by
    have hLostL := (card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : L ⊆ A))).trans hLost
    change (L \ J).card ≤ 1 at hLostL
    have hPart := card_sdiff_add_card_inter L J
    change (L \ J).card + (L ∩ J).card = L.card at hPart
    have hs : L ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨⟨hxA,hxH⟩,hxJ⟩ := (mem_inter.mp hx).imp_left mem_sdiff.mp
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
    have h := card_le_card hs
    change (L ∩ J).card ≤ bareContacts G (J \ H) u at h
    omega
  have hTot : 9 ≤ bareContacts G J u := by
    have hPart := card_sdiff_add_card_inter A J
    have hs : A ∩ J ⊆ J.filter (Bare G u) := fun x hx =>
      mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
    have hh := card_le_card hs
    change (A ∩ J).card ≤ bareContacts G J u at hh
    omega
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hf : 74 ≤ effective G J :=
    effective_floor_at_local_eleven c.fourFree c.no14 hJ (ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)) hJ11
  have hMark := rank_eleven_isolated_marked_budget c hH hIso hJ (mem_sdiff.mpr ⟨huH,huJ⟩)
  change effective G J + bareContacts G (J \ H) u + δ + 2 * U.card ≤
    5 * J.card + 26 + 3 * V.card + (if u ∈ U then 2 else 0) at hMark
  rw [show U.card = 0 from hZero,if_neg huU] at hMark
  have hCap := rank_eleven_isolated_raw_deficit_cap (I := J) c hH hAlpha hIso
  change B + V.card ≤ 5 * J.card + 4 * S.card + δ at hCap
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change B = effective G J + _ at hRaw
  have hS6 : S.card = 6 := by omega
  have hV0 : V.card = 0 := by omega
  have hδ : δ = 2 := by omega
  have hB : B = 81 := by omega
  have hr5 : bareContacts G (J \ H) u = 5 := by omega
  have hSU : S ∩ U = V := by
    ext v
    simp only [S,V,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,isolates_subset h.2⟩,h.2⟩⟩
  have hT6 : T.card = 6 := by
    have hh := card_sdiff_add_card_inter S U
    rw [hSU,hV0,hS6] at hh
    change T.card + 0 = 6 at hh
    omega
  have hVS : V ⊆ S := hSU ▸ inter_subset_left
  have hCut (f : Fin 67 → ℕ) : (∑ x ∈ T, f x) + (∑ x ∈ V, f x) = ∑ x ∈ S, f x := by
    have hh := sum_sdiff (f := f) hVS
    have hST : S \ V = T := by rw [←hSU]; ext x; simp [T]
    rwa [hST] at hh
  have hTD : (∑ x ∈ T, d x) = 2 := by
    have hZero : (∑ x ∈ V, d x) = 0 := by
      apply sum_eq_zero
      intro x hx
      have h := (mem_filter.mp (mem_inter.mp hx).2).2
      simp [d,h]
    have hh := hCut d
    rw [hZero,add_zero] at hh
    exact hh.trans hδ
  have hHi : 56 ≤ ∑ x ∈ S, bareDegree G x := by
    have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const,smul_eq_mul] at hLo
    have hPart := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
    rw [sdiff_inter_self_left] at hPart
    change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hPart
    have hCards := card_sdiff_add_card_inter J H
    change (J \ H).card + S.card = J.card at hCards
    omega
  have hVsum : (∑ x ∈ V, bareDegree G x) = 0 := by
    calc
      _ = ∑ _x ∈ V, (8 : ℕ) := sum_congr rfl fun x hx =>
        rank_eleven_isolated_high_grade_eight hIso (mem_inter.mp hx).2
      _ = 0 := by rw [sum_const,smul_eq_mul,hV0]
  have hTsum : 56 ≤ ∑ x ∈ T, bareDegree G x := by have hh := hCut (bareDegree G); omega
  have hPoint (x : Fin 67) (hx : x ∈ T) : bareDegree G x ≤ 9 + d x :=
    rank_eleven_pointwise_raw_deficit_cap c hH hAlpha (mem_inter.mp (mem_sdiff.mp hx).1).2
  let g := fun x : Fin 67 => 9 + d x - bareDegree G x
  have hSum : (∑ x ∈ T, bareDegree G x) + (∑ x ∈ T, g x) = 56 := by
    rw [←sum_add_distrib]
    calc
      _ = ∑ x ∈ T, (9 + d x) := by
        apply sum_congr rfl
        intro x hx
        have := hPoint x hx
        change bareDegree G x + (9 + d x - bareDegree G x) = _
        omega
      _ = 56 := by rw [sum_add_distrib,sum_const,smul_eq_mul,hT6,hTD]
  have hExact (x : Fin 67) (hx : x ∈ T) : bareDegree G x = 9 + d x := by
    have hh := single_le_sum (s := T) (f := g) (fun _ _ => Nat.zero_le _) hx
    change 9 + d x - bareDegree G x ≤ _ at hh
    have := hPoint x hx
    omega
  have hDc (x : Fin 67) (hx : x ∈ T) : d x ≤ 1 := by
    have hxH := (mem_inter.mp (mem_sdiff.mp hx).1).2
    have hxB := (bare_degree_le_independence_number G x).trans_eq hAlpha
    have hxE := hExact x hx
    by_cases hb : bareDegree G x = 11
    · have hc := rank_eleven_zero_eights_grade_eleven_spokes_le_four c hH hAlpha hZero hxH hb
      change 7 - spokes G H x ≤ 1
      change bareDegree G x = 9 + (7 - spokes G H x) at hxE
      omega
    · omega
  have hOld := (enlargement_chain_of_full_high_gain (H := H) hStep (by
    change S.card = (A ∩ H).card + 2 * 1
    rw [hS6,hA4])).1
  have hRetain : H.filter (Bare G u) ⊆ J := by
    intro x hx
    obtain ⟨hxH,hux⟩ := mem_filter.mp hx
    exact hOld (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hux⟩,hxH⟩)
  have hNoEleven (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 10 := by
    by_cases hxU : x ∈ U
    · rw [rank_eleven_isolated_high_grade_eight hIso hxU]
      decide
    · have hxT : x ∈ T := mem_sdiff.mpr ⟨hx,hxU⟩
      have := hDc x hxT
      have := hExact x hxT
      omega
  let P := S.filter fun x => bareDegree G x = 10 ∧ spokes G H x = 6
  have hPT : P ⊆ T := by
    intro x hx
    obtain ⟨hxS,hx10,_⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hxS,fun hxU => by
      have := rank_eleven_isolated_high_grade_eight hIso hxU
      omega⟩
  have hSumD : (∑ x ∈ T, d x) = P.card := by
    calc
      _ = ∑ x ∈ T, (if x ∈ P then 1 else 0) := by
        apply sum_congr rfl
        intro x hx
        have hDef := hDc x hx
        have hEq := hExact x hx
        by_cases hp : x ∈ P
        · have h6 := (mem_filter.mp hp).2.2
          simp [d,h6,hp]
        · have hd : d x = 0 := by
            by_contra! hPos
            have hZero : d x = 1 := by omega
            have h6 : spokes G H x = 6 := by
              change 7 - spokes G H x = 1 at hZero
              omega
            exact hp (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,by omega,h6⟩)
          simp [hp,hd]
      _ = P.card := by
        rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
        congr 1
        ext x
        exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hPT h,h⟩⟩
  refine ⟨hS6,hV0,hr5,hRetain,hSumD.symm.trans hTD,hNoEleven,hδ,hB,?_⟩
  intro x hx
  have hxH := (mem_inter.mp (mem_sdiff.mp hx).1).2
  have hSp := c.spokesCap x hxH
  have hNot8 : spokes G H x ≠ 8 := fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxH,h⟩)
  have h1 := hDc x hx
  have he := hExact x hx
  change 7 - spokes G H x ≤ 1 at h1
  change bareDegree G x = 9 + (7 - spokes G H x) at he
  omega

#print axioms rank_eleven_zero_eights_ten_six_successor_profile

open Classical in
theorem rank_eleven_zero_eights_ten_six_successor_rows
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0) (huH : u ∈ H)
    (hu10 : bareDegree G u = 10) (hu6 : spokes G H u = 6)
    (hJ : G.IsIndepSet J) (hStep : EnlargementChain (bareRow G u) J 1) :
    (J ∩ H).card = 6 ∧ (J ∩ isolates G H).card = 0 ∧ bareContacts G (J \ H) u = 5 ∧
      H.filter (Bare G u) ⊆ J ∧
      ((J ∩ H).filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 6)).card = 2 ∧
      ∀ x ∈ J ∩ H, bareDegree G x ≤ 10 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,_,_,_⟩ := rank_eleven_zero_eights_ten_six_successor_profile
    c hH hAlpha hZero huH hu10 hu6 hJ hStep
  exact ⟨h1,h2,h3,h4,h5,h6⟩

#print axioms rank_eleven_zero_eights_ten_six_successor_rows
end Erdos151.Order67
