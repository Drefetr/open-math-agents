import Order67ThirteenHighElevenMultipleHubFourFourProfile
import Order67ThirteenHighElevenMultipleHubTenSixLocal
/-! A common (10,6) spoke has one exterior D and one exterior A in its row. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_four_four_common_D_row_types
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hM2 : (H.filter (fun x => bareDegree G x = 11)).card = 2)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp4 : spokes G H p = 4)
    (hqH : q ∈ H) (hq11 : bareDegree G q = 11) (hq4 : spokes G H q = 4)
    (hpq : p ≠ q) (hsH : s ∈ H) (hs10 : bareDegree G s = 10)
    (hs6 : spokes G H s = 6) (hsp : Bare G s p) (hsq : Bare G s q) :
    ∃ x y, x ≠ y ∧ ((bareRow G s ∩ H) \ ({p,q} : Finset (Fin 67))) = {x,y} ∧
      bareDegree G x = 10 ∧ spokes G H x = 6 ∧ bareDegree G y = 9 ∧ spokes G H y = 7 := by
  let A := bareRow G s
  let S := A ∩ H
  let U := S \ ({p,q} : Finset (Fin 67))
  let M := H.filter (fun x => bareDegree G x = 11)
  have hAind : G.IsIndepSet A := TwelveHighUpper.bare_row_independent s
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card s).trans hs10
  have hsA : s ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hLocal := rank_eleven_ten_six_with_eleven_neighbor_local c hH hAlpha hpH hp11 hsH hs10 hs6 hsp
  have hEff : 63 ≤ effective G A := effective_floor_at_local_ten c.fourFree c.no14 hAind hLocal hA10
  have hS4 : S.card = 4 := by
    have hh := (bare_row_cut (G := G) (H := H) s).1
    change S.card + spokes G H s = bareDegree G s at hh
    omega
  have hpS : p ∈ S := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hsp⟩,hpH⟩
  have hqS : q ∈ S := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hsq⟩,hqH⟩
  have hPairS : ({p,q} : Finset (Fin 67)) ⊆ S := by simp [insert_subset_iff,hpS,hqS]
  have hU2 : U.card = 2 := by
    have hh := card_sdiff_add_card_inter S ({p,q} : Finset (Fin 67))
    rw [inter_eq_right.mpr hPairS,hS4] at hh
    simp [hpq] at hh
    omega
  have hPairM : ({p,q} : Finset (Fin 67)) ⊆ M := by simp [insert_subset_iff,M,hpH,hp11,hqH,hq11]
  have hMpair : M = {p,q} := by
    apply (eq_of_subset_of_card_le hPairM ?_).symm
    change M.card = 2 at hM2
    simp [hpq,hM2]
  have hUgrade (z : Fin 67) (hz : z ∈ U) : bareDegree G z ≤ 10 := by
    have hzS := (mem_sdiff.mp hz).1
    have hzH := (mem_inter.mp hzS).2
    have hzle : bareDegree G z ≤ 11 := (bare_degree_le_independence_number G z).trans (le_of_eq hAlpha)
    have hzne : bareDegree G z ≠ 11 := by
      intro he
      have hzM : z ∈ M := mem_filter.mpr ⟨hzH,he⟩
      rw [hMpair] at hzM
      exact (mem_sdiff.mp hz).2 hzM
    omega
  have hLow6 : (A \ H).card = 6 := by
    have hh := card_sdiff_add_card_inter A H
    change (A \ H).card + S.card = A.card at hh
    omega
  have hEmpty : isolates G H = ∅ := card_eq_zero.mp (rank_eleven_no_eight_spokes c hH hAlpha)
  have hIso : ∀ x ∈ isolates G H, ∀ y ∈ H, ¬ G.Adj x y := by rw [hEmpty]; simp
  have hMarked := rank_eleven_isolated_marked_budget c hH hIso hAind (mem_sdiff.mpr ⟨hsH,hsA⟩)
  have hLowContact : bareContacts G (A \ H) s = 6 := by
    have hh : bareContacts G (A \ H) s = spokes G H s := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [A, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  change effective G A + bareContacts G (A \ H) s + sevenDeficit G H A +
      2 * (isolates G H).card ≤ 5 * A.card + 26 + 3 * (A ∩ isolates G H).card +
        (if s ∈ isolates G H then 2 else 0) at hMarked
  rw [hA10,hEmpty,hLowContact] at hMarked
  simp at hMarked
  have hDef : sevenDeficit G H A ≤ 7 := by omega
  have hDefSplit := sum_sdiff (f := fun z => 7 - spokes G H z) hPairS
  change (∑ z ∈ U, (7 - spokes G H z)) + (∑ z ∈ ({p,q} : Finset (Fin 67)), (7 - spokes G H z)) = (∑ z ∈ S, (7 - spokes G H z)) at hDefSplit
  change (∑ z ∈ S, (7 - spokes G H z)) ≤ 7 at hDef
  simp [hpq,hp4,hq4] at hDefSplit
  have hUDef : (∑ z ∈ U, (7 - spokes G H z)) ≤ 1 := by omega
  have hLow := sum_le_sum (s := A \ H) (fun z hz => c.lowGrade z (mem_sdiff.mp hz).2)
  rw [sum_const,smul_eq_mul,hLow6] at hLow
  have hRawSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : A ∩ H ⊆ A)
  rw [sdiff_inter_self_left] at hRawSplit
  change (∑ z ∈ A \ H, bareDegree G z) + (∑ z ∈ S, bareDegree G z) = (∑ z ∈ A, bareDegree G z) at hRawSplit
  have hHighSplit := sum_sdiff (f := bareDegree G) hPairS
  change (∑ z ∈ U, bareDegree G z) + (∑ z ∈ ({p,q} : Finset (Fin 67)), bareDegree G z) = (∑ z ∈ S, bareDegree G z) at hHighSplit
  simp [hpq,hp11,hq11] at hHighSplit
  have hContact : bareContacts G A s = 10 := by
    have he : A.filter (Bare G s) = A := filter_eq_self.mpr fun z hz => (mem_filter.mp hz).2
    change (A.filter (Bare G s)).card = 10
    rw [he,hA10]
  have hEx := single_le_sum (s := univ \ A) (f := fun z => bareContacts G A z - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ s,hsA⟩)
  rw [hContact] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hAind
  change (∑ z ∈ A, bareDegree G z) = effective G A +
    ∑ z ∈ univ \ A, (bareContacts G A z - 2) at hRaw
  have hUraw : 19 ≤ ∑ z ∈ U, bareDegree G z := by omega
  obtain ⟨x,y,hxy,hUxy⟩ := card_eq_two.mp hU2
  have hxU : x ∈ U := by rw [hUxy]; simp
  have hyU : y ∈ U := by rw [hUxy]; simp
  have hxle := hUgrade x hxU
  have hyle := hUgrade y hyU
  have hxH := (mem_inter.mp (mem_sdiff.mp hxU).1).2
  have hyH := (mem_inter.mp (mem_sdiff.mp hyU).1).2
  have hxCap := rank_eleven_pointwise_raw_deficit_cap c hH hAlpha hxH
  have hyCap := rank_eleven_pointwise_raw_deficit_cap c hH hAlpha hyH
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  have hSp7 (z : Fin 67) (hz : z ∈ H) : spokes G H z ≤ 7 := by
    have hh := c.spokesCap z hz
    by_contra hn
    have hi : 0 < (isolates G H).card := card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,by omega⟩⟩
    omega
  have hx7 := hSp7 x hxH
  have hy7 := hSp7 y hyH
  rw [hUxy] at hUraw hUDef
  simp [hxy] at hUraw hUDef
  by_cases hx10 : bareDegree G x = 10
  · refine ⟨x,y,hxy,hUxy,hx10,?_,?_,?_⟩ <;> omega
  · refine ⟨y,x,Ne.symm hxy,?_,?_,?_,?_,?_⟩
    · change U = {y,x}
      simpa only [Finset.pair_comm x y] using hUxy
    all_goals omega
#print axioms rank_eleven_four_four_common_D_row_types
end Erdos151.Order67
