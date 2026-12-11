import Order67ThirteenHighElevenMultipleHubThreeFourOverlapSix
import Order67ThirteenHighElevenMultipleHubTenSixLocal
/-! Two (3,4) eleven hubs cannot share a (10,6) high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_three_four_no_common_ten_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hqH : q ∈ H) (hq11 : bareDegree G q = 11) (hq4 : spokes G H q = 4)
    (hpq : p ≠ q) (hsH : s ∈ H) (hs10 : bareDegree G s = 10)
    (hs6 : spokes G H s = 6) (hsp : Bare G s p) (hsq : Bare G s q) : False := by
  let A := bareRow G s
  let S := A ∩ H
  have hAind : G.IsIndepSet A := TwelveHighUpper.bare_row_independent s
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card s).trans hs10
  have hsA : s ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hLocal := rank_eleven_ten_six_with_eleven_neighbor_local c hH hAlpha hpH hp11 hsH hs10 hs6 hsp
  have hEff : 63 ≤ effective G A := effective_floor_at_local_ten c.fourFree c.no14 hAind hLocal hA10
  have hS4 : S.card = 4 := by
    have hh := (bare_row_cut (G := G) (H := H) s).1
    change S.card + spokes G H s = bareDegree G s at hh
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
  have hpS : p ∈ S := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hsp⟩,hpH⟩
  have hqS : q ∈ S := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hsq⟩,hqH⟩
  have hPoint (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x + (if x = p then 2 else 0) + (if x = q then 1 else 0) ≤
        9 + (7 - spokes G H x) := by
    by_cases hxp : x = p
    · subst x; simp [hpq,hp11,hp3]
    · by_cases hxq : x = q
      · subst x; simp [Ne.symm hpq,hq11,hq4]
      · simpa [hxp,hxq] using rank_eleven_pointwise_raw_deficit_cap c hH hAlpha (mem_inter.mp hx).2
  have hHi := sum_le_sum (s := S) hPoint
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at hHi
  simp [hpS,hqS,hS4] at hHi
  change (∑ x ∈ S, (7 - spokes G H x)) ≤ 7 at hDef
  have hHigh : (∑ x ∈ S, bareDegree G x) ≤ 40 := by omega
  have hLow := sum_le_sum (s := A \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul,hLow6] at hLow
  have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : A ∩ H ⊆ A)
  rw [sdiff_inter_self_left] at hSplit
  change (∑ x ∈ A \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = (∑ x ∈ A, bareDegree G x) at hSplit
  have hUpper : (∑ x ∈ A, bareDegree G x) ≤ 70 := by omega
  have hContact : bareContacts G A s = 10 := by
    have he : A.filter (Bare G s) = A := filter_eq_self.mpr fun x hx => (mem_filter.mp hx).2
    change (A.filter (Bare G s)).card = 10
    rw [he,hA10]
  have hEx := single_le_sum (s := univ \ A) (f := fun x => bareContacts G A x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ s,hsA⟩)
  rw [hContact] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hAind
  change (∑ x ∈ A, bareDegree G x) = effective G A +
    ∑ x ∈ univ \ A, (bareContacts G A x - 2) at hRaw
  omega
#print axioms rank_eleven_three_four_no_common_ten_six
end Erdos151.Order67
