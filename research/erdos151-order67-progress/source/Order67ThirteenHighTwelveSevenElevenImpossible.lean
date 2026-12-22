import Order67ThirteenHighTwelveSevenElevenFamily
import Order67ThirteenHighTwelveExclusiveCoverage

/-! The seven-spoke degree-eleven family requires more exclusive lows than its terminal can cover. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs exclusiveLows)

open Classical in
theorem rank_twelve_seven_eleven_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hvH : v ∈ H) (hv11 : bareDegree G v = 11) (hv7 : spokes G H v = 7) :
    False := by
  let P := eightTenHighs G H
  let Q := H.filter (fun x => bareDegree G x = 11 ∧ spokes G H x = 7)
  let U := P ∪ Q
  let R (u : Fin 67) := exclusiveLows G H u
  let F := U.biUnion R
  obtain ⟨hU10,hQ3,J,hJ,hJ12,hJ6,hJU⟩ := rank_twelve_seven_eleven_terminal_family ctx hH hAlpha hvH hv11 hv7
  change 10 ≤ U.card at hU10
  change 3 ≤ Q.card at hQ3
  change J ∩ H ⊆ U at hJU
  have hUH : U ⊆ H := union_subset (filter_subset _ _) (filter_subset _ _)
  have hPQ : Disjoint P Q := disjoint_left.mpr fun u hp hq => by
    have h10 := (mem_filter.mp hp).2.2
    have h11 := (mem_filter.mp hq).2.1
    omega
  have hPS (u : Fin 67) (hu : u ∈ P) : 4 ≤ (R u).card := by
    obtain ⟨huH,hu8,hu10⟩ := mem_filter.mp hu
    obtain ⟨K,hK,hK12,hK6,_,hRet,_,_⟩ := rank_twelve_eight_ten_terminal ctx hH hAlpha huH hu10 hu8
    have h := rank_twelve_eight_ten_terminal_exclusive ctx hH hAlpha huH hK hK12 hK6 hRet.ge
    change 4 + ManyHigh.spokeDeficit G H K ≤ (R u).card at h
    omega
  have hQS (u : Fin 67) (hu : u ∈ Q) : 6 ≤ (R u).card := by
    obtain ⟨huH,hu11,hu7⟩ := mem_filter.mp hu
    obtain ⟨K,hK,hK12,hK6,_,hRet,_,hDef,_,_⟩ := rank_twelve_seven_eleven_terminal ctx hH hAlpha huH hu11 hu7
    have h := rank_twelve_eight_ten_terminal_exclusive ctx hH hAlpha huH hK hK12 hK6 hRet.ge
    change 4 + ManyHigh.spokeDeficit G H K ≤ (R u).card at h
    rw [hDef] at h
    exact h
  have hRows : (U : Set (Fin 67)).PairwiseDisjoint R := by
    intro x hx y hy hne
    apply Finset.disjoint_left.mpr
    intro l hlx hly
    have hp := (mem_filter.mp hlx).2.2
    exact hne.symm (hp y (hUH hy) (mem_filter.mp hly).2.1)
  have hF46 : 46 ≤ F.card := by
    have h1 := sum_le_sum (s := P) (f := fun _ => (4 : ℕ)) (g := fun u => (R u).card) hPS
    have h2 := sum_le_sum (s := Q) (f := fun _ => (6 : ℕ)) (g := fun u => (R u).card) hQS
    rw [sum_const,smul_eq_mul] at h1 h2
    have hEq : F.card = (∑ u ∈ P, (R u).card) + ∑ u ∈ Q, (R u).card := by
      change (U.biUnion R).card = _
      rw [card_biUnion hRows]
      change (∑ u ∈ P ∪ Q, (R u).card) = _
      rw [sum_union hPQ]
    change 10 ≤ (P ∪ Q).card at hU10
    rw [card_union_of_disjoint hPQ] at hU10
    omega
  have hFExclusive (l : Fin 67) (hl : l ∈ F) : ∃ u ∈ U, Bare G u l ∧ ∀ q ∈ H, q ≠ u → ¬ Bare G q l := by
    obtain ⟨u,hu,hlu⟩ := mem_biUnion.mp hl
    obtain ⟨_,hBare,hUnique⟩ := mem_filter.mp hlu
    exact ⟨u,hu,hBare,fun q hq hne hb => hne (hUnique q hq hb)⟩
  have hFH : Disjoint F H := disjoint_left.mpr fun l hl hH => by
    obtain ⟨u,_,hlu⟩ := mem_biUnion.mp hl
    exact (mem_sdiff.mp (mem_filter.mp hlu).1).2 hH
  have hUpper := exclusive_lows_coverage_of_independent_twelve ctx.fourFree ctx.no14 hJ hJ12 hUH hFH
    (fun l hl => ctx.lowGrade l (mem_sdiff.mp hl).2) hFExclusive
  have hJE : J ∩ U = J ∩ H := Subset.antisymm
    (fun u hu => mem_inter.mpr ⟨(mem_inter.mp hu).1,hUH (mem_inter.mp hu).2⟩)
    (fun u hu => mem_inter.mpr ⟨(mem_inter.mp hu).1,hJU hu⟩)
  rw [hJE,hJ6] at hUpper
  have hCard := (card_sdiff_add_card_inter J H).trans hJ12
  omega

#print axioms rank_twelve_seven_eleven_impossible
end Erdos151.Order67
