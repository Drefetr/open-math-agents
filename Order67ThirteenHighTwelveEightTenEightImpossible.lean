import Order67ThirteenHighTwelveEightTenEightProfiles
import Order67ThirteenHighTwelveEightTenTwoP3DistinctFinish
import Order67ThirteenHighTwelveEightTenTwoP3SameFinish

/-! The two paths with two isolates, the last eight-hub shape, are impossible. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing

open Classical in
theorem rank_twelve_eight_ten_eight_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) : False := by
  obtain ⟨_,size,cycle,e,hTotal,_,_,hAdj,hSep,hShape⟩ :=
    rank_twelve_eight_ten_eight_component_classification ctx hH hAlpha h8
  obtain ⟨f⟩ := eight_ten_two_p3_frame_of_profile size cycle e hTotal hAdj hSep hShape
  obtain ⟨t⟩ := EightTenTerminalFamily.exists_family ctx hH hAlpha
  obtain ⟨u,v,huv,hA⟩ := card_eq_two.mp (f.isolate_card h8)
  have hu : u ∈ f.isolateSet := by rw [hA]; exact mem_insert_self _ _
  have hv : v ∈ f.isolateSet := by rw [hA]; simp
  have h := rank_twelve_eight_ten_isolate_pairs_eq_or_disjoint ctx hH hAlpha (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1
    (f.isolates u hu) (f.isolates v hv)
  rcases h with h | h
  · exact EightTenTwoP3Frame.same_isolate_pair_impossible t ctx hH hAlpha h8 hu hv huv hA h
  · exact EightTenTwoP3Frame.distinct_isolate_pairs_impossible t ctx hH hAlpha h8 hu hv huv hA h

open Classical in
theorem thirteen_high_rank_twelve_eight_ten_range_six_or_seven
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    let P := eightTenHighs G H
    (∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≠ 7) ∧ (P = ∅ ∨ P.card = 6 ∨ P.card = 7) := by
  intro H P
  have hH : H.card = 13 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hSp (v : Fin 67) (_ : v ∈ H) : spokes G H v ≤ 8 := bare_low_spokes_le_eight hG hNo14 hLow v
  let ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSp⟩
  obtain ⟨hQ,hRange⟩ := thirteen_high_rank_twelve_eight_ten_range hG hHigh hNo14 hAlpha
  change P = ∅ ∨ 6 ≤ P.card ∧ P.card ≤ 8 at hRange
  refine ⟨hQ,?_⟩
  rcases hRange with h | h
  · exact Or.inl h
  · have hNe : P.card ≠ 8 := rank_twelve_eight_ten_eight_impossible ctx hH hAlpha
    exact Or.inr (by omega)

#print axioms rank_twelve_eight_ten_eight_impossible
#print axioms thirteen_high_rank_twelve_eight_ten_range_six_or_seven
end Erdos151.Order67
